import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 7453232293481722200100) (lf 57349)) (node (lf 2214797329) (lf 1117015863829921888) (lf 2214797329) (lf 2214797329)) (node (lf 1728707) (lf 16643981388) (lf 1728707) (lf 1728707)) (node (lf 1827035) (lf 122607895380024) (lf 1827035) (lf 1827035))) (node (node (lf 92918464454791) (lf 3318163) (lf 8707800042780114944038) (lf 92918464454791)) (node (lf 31339370061833) (lf 1134999473395925016) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551710789) (lf 8855392024062220468288) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 666607518621007880) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907429036952849072140) (lf 13086851096) (lf 7674728338052042227762) (lf 82209907429036952849072140)) (node (lf 12550856883) (lf 756690504405811228) (lf 12550856883) (lf 12550856883)) (node (lf 50033483997203) (lf 860280996711710732) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315731) (lf 909801898499457032) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361547) (lf 1135014320159031342) (lf 945863680867319876) (lf 10537361547)) (node (lf 16711622825) (lf 864783492532666408) (lf 16711622825) (lf 16711622825)) (node (lf 696345) (lf 860288695038050342) (lf 696345) (lf 696345)) (node (lf 16980484317) (lf 7674755338759085572108) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1204363) (lf 3359023) (lf 7305712384087305895972) (lf 1204363)) (node (lf 1351843) (lf 7822176171160722800656) (lf 1351843) (lf 1351843)) (node (lf 1035945575865442498) (lf 123159664394326) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892581) (lf 1004423676336767044) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3375473) (lf 891806191687614506) (lf 11476770955)) (node (lf 58827831894059) (lf 1080959575597105176) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114947084) (lf 1117009263874179148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 8707610875103090622472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422724115) (lf 927831143905607708) (lf 846777891995222072) (lf 3422724115)) (node (lf 12685090965) (lf 131951865233436) (lf 12685090965) (lf 12685090965)) (node (lf 8929206032956583854226) (lf 122604942589964) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2072805) (lf 6125057699778824273932) (lf 2072805) (lf 2072805))) (node (node (lf 51131384569869) (lf 105564055633984) (lf 8707854105766852788298) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 8265096200508301541416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407855819) (lf 122606955397162) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 8117306064141126238228) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9463472261) (lf 3178813) (lf 882795693897973796) (lf 9463472261)) (node (lf 56628540203047) (lf 783705505100316688) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094341) (lf 8265006131814288850990) (lf 7047094341) (lf 7047094341)) (node (lf 1876069) (lf 111063493050442) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720907) (lf 3383707) (lf 1062950674377408560) (lf 86321394720907)) (node (lf 26941189316623) (lf 1135012667535654936) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465229) (lf 9298167939321234718810) (lf 5436465229) (lf 5436465229)) (node (lf 16040943823) (lf 7453286321284087955464) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980732527781374738436) (lf 11678277678) (lf 8707800052675719594040) (lf 83418980732527781374738436)) (node (lf 93696104730989123407757334) (lf 9298113862040845713436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916741) (lf 1004410478975811604) (lf 14295916741) (lf 14295916741)) (node (lf 9150697582724241866934) (lf 909804095509233676) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121508719730829) (lf 123158389325900) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472861) (lf 138550143057966) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718605853) (lf 122608700391472) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 7231952420594004721684) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 801731996492890150) (lf 10134560903)) (node (lf 26940786663461) (lf 981870486713761816) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233316286277107722) (lf 9150593966940080570422) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 6912794663) (lf 6789032397843495747592) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301723143) (lf 1008913528579162128) (lf 1062958370958917680) (lf 5301723143)) (node (lf 35737416622097) (lf 1117009263874179096) (lf 35737416622097) (lf 35737416622097)) (node (lf 7584096337) (lf 860288693024784392) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107217) (lf 7748479262460251439112) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642887) (lf 14631329882) (lf 990895279094595644) (lf 14429642887)) (node (lf 66524279136297) (lf 119858042454056) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553853078) (lf 860280998322323492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 7231970430594467725324) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 981901280086278228) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 136351925076026) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103322218709) (lf 891817741525762098) (lf 139103322218709) (lf 139103322218709)) (node (lf 3408145) (lf 7748515297854340235284) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 765702099828031524) (lf 155655)) (node (lf 6509830161) (lf 1117024662070427760) (lf 6509830161) (lf 6509830161)) (node (lf 125358554259650) (lf 119860592590926) (lf 125358554259650) (lf 125358554259650)) (node (lf 106390194929471084095471648) (lf 936853738470637628) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 756683911430455428) (lf 3473761) (lf 936842186350526506) (lf 756683911430455428)) (node (lf 89464347826477860678582280) (lf 12885426200) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710733) (lf 9298122889031309770816) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 6789140484234552836104) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059469) (lf 117660831105048) (lf 7453376416366379712562) (lf 114908697059469)) (node (lf 16308986035) (lf 8264898035527627112476) (lf 16308986035) (lf 16308986035)) (node (lf 102158438020455122562727954) (lf 860290892316508172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712098005) (lf 990866691792273416) (lf 16712098005) (lf 16712098005))) (node (node (lf 14698111123) (lf 1008906383028650038) (lf 1062957271447568452) (lf 14698111123)) (node (lf 33539064487979) (lf 8265006128515753967656) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967193) (lf 1004410480183771174) (lf 8120967193) (lf 8120967193)) (node (lf 1139548160517701820) (lf 8707773006888699510796) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597587) (lf 3244337) (lf 7231952429390097743908) (lf 1597587)) (node (lf 1351717) (lf 100065222246416) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 131956025983066) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876131) (lf 1062972120760156228) (lf 1876131) (lf 1876131))) (node (node (lf 11476885643) (lf 3482023) (lf 8707800044979138199594) (lf 11476885643)) (node (lf 10994736881380117200906) (lf 1008906378532012056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929432590) (lf 1008926169741606988) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554573168874) (lf 765686710423339016) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10134659219) (lf 981891931620196380) (lf 7674728341350577111096) (lf 10134659219)) (node (lf 1515669) (lf 7084369465202851627036) (lf 1515669) (lf 1515669)) (node (lf 5704933445) (lf 860278798225293332) (lf 5704933445) (lf 5704933445)) (node (lf 2023543) (lf 7453223273088327909388) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736230924) (lf 981890282822516800) (lf 1062963868517335120) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 9298140890235679752232) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675162) (lf 882810541734133802) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 828743699055116308) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 8117477209723059650596) (lf 10000375941)) (node (lf 96218610196615) (lf 8265006115321614434320) (lf 96218610196615) (lf 96218610196615)) (node (lf 7046995977) (lf 8265069182209072152622) (lf 7046995977) (lf 7046995977)) (node (lf 7315693637) (lf 990906280049344592) (lf 7315693637) (lf 7315693637))) (node (node (lf 79174300680324) (lf 3539327) (lf 103361072824368) (lf 79174300680324)) (node (lf 91277957943850287122137102) (lf 119852807847960) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223439) (lf 105014769737770) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 6936804508817045258248) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981046451145187332) (lf 13087752250) (lf 7453367414664683094076) (lf 10182981046451145187332)) (node (lf 135802102669479) (lf 9298140883638609985564) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803989) (lf 1004413777510744084) (lf 14832803989) (lf 14832803989)) (node (lf 16712122552) (lf 1062926485121531916) (lf 16712122552) (lf 16712122552))) (node (node (lf 8117414157133615939724) (lf 138549404860492) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 532543) (lf 116560447045686) (lf 532543) (lf 532543)) (node (lf 68725987057741) (lf 122609103093808) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293443) (lf 8117396136133673811988) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 91266444820518) (lf 13355835527)) (node (lf 31339370061863) (lf 1134992876326060056) (lf 31339370061863) (lf 31339370061863)) (node (lf 129206509461643) (lf 9150449853951027707962) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577781927) (lf 7453115184498247565320) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745239183) (lf 107212852920344) (lf 1062960569982206000) (lf 11745239183)) (node (lf 62126769446953) (lf 1008926169741606936) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353743) (lf 891817738707189768) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175186128) (lf 7305793433487435923464) (lf 16175186128) (lf 16175186128))) (node (node (lf 1677893641) (lf 16107044931) (lf 7674737355146901635140) (lf 1677893641)) (node (lf 66524816023577) (lf 138549740404776) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120885333) (lf 860290893927120932) (lf 8120885333) (lf 8120885333)) (node (lf 68727732019261) (lf 7748479264659274694668) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1826971) (lf 981902379597906006) (lf 1826971) (lf 1826971)) (node (lf 869299194305118368) (lf 117660629778496) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135030266232520916) (lf 936853737799548978) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3178773) (lf 8707773011286746021908) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 846766893926055972) (lf 1138821)) (node (lf 15100813469) (lf 9663873040) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276495052932) (lf 138552290541646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1013431976714698912) (lf 1004411581708681284) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1138699) (lf 3162467) (lf 7674674290458467172394) (lf 1138699)) (node (lf 828755251310133384) (lf 14362001432) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59929625501773) (lf 9298276011418640646208) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941613) (lf 8117306057544056471560) (lf 1941613) (lf 1941613))) (node (node (lf 114909770817677) (lf 131952334995480) (lf 7748569357542543196210) (lf 114909770817677)) (node (lf 12416606373) (lf 102265050841116) (lf 12416606373) (lf 12416606373)) (node (lf 133605361361107) (lf 891817738975625228) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990869) (lf 666609713886167052) (lf 1990869) (lf 1990869))) (node (node (lf 8043618171440365453450) (lf 1135007172595253302) (lf 8707800060372300988486) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 954855485617045544) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961290) (lf 945860936248999974) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 974959) (lf 945832894541742092) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 7453331372673524531236) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 113259361976336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4765294601) (lf 136354475212896) (lf 4765294601) (lf 4765294601)) (node (lf 1892515) (lf 1004418178912763974) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3449251) (lf 882803388063301680) (lf 1155085)) (node (lf 129205167022219) (lf 864793387331960856) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405666967751) (lf 1117015860944044108) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 882780298319101960) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 11275624488) (lf 7674737348549831868472) (lf 14161207443)) (node (lf 846777896962130068) (lf 864776895462899740) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 46734814781461) (lf 105013292957716) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 6936723446222775697420) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230797) (lf 1116999922857476160) (lf 121506572230797) (lf 121506572230797)) (node (lf 1423205656265465914) (lf 102266258800686) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 53332555817045) (lf 1004418177033715754) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034801) (lf 81370840170516) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 8707800041680603316260) (lf 13221666949)) (node (lf 100617059360903) (lf 8265069165716397735952) (lf 100617059360903) (lf 100617059360903)) (node (lf 860169) (lf 9150593962542034059310) (lf 860169) (lf 860169)) (node (lf 15906676933) (lf 115461539561554) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 13087408144) (lf 936856480001851440) (lf 1171471)) (node (lf 855780147877691534) (lf 138546787221528) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412305) (lf 1004379691844468744) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 7674674271766769500168) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954848892909928580) (lf 1597516) (lf 8707746011679214305340) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 95668786282536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839151175) (lf 990896931314827284) (lf 5839151175) (lf 5839151175)) (node (lf 8255135803) (lf 6936804511016068513804) (lf 8255135803) (lf 8255135803))) (node (node (lf 270351) (lf 1008919577168183374) (lf 270351) (lf 270351)) (node (lf 1581247) (lf 136351656640566) (lf 1581247) (lf 1581247)) (node (lf 51132995575837) (lf 122610311200816) (lf 51132995575837) (lf 51132995575837)) (node (lf 3211529) (lf 7305757411287486660628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3277139) (lf 828753597881057318) (lf 1122313)) (node (lf 57728185999399) (lf 864783491727163416) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053955576127045770) (lf 9150548933142830039098) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642281) (lf 6051198663690790535176) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745222791) (lf 107214061027352) (lf 120953259130928) (lf 11745222791)) (node (lf 11216124835161333678120) (lf 1117015860944044056) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 131956429430990) (lf 1004423672310235144) (lf 131956429430990) (lf 131956429430990)) (node (lf 8255332403) (lf 8117450172732132589576) (lf 8255332403) (lf 8255332403))) (node (node (lf 1269787) (lf 16912769148) (lf 7674755369545411149892) (lf 1269787)) (node (lf 12953526455) (lf 7084369471799921393704) (lf 12953526455) (lf 12953526455)) (node (lf 6510272537) (lf 1004411579561197604) (lf 6510272537) (lf 6510272537)) (node (lf 14020102025499227422780) (lf 7453367388276404027404) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1564815) (lf 1117010368419266646) (lf 1564815) (lf 1564815)) (node (lf 106115624272032) (lf 136352327729216) (lf 106115624272032) (lf 106115624272032)) (node (lf 1135028616763703452) (lf 105015306682418) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3424537) (lf 8707809040083765051412) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 990882084149395492) (lf 1138823)) (node (lf 303139) (lf 1080943082922508304) (lf 303139) (lf 303139)) (node (lf 5302181895) (lf 131955623329876) (lf 5302181895) (lf 5302181895)) (node (lf 942181) (lf 1004417079266902084) (lf 942181) (lf 942181))) (node (node (lf 5033517067) (lf 3178861) (lf 7674728333653995716650) (lf 5033517067)) (node (lf 101166412513416) (lf 16643981336) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132458639373) (lf 963886874261880908) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314408012) (lf 6789149491433807593480) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 936836693155233932) (lf 138551552344088) (lf 7231970454783723536440) (lf 936836693155233932)) (node (lf 1548467) (lf 116558702215196) (lf 1548467) (lf 1548467)) (node (lf 133605092909203) (lf 1004417075508805644) (lf 133605092909203) (lf 133605092909203)) (node (lf 16711983317) (lf 7453151215494289850380) (lf 16711983317) (lf 16711983317))) (node (node (lf 33537319477269) (lf 1008908582051905594) (lf 936859780147445834) (lf 33537319477269)) (node (lf 138001260044443) (lf 1134999473396219944) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139091) (lf 105014501376038) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 6567779561946705330196) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630618117) (lf 3277113) (lf 7305793448880598712356) (lf 4630618117)) (node (lf 1026913085091496068) (lf 123154966773776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 860231) (lf 138555109113976) (lf 860231) (lf 860231)) (node (lf 1990851) (lf 1062972120894373958) (lf 1990851) (lf 1990851))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 882806686598234160) (lf 9887797105876965343236)) (node (lf 1053944578863022218) (lf 981890277923356696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125297806) (lf 8265105231896812109908) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 990866690986606600) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 837761900606865448) (lf 909828286778523704) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 9298023790048298139676) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995510293) (lf 1004403881905946644) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 765688909446594572) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506840682637) (lf 116553870311459) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107357) (lf 116559910174766) (lf 12685107357) (lf 12685107357)) (node (lf 51133398294605) (lf 105015708942384) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657969217) (lf 7674647256766074994708) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 8707854084876131860516) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 10469212184) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 58829979623499) (lf 8855301946572114755638) (lf 58829979623499) (lf 58829979623499)) (node (lf 15369543845) (lf 1062972122370768988) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301739535) (lf 837759150552727568) (lf 909835981346619440) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 1135020364117164056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 860278797419986952) (lf 5436448785) (lf 5436448785)) (node (lf 111225344864161882050265136) (lf 7231970428395444469768) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5838921751) (lf 14228676692) (lf 8117477222917199183932) (lf 5838921751)) (node (lf 35737953558569) (lf 11274911784) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 1062954525352886292) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 7674674273965792755724) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319067) (lf 1117005970372755534) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 116560715481146) (lf 1581121) (lf 1581121)) (node (lf 139103322218715) (lf 860288695843356722) (lf 139103322218715) (lf 139103322218715)) (node (lf 3244301) (lf 846758100785922068) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1677860873) (lf 3440987) (lf 7674737338654227218470) (lf 1677860873)) (node (lf 57727649128485) (lf 963862685005709336) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132727140427) (lf 1008911876090331200) (lf 51132727140427) (lf 51132727140427)) (node (lf 1925227) (lf 7231790284410349322248) (lf 1925227) (lf 1925227))) (node (node (lf 26939175837705) (lf 107214866432024) (lf 7231952437086679138354) (lf 26939175837705)) (node (lf 63225878470707) (lf 1135043453861691416) (lf 63225878470707) (lf 63225878470707)) (node (lf 1080987069898670224) (lf 1004384090159480844) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1990867) (lf 8117459179931387346952) (lf 1990867) (lf 1990867))) (node (node (lf 6107144219) (lf 981891932828155950) (lf 8707773037675025088580) (lf 6107144219)) (node (lf 136902151184567) (lf 9150404808059149271080) (lf 136902151184567) (lf 136902151184567)) (node (lf 794709) (lf 860280998456541222) (lf 794709) (lf 794709)) (node (lf 16980599005) (lf 8707745985290935238668) (lf 16980599005) (lf 16980599005))) (node (node (lf 2214830105) (lf 1135026963804553306) (lf 2214830105) (lf 2214830105)) (node (lf 680003) (lf 14362001484) (lf 680003) (lf 680003)) (node (lf 778331) (lf 1004411580903374904) (lf 778331) (lf 778331)) (node (lf 3522845) (lf 747687701318516772) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 7674593222366639472676) (lf 90117)) (node (lf 4362346521) (lf 1117015865977405536) (lf 4362346521) (lf 4362346521)) (node (lf 1613893) (lf 16912449612) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 882810542942093372) (lf 1827031) (lf 1827031))) (node (node (lf 92918464454789) (lf 3375457) (lf 1062940778773151782) (lf 92918464454789)) (node (lf 57728186064937) (lf 11677319192) (lf 57728186064937) (lf 57728186064937)) (node (lf 42336231399437) (lf 9150539929242110165056) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 8707529810309797806088) (lf 16846266603) (lf 16846266603))) (node (node (lf 82209907429036952849072136) (lf 113262784528408) (lf 7748515314347014651954) (lf 82209907429036952849072136)) (node (lf 12282388627) (lf 7822176177757792567324) (lf 12282388627) (lf 12282388627)) (node (lf 63228026216531) (lf 105012756086796) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 8707773004689676255240) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550643867) (lf 837769597188259894) (lf 8707809066472044118084) (lf 12550643867)) (node (lf 136902151184553) (lf 7600923341861002149928) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120868889) (lf 1004403883113906214) (lf 8120868889) (lf 8120868889)) (node (lf 16980484285) (lf 7748542315054057996300) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1335435) (lf 3457327) (lf 7674647265562168016932) (lf 1335435)) (node (lf 1368227) (lf 8264898028930557345808) (lf 1368227) (lf 1368227)) (node (lf 963883583311200390) (lf 131955757547606) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925349) (lf 107764958167108) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3408241) (lf 8707755008982864412714) (lf 13624254603)) (node (lf 10994520702000933650442) (lf 864791188308672536) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695823) (lf 1135023662652096588) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 765686706665242632) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5570207763) (lf 927848736091652124) (lf 8707709980683172020280) (lf 5570207763)) (node (lf 1548473) (lf 136349911810076) (lf 1548473) (lf 1548473)) (node (lf 8929206034056095482002) (lf 1062954524816015372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072789) (lf 738667307924226060) (lf 2072789) (lf 2072789))) (node (node (lf 85837127537679366701088780) (lf 927847087293972544) (lf 1062960569982451786) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 8855392010868080934952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855771) (lf 860285396771553322) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958111) (lf 738671709728833556) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000343173) (lf 3277117) (lf 8707745998485074772004) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 7822203192758487072784) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5436383241) (lf 9298023799943902789678) (lf 5436383241) (lf 5436383241)) (node (lf 7315726437) (lf 122609103339594) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321394720901) (lf 3408255) (lf 882808885621522480) (lf 86321394720901)) (node (lf 25841409253391) (lf 113254932774936) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 9150666047623862812768) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 8117369107938839773192) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981046451145187346) (lf 12215148598) (lf 8707854095871248138296) (lf 10182981046451145187346)) (node (lf 101717107957927) (lf 8043744272225569259548) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916693) (lf 891817739512496148) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 936825693676109836) (lf 2039929) (lf 2039929))) (node (node (lf 6936696433977169445004) (lf 131952334995532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 102266795671606) (lf 16980091037) (lf 16980091037)) (node (lf 53332555767885) (lf 108864469516336) (lf 53332555767885) (lf 53332555767885)) (node (lf 3227907) (lf 7305739396888977145876) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 828753594659766310) (lf 11208302727)) (node (lf 31338833174565) (lf 1008892084880637976) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 9150666024534118629430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911047) (lf 6936606350433440595976) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301985295) (lf 1080953530431176720) (lf 936859778536783920) (lf 5301985295)) (node (lf 62126769446959) (lf 1135023662652096536) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510223377) (lf 860290892048072712) (lf 6510223377) (lf 6510223377)) (node (lf 132507124990160) (lf 8117414143935113560072) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14429905047) (lf 15033720928) (lf 8707854098070271393852) (lf 14429905047)) (node (lf 66524279136281) (lf 123156577386536) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 105014366699556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 7305757406889440149516) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 1008922877850550356) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288176160) (lf 12885524544) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 123709890928797) (lf 1004411580500721714) (lf 123709890928797) (lf 123709890928797)) (node (lf 3457297) (lf 8117450179329202356244) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 8707628904894762926116) (lf 155659)) (node (lf 6510092321) (lf 1135039058432458864) (lf 6510092321) (lf 6510092321)) (node (lf 116561454579844) (lf 123159127523406) (lf 116561454579844) (lf 116561454579844)) (node (lf 123709890896033) (lf 105015977771068) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 92368171745412) (lf 3490145) (lf 93465468076074) (lf 92368171745412)) (node (lf 92919941079177) (lf 622616) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132727140421) (lf 8855446067257749012544) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250187) (lf 6936714436824497684488) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059465) (lf 119859854393368) (lf 7748524321546269409330) (lf 114908697059465)) (node (lf 133603213598867) (lf 9297915703657241051164) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953392339) (lf 846753702135431180) (lf 120410953392339) (lf 120410953392339)) (node (lf 2040051) (lf 8707854069482969071624) (lf 2040051) (lf 2040051))) (node (node (lf 12550627467) (lf 1008913531129298998) (lf 909835983359918150) (lf 12550627467)) (node (lf 32439015923739) (lf 8855301938875533361192) (lf 32439015923739) (lf 32439015923739)) (node (lf 991257) (lf 1004411579695415334) (lf 991257) (lf 991257)) (node (lf 1056891) (lf 7748569336651822268428) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 828752498369429540) (lf 7158066364012550996100)) (node (lf 1315073083908046852) (lf 102264245534736) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 5436399685) (lf 136354072559706) (lf 5436399685) (lf 5436399685)) (node (lf 1925351) (lf 1004413780866187334) (lf 1925351) (lf 1925351))) (node (node (lf 13624369291) (lf 3506545) (lf 1062942977796407338) (lf 13624369291)) (node (lf 102816082649227) (lf 1080963973643681816) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858300615) (lf 1117012562409111628) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554371817700) (lf 801715503818473480) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10403094675) (lf 1008913529384468508) (lf 8117450199120411656248) (lf 10403094675)) (node (lf 1548453) (lf 7822257242551085383708) (lf 1548453) (lf 1548453)) (node (lf 5704933397) (lf 1004393986301149204) (lf 5704933397) (lf 5704933397)) (node (lf 8121147447) (lf 7674584201973245181964) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 1008911880586788928) (lf 1062970465587101788) (lf 86322065875085)) (node (lf 68723570860061) (lf 8855446054063609479208) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 1004410480452206634) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 846758097833033748) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 909817291662245924) (lf 11074117765)) (node (lf 127005338443943) (lf 954842291477512208) (lf 127005338443943) (lf 127005338443943)) (node (lf 860241) (lf 8855392014166615818286) (lf 860241) (lf 860241)) (node (lf 7315693605) (lf 122609505992784) (lf 7315693605) (lf 7315693605))) (node (node (lf 85771571798154) (lf 89619861536784) (lf 1062952873400696880) (lf 85771571798154)) (node (lf 96218744414351) (lf 123151745384472) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965263) (lf 107764958093380) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 7231952413996934955016) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537312403) (lf 12886237248) (lf 7748515319844572790844) (lf 10537312403)) (node (lf 135801968418983) (lf 9150593952646429409308) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295802005) (lf 1004417076045676564) (lf 14295802005) (lf 14295802005)) (node (lf 2056315) (lf 6936777489418304241676) (lf 2056315) (lf 2056315))) (node (node (lf 8117414155484147122316) (lf 138551552344140) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516155) (lf 117659958689846) (lf 516155) (lf 516155)) (node (lf 53332555702301) (lf 114362027737136) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326211) (lf 828743702276407316) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 6936777503711955402790) (lf 11208417415)) (node (lf 26940786663433) (lf 11274616856) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314768011) (lf 9298023806540972556346) (lf 129207314768011) (lf 129207314768011)) (node (lf 15503777959) (lf 7674476113383164837896) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892722831) (lf 1335320) (lf 990906273405468720) (lf 13892722831)) (node (lf 62125695639569) (lf 1117012562409111576) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085573265) (lf 1004411577682149384) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175169744) (lf 7453367386077380771848) (lf 16175169744) (lf 16175169744))) (node (node (lf 3825410069) (lf 16107724912) (lf 8117459212916736180292) (lf 3825410069)) (node (lf 66524279021593) (lf 6715398561528040243240) (lf 66524279021593) (lf 66524279021593)) (node (lf 5839167513) (lf 882810541331480612) (lf 5839167513) (lf 5839167513)) (node (lf 70926889492541) (lf 846753702739410956) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1237135) (lf 1008923975214694486) (lf 1237135) (lf 1237135)) (node (lf 106115624304824) (lf 119859653066816) (lf 106115624304824) (lf 106115624304824)) (node (lf 1008927827197329564) (lf 945860937054306354) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277077) (lf 936830093333495828) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 882795691481890852) (lf 1204357)) (node (lf 12953329809) (lf 783705503086870544) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 117661971955796) (lf 1630279) (lf 1630279)) (node (lf 123709957996704) (lf 909834889686761540) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 2885787659) (lf 3309923) (lf 828755796904312874) (lf 2885787659)) (node (lf 101166412513444) (lf 14630469656) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132727140365) (lf 954876376337989708) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727060930637) (lf 738665112659066888) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114909770817673) (lf 131954482479128) (lf 8117504239017405317170) (lf 114909770817673)) (node (lf 12416606357) (lf 105563585773596) (lf 12416606357) (lf 12416606357)) (node (lf 120410819158163) (lf 1004411577950584844) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980582629) (lf 6789068428839538032652) (lf 16980582629) (lf 16980582629))) (node (node (lf 1286173) (lf 864793393975787578) (lf 990900776652734534) (lf 1286173)) (node (lf 103916399583387) (lf 1008898681950797864) (lf 103916399583387) (lf 103916399583387)) (node (lf 104575551798932480008470554) (lf 1004418176765280294) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 115457138689183988937637950) (lf 990868890815528972) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 7674692301558441803812) (lf 4630585349)) (node (lf 1315106069256880132) (lf 116557896908816) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 663623) (lf 138553498501216) (lf 663623) (lf 663623)) (node (lf 1990891) (lf 1004423676470984774) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932939) (lf 3187075) (lf 936846584397054000) (lf 42333143932939)) (node (lf 837765199679471754) (lf 981886979388424216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858267791) (lf 1135030259721961548) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 891787497708060680) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 11274838056) (lf 891813888269008952) (lf 12013756563)) (node (lf 1499191) (lf 7822284264148849655836) (lf 1499191) (lf 1499191)) (node (lf 6241820741) (lf 122605479002132) (lf 6241820741) (lf 6241820741)) (node (lf 16712130775) (lf 747674510937079820) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223348365) (lf 1135012670153392192) (lf 88521223348365) (lf 88521223348365)) (node (lf 1423205656064114716) (lf 105564793733166) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 53332555817037) (lf 1004423674591936554) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658034785) (lf 7231925398996240449556) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 8117513238520078680100) (lf 13221798021)) (node (lf 127005875364007) (lf 8855391997673941401616) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 9298276001523035996206) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 122609640210514) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140973579) (lf 878297594512916496) (lf 990899676335603760) (lf 1140973579)) (node (lf 1071961176664260774) (lf 1008919572671741976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434513) (lf 860268901815189512) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 8117396129536604045320) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 13825761358) (lf 7453376421863937851452) (lf 1237015)) (node (lf 9076653869361651826838) (lf 100066832859176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1004423673115541524) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 7231952416195958210572) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 1008919579315667022) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 138550679928886) (lf 1564859) (lf 1564859)) (node (lf 68725718556701) (lf 12818645040) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293449) (lf 7453331363877431509012) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1140924423) (lf 3342675) (lf 7453331373773036159014) (lf 1140924423)) (node (lf 57727112241161) (lf 92364077334552) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173196812426) (lf 9298122885732774887482) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584161833) (lf 666607514862911496) (lf 7584161833) (lf 7584161833))) (node (node (lf 13892706439) (lf 100066497314840) (lf 1062970465587003440) (lf 13892706439)) (node (lf 11216124826914795094032) (lf 1135030259721961496) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123159329751184) (lf 105012488110088) (lf 123159329751184) (lf 123159329751184)) (node (lf 7718199347) (lf 882780300735184904) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946378259) (lf 16913031292) (lf 7748542345840383574084) (lf 1946378259)) (node (lf 12416639145) (lf 7600878305864728363048) (lf 12416639145) (lf 12416639145)) (node (lf 991319) (lf 1004418176631062564) (lf 991319) (lf 991319)) (node (lf 114852675792889672121417788) (lf 7674728317161321299980) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826959) (lf 1135024766928781398) (lf 1826959) (lf 1826959)) (node (lf 1597507) (lf 138551351017536) (lf 1597507) (lf 1597507)) (node (lf 1135030266232471708) (lf 1062954527366152242) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3277083) (lf 990873288862040084) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 90166933192740) (lf 1204359)) (node (lf 319523) (lf 85771570872336) (lf 319523) (lf 319523)) (node (lf 47834057990151) (lf 136353669906516) (lf 47834057990151) (lf 47834057990151)) (node (lf 942183) (lf 945863686705791044) (lf 942183) (lf 942183))) (node (node (lf 80396297311661228071944203) (lf 3244397) (lf 882798992432857130) (lf 80396297311661228071944203)) (node (lf 101166412497032) (lf 16912449560) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928551661581) (lf 981901273039798348) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845590604) (lf 7231871349203642138632) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 936836693155233928) (lf 10940022812) (lf 7453331383668640809016) (lf 936836693155233928)) (node (lf 1466533) (lf 117658213859356) (lf 1466533) (lf 1466533)) (node (lf 8929206034056162730178) (lf 945860934504169484) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2040037) (lf 7674512144379207122956) (lf 2040037) (lf 2040037))) (node (node (lf 33537050976269) (lf 1008913531397734458) (lf 8707800062571324244042) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 7822347321140702724136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439131) (lf 1062954526560845862) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 6789140490831622602772) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 7453367401470543560740) (lf 2483200005)) (node (lf 1368103) (lf 131951059927056) (lf 1368103) (lf 1368103)) (node (lf 581641) (lf 7822257252446690033710) (lf 581641) (lf 581641)) (node (lf 1990819) (lf 1004417079669555274) (lf 1990819) (lf 1990819))) (node (node (lf 9887797112474236461066) (lf 3506557) (lf 936849882931986480) (lf 9887797112474236461066)) (node (lf 8633913991695749628042) (lf 1008911876090232856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125265038) (lf 9150548947436481200212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 74773770403848) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 864783498371137576) (lf 8707773031077955321912) (lf 1220629)) (node (lf 65424633258023) (lf 954848888547278876) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330785989) (lf 860290892853379092) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 846753699786522636) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386137229) (lf 116561319460940) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091067) (lf 123156980039726) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605909) (lf 105015977410608) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657838145) (lf 7748434233061047418900) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 1062939679261524004) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 837755296490422296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 58829040082955) (lf 9150449851752004452406) (lf 58829040082955) (lf 58829040082955)) (node (lf 1892455) (lf 129755190755432) (lf 1892455) (lf 1892455))) (node (node (lf 3154239499) (lf 927831143100301328) (lf 936857579513495600) (lf 3154239499)) (node (lf 35737416622121) (lf 963886874261880856) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192781) (lf 1004393985495842824) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991998988336) (lf 7305757404690416893960) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12282159251) (lf 14362632278) (lf 909830485801779260) (lf 12282159251)) (node (lf 35737953558553) (lf 113260972589096) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951430) (lf 1062972117538930708) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 8117396131735627300876) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 1135020366734786638) (lf 1319063) (lf 1319063)) (node (lf 35738222010417) (lf 119859250413626) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709890977949) (lf 860290894866645042) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293453) (lf 8707709960891962720276) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2751602697) (lf 3473755) (lf 909818391173873702) (lf 2751602697)) (node (lf 31338833158153) (lf 1008898681950502936) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162635) (lf 1080969471202000960) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742795) (lf 7453151213295266594824) (lf 7315742795) (lf 7315742795))) (node (node (lf 44533509398541) (lf 105564055535640) (lf 7305739413381651562546) (lf 44533509398541)) (node (lf 11289668611578869858322) (lf 92369446043676) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131956429430928) (lf 860277698176778252) (lf 131956429430928) (lf 131956429430928)) (node (lf 1990835) (lf 891787499989942280) (lf 1990835) (lf 1990835))) (node (node (lf 6107389979) (lf 1008913530592428078) (lf 936856481612562500) (lf 6107389979)) (node (lf 136901614297257) (lf 7084387486198430908456) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120967253) (lf 105014500917286) (lf 8120967253) (lf 8120967253)) (node (lf 139105067180253) (lf 7453376395475658784780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214830097) (lf 1135026965952036954) (lf 2214830097) (lf 2214830097)) (node (lf 1614019) (lf 14630469708) (lf 1614019) (lf 1614019)) (node (lf 778327) (lf 936853738202202168) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 6789149506826970382372) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 747687705076613156) (lf 155653)) (node (lf 6509830169) (lf 1135030262339436640) (lf 6509830169) (lf 6509830169)) (node (lf 5704884293) (lf 116562057658446) (lf 5704884293) (lf 5704884293)) (node (lf 1827023) (lf 1004410481660166204) (lf 1827023) (lf 1827023))) (node (node (lf 756683911430455428) (lf 3408225) (lf 828755793683021866) (lf 756683911430455428)) (node (lf 57727649128457) (lf 12214255640) (lf 57727649128457) (lf 57727649128457)) (node (lf 59929625469003) (lf 9298113881832055013440) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726091) (lf 6125057697579801018376) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907429036952849055752) (lf 116561319460888) (lf 882803390479368242) (lf 82209907429036952849055752)) (node (lf 16308953267) (lf 7895963154052764991516) (lf 16308953267) (lf 16308953267)) (node (lf 50033618214931) (lf 860285394758287372) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 936823496263729160) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698127515) (lf 878307492667850806) (lf 990899677141106756) (lf 14698127515)) (node (lf 1116998273120780456) (lf 7822284270745919422504) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 991329) (lf 860290894061338662) (lf 991329) (lf 991329)) (node (lf 16980353213) (lf 8117477196528920117260) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1597579) (lf 3506479) (lf 8707664933691781955620) (lf 1597579)) (node (lf 1400995) (lf 8855193839290336739344) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 136353804124246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990885) (lf 122608700686404) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3441009) (lf 909820590197129258) (lf 11476787339)) (node (lf 10994736881380318601250) (lf 954863182198259736) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100948774286038799349235726) (lf 1008923970718318668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063399416036) (lf 7231889363602151653384) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3422773267) (lf 954870333855924252) (lf 7305793459875714990136) (lf 3422773267)) (node (lf 12416491669) (lf 138548935098396) (lf 12416491669) (lf 12416491669)) (node (lf 1744981) (lf 1062972117002059788) (lf 1744981) (lf 1744981)) (node (lf 1876181) (lf 6936714439023520940044) (lf 1876181) (lf 1876181))) (node (node (lf 85837127663781805736280076) (lf 954868685058244672) (lf 990906274210873424) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 9298113868637915480104) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 1004400584847409194) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 8707601874500905631764) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 891802893152731172) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 8264925050528321617936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 860229) (lf 1008901980485681198) (lf 860229) (lf 860229)) (node (lf 7047258181) (lf 1062960575552520266) (lf 7047258181) (lf 7047258181))) (node (node (lf 702640716170477700) (lf 3441023) (lf 909830483788398640) (lf 702640716170477700)) (node (lf 61026049810471) (lf 116553870311448) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434573) (lf 122606687084582) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 801715507442368520) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981044251920580612) (lf 13087719478) (lf 1062950674377801784) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 8265123215508996046876) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804037) (lf 1004411578487455764) (lf 14832804037) (lf 14832804037)) (node (lf 8121032761) (lf 990868890009862156) (lf 8121032761) (lf 8121032761))) (node (node (lf 8117288054694580748428) (lf 131954482479180) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1135012671898730652) (lf 105565330604086) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725987057749) (lf 122608834625584) (lf 68725987057749) (lf 68725987057749)) (node (lf 3260675) (lf 7453313349478921994260) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 846767993437683750) (lf 13355786375)) (node (lf 22542605918217) (lf 1080949679992307736) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 7822284280641524072506) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911015) (lf 7231754255613330292744) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 1116982327450206224) (lf 990902974870536240) (lf 9731956875)) (node (lf 62125695688721) (lf 1008923970718318616) (lf 62125695688721) (lf 62125695688721)) (node (lf 7583965201) (lf 882810539452432392) (lf 7583965201) (lf 7583965201)) (node (lf 16175186156) (lf 846751503716155400) (lf 16175186156) (lf 16175186156))) (node (node (lf 963870385950048390) (lf 15033983072) (lf 1062952873401057340) (lf 963870385950048390)) (node (lf 35737953443865) (lf 131952670539816) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510272597) (lf 122606552743972) (lf 6510272597) (lf 6510272597)) (node (lf 9298289549712696230074) (lf 7453331359479384997900) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269903) (lf 1080980469741125716) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268019740704) (lf 113262583201856) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139103322218653) (lf 909832140035276850) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490065) (lf 882786897804951572) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 801730896981262372) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1135043458626453624) (lf 10805813393) (lf 10805813393)) (node (lf 125357547602052) (lf 131955220676686) (lf 125357547602052) (lf 125357547602052)) (node (lf 123709958095056) (lf 122608163815484) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 92368641532038) (lf 3514795) (lf 6936777505910978658346) (lf 92368641532038)) (node (lf 101716168335497) (lf 13825064984) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162629) (lf 9150666030031676768320) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 7231862342004387381256) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417976457) (lf 123156241842200) (lf 8117459203021131530290) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 95667980976156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092925651) (lf 882810539720867852) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980533461) (lf 1062924286098735112) (lf 16980533461) (lf 16980533461))) (node (node (lf 14698111115) (lf 1116992774085738550) (lf 8707773038774536716358) (lf 14698111115)) (node (lf 67623924949035) (lf 9150449844055423057960) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 909832139229970470) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 936825695286984716) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1089541) (lf 3195187) (lf 8707691955289546227748) (lf 1089541)) (node (lf 1315106069458231330) (lf 105562780467216) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 581701) (lf 138553095848026) (lf 581701) (lf 581701)) (node (lf 1990887) (lf 936857586962661446) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3539313) (lf 828760191729549360) (lf 13624500363)) (node (lf 129205167055019) (lf 1116992771199516696) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405666967755) (lf 1135026961187029068) (lf 131405666967755) (lf 131405666967755)) (node (lf 138554573168868) (lf 828737101985349640) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 14161191059) (lf 1116999920441557020) (lf 882806689014251576) (lf 14161191059)) (node (lf 1548437) (lf 8264979100320919928860) (lf 1548437) (lf 1548437)) (node (lf 51132995625029) (lf 860280997248581652) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 738667311682322444) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230805) (lf 1080969474624847936) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 9298167911833444024360) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956382669815962) (lf 1004411579963850794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 882786895388868628) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 8707773020082839044132) (lf 13221601413)) (node (lf 100616656707719) (lf 1008885487811264528) (lf 100616656707719) (lf 100616656707719)) (node (lf 663561) (lf 9150539919346505515054) (lf 663561) (lf 663561)) (node (lf 6778560549) (lf 1062972121565462608) (lf 6778560549) (lf 6778560549))) (node (node (lf 85771370446980) (lf 107212047581200) (lf 891820483057057840) (lf 85771370446980)) (node (lf 131403384971431) (lf 131948912148504) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436465169) (lf 122608834625599) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 7305739390291907379208) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 13087801408) (lf 8117450201319434911804) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 9298167905236374257692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990909030104334484) (lf 945860935041040404) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615707) (lf 7231925394598193938444) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615890572) (lf 954876383787122766) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516151) (lf 123157516910646) (lf 516151) (lf 516151)) (node (lf 68725987057693) (lf 122609640030256) (lf 68725987057693) (lf 68725987057693)) (node (lf 3358983) (lf 8707691946493453205524) (lf 3358983) (lf 3358983)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 7231925408891845099558) (lf 13355901063)) (node (lf 57727649128487) (lf 783718697226534936) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173398212802) (lf 9150539925943575281722) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1108016365720617126) (lf 630578721601978376) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11745222795) (lf 548888) (lf 114356189265968) (lf 11745222795)) (node (lf 62126769446929) (lf 1135026961187029016) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595473) (lf 1004413776705437704) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 7674728314962298044424) (lf 1990771) (lf 1990771))) (node (node (lf 3825410057) (lf 16644333688) (lf 891820485338775620) (lf 3825410057)) (node (lf 11511308765289750265880) (lf 6862972514117985091624) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 794711) (lf 1004410480049553444) (lf 794711) (lf 794711)) (node (lf 68726792364093) (lf 8707709956493916209164) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564823) (lf 1008923977362178134) (lf 1564823) (lf 1564823)) (node (lf 869299194305118368) (lf 123158187999296) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9298167940976811344028) (lf 990896933328093234) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3293461) (lf 8707800032884510294036) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 891802890870849572) (lf 1335429)) (node (lf 15100813457) (lf 864770297587499024) (lf 15100813457) (lf 15100813457)) (node (lf 5839118407) (lf 119860995244116) (lf 5839118407) (lf 5839118407)) (node (lf 843877) (lf 1004413780731969604) (lf 843877) (lf 843877))) (node (node (lf 5033271307) (lf 3342691) (lf 7453331375972059414570) (lf 5033271307)) (node (lf 92919873962120) (lf 15033171992) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928820162573) (lf 1008919572671742028) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788193594314408036) (lf 8707601867903835865096) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 720655664502898824) (lf 136350381572120) (lf 8707800049377184710706) (lf 720655664502898824)) (node (lf 1515699) (lf 10469605404) (lf 1515699) (lf 1515699)) (node (lf 133605361377491) (lf 909832137485139980) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980582613) (lf 6936642381429482881036) (lf 16980582613) (lf 16980582613))) (node (node (lf 33537051025429) (lf 927843788759089210) (lf 8707854103567829532742) (lf 33537051025429)) (node (lf 138001394393259) (lf 1080956277062467624) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357895706) (lf 990896932522786854) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 8707854071681992327180) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 846766896878944292) (lf 1409392645)) (node (lf 11342749829) (lf 117657408552976) (lf 11342749829) (lf 11342749829)) (node (lf 7047094343) (lf 136355548954736) (lf 7047094343) (lf 7047094343)) (node (lf 1925315) (lf 108864469794886) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 3219847) (lf 97863514603568) (lf 42333143965709)) (node (lf 1053944579064422562) (lf 1135009369000722456) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092566125297862) (lf 1135043453861691468) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 909801896485978120) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 13087604776) (lf 8707755016679445807160) (lf 14161240211)) (node (lf 31339772796967) (lf 8265006121918684200988) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820693) (lf 860285395295158292) (lf 6241820693) (lf 6241820693)) (node (lf 16712130743) (lf 765688905688498188) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682645) (lf 1135012667535679552) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953559227) (lf 11677564974) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057755) (lf 105014769811498) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034753) (lf 7305712375291212873748) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 8707809048879858073636) (lf 7231862348606289805445)) (node (lf 6715398561535624495238) (lf 8855446040869469945872) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033081294923) (lf 7822257256844736544822) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876165) (lf 1062972121699680338) (lf 1876165) (lf 1876165))) (node (node (lf 1140973575) (lf 819744752043212816) (lf 107759119401008) (lf 1140973575)) (node (lf 1071961176664260750) (lf 1080977167783411736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223437) (lf 1004384089891045384) (lf 6510223437) (lf 6510223437)) (node (lf 62129454063665) (lf 828737105206640648) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691192343) (lf 13826023502) (lf 891816087292264508) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 102265856147496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 105013293416468) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 7305739392490930634764) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 1080977171206242382) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 105565599039546) (lf 1564855) (lf 1564855)) (node (lf 68725718491165) (lf 129755190755376) (lf 68725718491165) (lf 68725718491165)) (node (lf 3457291) (lf 7674692292762348781588) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1140924421) (lf 3359067) (lf 7674728331454972461094) (lf 1140924421)) (node (lf 31339370061861) (lf 927833887449874456) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634058124478159274122) (lf 9298276008120105762874) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121032745) (lf 6789068426640514777096) (lf 8121032745) (lf 8121032745))) (node (node (lf 13892968591) (lf 107214597963800) (lf 129749620686896) (lf 13892968591)) (node (lf 1466419) (lf 1117024657037197336) (lf 1466419) (lf 1466419)) (node (lf 131955422773392) (lf 122604674154504) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023667) (lf 8707745983091911983112) (lf 2023667) (lf 2023667))) (node (node (lf 1946378251) (lf 107214061273134) (lf 8117477227315245695044) (lf 1946378251)) (node (lf 16711622839) (lf 7822239234749645635624) (lf 16711622839) (lf 16711622839)) (node (lf 712729) (lf 105014367158308) (lf 712729) (lf 712729)) (node (lf 14020102025498287898684) (lf 8117450174931155845132) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 8191210140627507527822) (lf 1008926176385433690) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 565315) (lf 13825065036) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 1062972119552196658) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 8707854076080038838292) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1062939679261065252) (lf 1335431)) (node (lf 352291) (lf 92368640737296) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 138552693194836) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 1004418178778546244) (lf 942187) (lf 942187))) (node (node (lf 9597722763) (lf 3342701) (lf 8707746001783609655338) (lf 9597722763)) (node (lf 1400875) (lf 819750793317302296) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 1008922871206674508) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788193594314358860) (lf 7674593206973476683784) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 936836693155217544) (lf 10469531676) (lf 7748479288848530505784) (lf 936836693155217544)) (node (lf 1466517) (lf 119857237147676) (lf 1466517) (lf 1466517)) (node (lf 8043744303020015894674) (lf 990896930777956364) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040021) (lf 666609717644263436) (lf 2040021) (lf 2040021))) (node (node (lf 51129237020685) (lf 1080966176089964602) (lf 8707809069770579001418) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 8265069178910537269288) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139083) (lf 1062972118746890278) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 7231862348601457147924) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 7674728330355460833316) (lf 4630683653)) (node (lf 30239724216359) (lf 136349106503696) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047012361) (lf 864786791067549742) (lf 7047012361) (lf 7047012361)) (node (lf 1597603) (lf 1004418179181199434) (lf 1597603) (lf 1597603))) (node (node (lf 9887797112474035109892) (lf 3539325) (lf 990893079265738800) (lf 9887797112474035109892)) (node (lf 1433647) (lf 1080969471201902616) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 9150593983432754987092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 1062924286098276360) (lf 16175194319) (lf 16175194319))) (node (node (lf 46731190542357) (lf 1008898686447255592) (lf 8117504242315940200504) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 1008892084881031196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804051) (lf 1004406080929234964) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 882782497342357516) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572181645) (lf 117660831105100) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 131953073193006) (lf 12953559197) (lf 12953559197)) (node (lf 68725718605901) (lf 103360468844592) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 801722104512135188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79187223900077411688054791) (lf 3342661) (lf 765703199339659302) (lf 79187223900077411688054791)) (node (lf 8486322024707295297670) (lf 864776894657298456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 9298023804341949300790) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274567) (lf 129757338239080) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301723147) (lf 954870333050617872) (lf 990900775847247920) (lf 5301723147)) (node (lf 26941189333009) (lf 981901273039798296) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750395921) (lf 105012487651336) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225898279995991730552880) (lf 7453331357280361742344) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429642899) (lf 14362894422) (lf 8707773033276978577468) (lf 14429642899)) (node (lf 66524816023607) (lf 116559507521576) (lf 66524816023607) (lf 66524816023607)) (node (lf 999917328870719638) (lf 860278799299035172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 828739304229896204) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 1135020368882270286) (lf 1319055) (lf 1319055)) (node (lf 96716463925156082222497824) (lf 123157785346106) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 121510733455517) (lf 882810542271004722) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326221) (lf 7453367392674450538516) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2751668233) (lf 3490139) (lf 8707773021182350671910) (lf 2751668233)) (node (lf 57728185999397) (lf 1080956277062172696) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388921869) (lf 1116998268757835840) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742763) (lf 7748299118475156291592) (lf 7315742763) (lf 7315742763))) (node (node (lf 82209907356971112272592904) (lf 107215269134360) (lf 7305793456577180106802) (lf 82209907356971112272592904)) (node (lf 11289920813158002606098) (lf 6862945485923151052828) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728595) (lf 860278797688422412) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 8707754990291166740488) (lf 16577880275) (lf 16577880275))) (node (node (lf 85232590957988797898440714) (lf 1116988376039227438) (lf 8707800059272789360708) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 7822257249148155150376) (lf 12953526441) (lf 12953526441)) (node (lf 6510256153) (lf 860285396503117862) (lf 6510256153) (lf 6510256153)) (node (lf 139105067180221) (lf 7674737324360576057356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4362346525) (lf 1080987066810892384) (lf 4362346525) (lf 4362346525)) (node (lf 1630403) (lf 15033172044) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 945860937456959544) (lf 778319) (lf 778319)) (node (lf 3473695) (lf 6936723459416915230756) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 8707610890496253411364) (lf 548869)) (node (lf 4362346513) (lf 1117024659922944112) (lf 4362346513) (lf 4362346513)) (node (lf 97926681115943859833552900) (lf 117661569302606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 1004411581171810364) (lf 1843297) (lf 1843297))) (node (node (lf 79174032212100) (lf 3440993) (lf 846770192460939306) (lf 79174032212100)) (node (lf 57728185999369) (lf 12482723864) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458688525) (lf 9150548936441364922432) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726059) (lf 738665108900970504) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 117658683621400) (lf 8707746006181656166450) (lf 79724190736521)) (node (lf 12550824083) (lf 8043537106642709839900) (lf 12550824083) (lf 12550824083)) (node (lf 102158438002440724053245970) (lf 860288693293219852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980582643) (lf 8707800026287440527368) (lf 16980582643) (lf 16980582643))) (node (node (lf 12550627475) (lf 927841589735833654) (lf 8707854102468317904964) (lf 12550627475)) (node (lf 1531963) (lf 7896071247040891846696) (lf 1531963) (lf 1531963)) (node (lf 794649) (lf 882810541465698342) (lf 794649) (lf 794649)) (node (lf 139104127525053) (lf 909804097522712588) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335443) (lf 3211569) (lf 6936804524210208047140) (lf 1335443)) (node (lf 1466531) (lf 95667175669776) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 138552827412566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876163) (lf 1062957277017636932) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3457393) (lf 936842187961401386) (lf 13624270987)) (node (lf 10994736874783047434250) (lf 981884780365135896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100949364644900102929465358) (lf 1117010363385823308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302051044) (lf 7674611221371986198536) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 7453367412465659838520) (lf 5570453523)) (node (lf 1515685) (lf 6862972507520915324956) (lf 1515685) (lf 1515685)) (node (lf 6241820755) (lf 1004392886789505044) (lf 6241820755) (lf 6241820755)) (node (lf 1135043461781422292) (lf 7231862344203410636812) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 85837127663780156267462668) (lf 954868679756505152) (lf 8707854109065387671632) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 9298122875837170237480) (lf 35738222026781) (lf 35738222026781)) (node (lf 8191345281055680184474) (lf 860288695306485802) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1126035162746568894) (lf 747678905225494548) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 8707755005684329529380) (lf 13221568645)) (node (lf 100617059377319) (lf 7822284257551779889168) (lf 100617059377319) (lf 100617059377319)) (node (lf 565257) (lf 1080959575597350958) (lf 565257) (lf 565257)) (node (lf 7047258149) (lf 1062972121162809418) (lf 7047258149) (lf 7047258149))) (node (node (lf 702640716170477700) (lf 3506559) (lf 990895278289027120) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 117653516156952) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523155985) (lf 105014501302310) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911023) (lf 8707664918298619166728) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046450943836164) (lf 12483584058) (lf 7305793462074738245692) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 9150566931048665137180) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 909832138022010900) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130745) (lf 76972793659404) (lf 16712130745) (lf 16712130745))) (node (node (lf 8117414157133615939732) (lf 136352529055820) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 12214435894) (lf 1564735) (lf 1564735)) (node (lf 53332555767837) (lf 111063492804656) (lf 53332555767837) (lf 53332555767837)) (node (lf 3285391) (lf 7674674278363839266836) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 936839987327270950) (lf 11208351879)) (node (lf 57727112241189) (lf 1116978477548142616) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 8855301948771138011194) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781959) (lf 7305541231908302716936) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 111057654333488) (lf 9731956871)) (node (lf 35737416572945) (lf 1117010363385823256) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192721) (lf 1004410478170505224) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124990160) (lf 8707709954294892953608) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 31337759285257) (lf 16107462768) (lf 7453376426261984362564) (lf 31337759285257)) (node (lf 66524816023593) (lf 136350717116456) (lf 66524816023593) (lf 66524816023593)) (node (lf 712789) (lf 860288694903832612) (lf 712789) (lf 712789)) (node (lf 2072701) (lf 7674692288364302270476) (lf 2072701) (lf 2072701))) (node (node (lf 1564827) (lf 1117009268907638868) (lf 1564827) (lf 1564827)) (node (lf 106115557171361) (lf 116561118134336) (lf 106115557171361) (lf 106115557171361)) (node (lf 139103053717661) (lf 1004413779524010034) (lf 139103053717661) (lf 139103053717661)) (node (lf 3522833) (lf 8707745989688981749780) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 828752495148138532) (lf 1106053)) (node (lf 12953329821) (lf 756683904919994384) (lf 12953329821) (lf 12953329821)) (node (lf 1026937276495052932) (lf 136353267253326) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709958095008) (lf 891820491177246788) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 92368641532036) (lf 3539297) (lf 7231925411090868355114) (lf 92368641532036)) (node (lf 101716168319113) (lf 14227767320) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388872717) (lf 9298239982621621616704) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 7674584199774221926408) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 123158389325848) (lf 8117477217419641045042) (lf 114908697043081)) (node (lf 12685090995) (lf 100066027552796) (lf 12685090995) (lf 12685090995)) (node (lf 118211795902611) (lf 1004410478438940684) (lf 118211795902611) (lf 118211795902611)) (node (lf 2072819) (lf 6051198665889813790732) (lf 2072819) (lf 2072819))) (node (node (lf 14698373275) (lf 1116999922186387510) (lf 936857581124190278) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 9298023796645367906344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 936853736994242598) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 8707800028486463782924) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409359877) (lf 3227955) (lf 7231970443788607258660) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 9664299024) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047012421) (lf 131956428636256) (lf 7047012421) (lf 7047012421)) (node (lf 1892547) (lf 1004417079401119814) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 846774590507466800) (lf 7453250302387237781643)) (node (lf 129204361715851) (lf 1135007169977434136) (lf 129204361715851) (lf 129204361715851)) (node (lf 114912858300559) (lf 1080987063388209228) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 846751500763267080) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 8707746009480191049784) (lf 12013723795)) (node (lf 1351829) (lf 9150422815860589019164) (lf 1351829) (lf 1351829)) (node (lf 51132995624981) (lf 1004396185324437524) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 8707601870102859120652) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386186381) (lf 1116998271643877440) (lf 103914386186381) (lf 103914386186381)) (node (lf 1423172670715281436) (lf 100067235512366) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1810525) (lf 1004413778987139114) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 990873288056373268) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 936838889426518052) (lf 11074183301)) (node (lf 127005875314855) (lf 1080943082922934288) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094281) (lf 8855446057362144362542) (lf 7047094281) (lf 7047094281)) (node (lf 1941733) (lf 1004423677276291154) (lf 1941733) (lf 1941733))) (node (node (lf 85771571798148) (lf 10939924496) (lf 909834881834975280) (lf 85771571798148)) (node (lf 131403384938639) (lf 136347495530520) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 860264503768612872) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 7453313342881852227592) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295474325) (lf 1335372) (lf 882808888037507132) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 9298275991627431346204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1004418175557320724) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 7305712370893166362636) (lf 8389615675) (lf 8389615675))) (node (node (lf 270363) (lf 981897979403911246) (lf 270363) (lf 270363)) (node (lf 516143) (lf 131953610063926) (lf 516143) (lf 516143)) (node (lf 68725718556749) (lf 120959097602096) (lf 68725718556749) (lf 68725718556749)) (node (lf 3457287) (lf 7231970434992514236436) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 8117396146029278461990) (lf 13356032135)) (node (lf 31338833174537) (lf 819747494782369816) (lf 31338833174537) (lf 31338833174537)) (node (lf 981897982089117834) (lf 9298113878533520130106) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121098345) (lf 8707493781512778776584) (lf 8121098345) (lf 8121098345))) (node (node (lf 13892706443) (lf 1597464) (lf 1062963868517138480) (lf 13892706443)) (node (lf 11215908654132681310224) (lf 1080987063388209176) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 132506252353681) (lf 990896930509520904) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986896947) (lf 7748515291257270468616) (lf 7986896947) (lf 7986896947))) (node (node (lf 84626873552489231146975240) (lf 16644595832) (lf 8707755023276515573828) (lf 84626873552489231146975240)) (node (lf 11511308769138242289688) (lf 783718699239850024) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 8120967255) (lf 891817740586237988) (lf 8120967255) (lf 8120967255)) (node (lf 14020102025499227553884) (lf 7305793435686459179020) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1826967) (lf 1117010366271782998) (lf 1826967) (lf 1826967)) (node (lf 106115624304800) (lf 131954281152576) (lf 106115624304800) (lf 106115624304800)) (node (lf 1135030266232520860) (lf 1004423675128807474) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326229) (lf 8117513229723985657876) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 936838887815643172) (lf 1597573)) (node (lf 15101075617) (lf 79169937670160) (lf 15101075617) (lf 15101075617)) (node (lf 6912860231) (lf 123159530176596) (lf 6912860231) (lf 6912860231)) (node (lf 876645) (lf 936856487451033668) (lf 876645) (lf 876645))) (node (node (lf 2885902347) (lf 3211625) (lf 7453367404769078444074) (lf 2885902347)) (node (lf 828755251310133384) (lf 16107044888) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59929625468997) (lf 1080977167783411788) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429734148749317144652) (lf 747672308155727880) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 936828446616682632) (lf 136352529055768) (lf 990889781536456754) (lf 936828446616682632)) (node (lf 12685041829) (lf 113260167282716) (lf 12685041829) (lf 12685041829)) (node (lf 120410953375891) (lf 1004413776973873164) (lf 120410953375891) (lf 120410953375891)) (node (lf 2072825) (lf 7231790286609372577804) (lf 2072825) (lf 2072825))) (node (node (lf 18143888187405) (lf 981891933633462330) (lf 1062958370959196230) (lf 18143888187405)) (node (lf 138001260109995) (lf 1116985074618302504) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 1004423674323501094) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 1062926485121990668) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 8707709969688055742500) (lf 2483134469)) (node (lf 15369314469) (lf 119856431841296) (lf 15369314469) (lf 15369314469)) (node (lf 5436399625) (lf 138554572243056) (lf 5436399625) (lf 5436399625)) (node (lf 1925283) (lf 122608834904134) (lf 1925283) (lf 1925283))) (node (node (lf 9887580933094851559428) (lf 3391869) (lf 846777889042399280) (lf 9887580933094851559428)) (node (lf 1053937981793255562) (lf 105558217064472) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191291231262545068174) (lf 8855446074954330406990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 936823494652854280) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 819747502097350696) (lf 8117477220718175928376) (lf 14161436819)) (node (lf 31339772796951) (lf 9150449837458353291292) (lf 31339772796951) (lf 31339772796951)) (node (lf 5704818709) (lf 1004400583371014164) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 7231889365801174908940) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914654638221) (lf 113262784528460) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472891) (lf 113261375242286) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555816989) (lf 105015306240048) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 7453286327881157722132) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1105927) (lf 3227973) (lf 990882084955062308) (lf 1105927)) (node (lf 8486322024707362447522) (lf 756690501989793816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 58829174317131) (lf 7822284278442500816950) (lf 58829174317131) (lf 58829174317131)) (node (lf 1876133) (lf 122610311299164) (lf 1876133) (lf 1876133))) (node (node (lf 3154255887) (lf 878301992559493136) (lf 1062957271447273520) (lf 3154255887)) (node (lf 1071961176664227982) (lf 1117005965339246616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965261) (lf 860277697908342792) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991999184976) (lf 8707691939896383438856) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5838675991) (lf 14228414548) (lf 7748542341442337062972) (lf 5838675991)) (node (lf 1515577) (lf 105564391079976) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 122605479460884) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599003) (lf 7453313345080875483148) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614215221262) (lf 1080977173353726030) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 12482871354) (lf 1564847) (lf 1564847)) (node (lf 123709890978005) (lf 129757338239024) (lf 123709890978005) (lf 123709890978005)) (node (lf 3178765) (lf 8117414150532183326740) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 882796793409601574) (lf 22541666230281)) (node (lf 26940786647049) (lf 954855485616750616) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 954868679756578880) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487820840) (lf 6936642379230459625480) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1187857) (lf 102265520603160) (lf 6936804531906789441586) (lf 1187857)) (node (lf 32439284424723) (lf 1135039055815114776) (lf 32439284424723) (lf 32439284424723)) (node (lf 1080987069898670224) (lf 860268902083624972) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056435) (lf 7674737322161552801800) (lf 2056435) (lf 2056435))) (node (node (lf 3959660571) (lf 927848737299611694) (lf 909834883848290372) (lf 3959660571)) (node (lf 106115288719529) (lf 8855256902879259574312) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120885273) (lf 1062972118612672548) (lf 8120885273) (lf 8120885273)) (node (lf 16980599021) (lf 882782499758440460) (lf 16980599021) (lf 16980599021))) (node (node (lf 1318945) (lf 1117012567442522202) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 14227767372) (lf 614467) (lf 614467)) (node (lf 794719) (lf 882810542673657912) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 1062930883168501780) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 7231925407792333471780) (lf 1597575)) (node (lf 417827) (lf 756683907336044560) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 119861129461846) (lf 118211393151111) (lf 118211393151111)) (node (lf 106994141370981130044981282) (lf 990899682979577924) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3285391) (lf 7674737340853250474026) (lf 10403029131)) (node (lf 32438747488267) (lf 864786790262095896) (lf 32438747488267) (lf 32438747488267)) (node (lf 100344827939109294114947140) (lf 1080980466318344268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091627) (lf 747672311913824264) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 13087506460) (lf 8117414170323392626744) (lf 1204243)) (node (lf 12685090981) (lf 123155772080156) (lf 12685090981) (lf 12685090981)) (node (lf 8929188018558074372242) (lf 105012756545548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980418773) (lf 8707529812508821061644) (lf 16980418773) (lf 16980418773))) (node (node (lf 51131384569877) (lf 1116999922454822970) (lf 990902975675990090) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 8855364989270316662824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 105014769352746) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023647) (lf 7748371182666264117268) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 8117450188125295378468) (lf 4630814725)) (node (lf 30239724199943) (lf 138548129792016) (lf 30239724199943) (lf 30239724199943)) (node (lf 663621) (lf 7822284274044454305838) (lf 663621) (lf 663621)) (node (lf 8929278100447367282850) (lf 1004423676739420234) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797112474236461060) (lf 3359103) (lf 101162049536048) (lf 9887797112474236461060)) (node (lf 26941189349415) (lf 1116998268757737496) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 9150593984532266614870) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 7231925392399170682888) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182728842672787832836) (lf 1134999476013858856) (lf 936849884542795832) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 8043735265026314502172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785941) (lf 882810540257738772) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 891789696731316236) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719730837) (lf 119859854393420) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980123837) (lf 136351119769646) (lf 16980123837) (lf 16980123837)) (node (lf 51133398229021) (lf 107764957872176) (lf 51133398229021) (lf 51133398229021)) (node (lf 3195139) (lf 6936804515414115024916) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 6936741474914936373286) (lf 9597689991)) (node (lf 1384489) (lf 954848888546885656) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 9150539923744552026166) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274535) (lf 630578717843881992) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154239495) (lf 1008895936393117712) (lf 108858631045168) (lf 3154239495)) (node (lf 62125695688745) (lf 1008922871206674456) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418129) (lf 860285394489851912) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225898279994892218925104) (lf 7674692286165279014920) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12282159239) (lf 14631067738) (lf 936852083566051388) (lf 12282159239)) (node (lf 31339772715033) (lf 117659019165736) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951382) (lf 1004393987374891044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 8707691942095406694412) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 963886881576763476) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241712) (lf 131953878499386) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139103053766813) (lf 1004410480989077554) (lf 139103053766813) (lf 139103053766813)) (node (lf 3375377) (lf 7674728321559367811092) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79790579942186610048679940) (lf 3539291) (lf 936839988938145830) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 1116985074618007576) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458688581) (lf 1135012667535753280) (lf 51132458688581) (lf 51132458688581)) (node (lf 7181262891) (lf 8117233999950018412552) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907429028706310520840) (lf 10939367448) (lf 7453367409167124955186) (lf 82209907429028706310520840)) (node (lf 11289920815357025861650) (lf 7084306414808068325404) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 50033618231379) (lf 1004393985764278284) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 8117477194329896861704) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361555) (lf 1116999921649516590) (lf 8117513256112264724548) (lf 10537361555)) (node (lf 16711688377) (lf 9297996775047603634216) (lf 16711688377) (lf 16711688377)) (node (lf 991317) (lf 1004400584578973734) (lf 991317) (lf 991317)) (node (lf 139105067049149) (lf 891789699013197836) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6509830173) (lf 1080987068958376032) (lf 6509830173) (lf 6509830173)) (node (lf 1663171) (lf 16107044940) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 105015709335608) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 7231871364596804927524) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p29469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xace11282b2856f089415b42b5844a0ad22d2c6010b49102e1fd840a88230fec208440987f6102223ac3ff08e911be1ff846e88db0ffc23644b78c0a12da25ac605096912ee30284ba869f0f541a7435387aa0d4a1aac3d506a90e8e1e983a2873b0f4c1ce439b87a60e6a12dc22304b5095e111825684bb088c12e42b9844a0ae2291c4010a451476200851c84ab088c12a442787fa109a2b1c6030ac5158630185608abf180c2af434d87aa0d321a8c3d506a10c36113830c8577089415d442987fa10a2212c3fd084910861fe842088470ff4211447187fe11c2239c3ff08e5148620085208ab7180c2ad455d8c0615721f5c3d107d50fa61e883e88c1f17fc30745ad8c0216b22d4c6010b51169e30085a68b5718042d551b787fe46da306c5ff0c1918462ff8610a4db0ff493652618ca648c228dc4010a352e3611292608c7b18f45c643c1841e0f028f8c60323e147e61ea91f8a4f7014444b48b18d7e1ba23f8c8b10fe10b5612a825b0cca0b5293cc0e90109205e4588816906b22c441a527780ce07d293ac6bf0dc920569158814a4e7083c1f752718ca21042937c69f0d4218fa167c7a7059e07d2936c06f0cd610a2926c0f101da00aa863c5e10c1d321e7d790c703363d1228fc4010a3d2b961eb80e9011d1fe642987f895471d641ce440f808e103a2b4c5830af615a45724a6f8d761ae431f436186c22a8c538835d14dd2a8e1b4836316e10d861b5836106ce2a8a5bcc6592499147e382851e957f2de455f4c5b98b62c8a28fc1370a3d31c664383a718e1484e90990530c7d316e5f883a717c12e36317801f04b50e7e1e9839e96f32e341b2835b16f12e365c6835f18b52afe5568a7f06b22afa935c12d0a4149a6829926780c6096a28dc6010c06146a829c6690cca1e9a17ec21f05f93e863ac839e9f3f414c7cf852d1f41414e29c853120a54756200851e8fa722043e94821a3aa2082932c0d705910e861e983a0a4c70f4c3ac83a0a4c31a3c05682b885af0f5c16b525f85a6497636386c30c7d3e1610e809305513dd67c2925d1eea12047ca525d9f0a497423f8f78a4bb12147c2cf891f0a125c7b8525b9f5205a475652598f2a1d2292bc7ab0ee149562438483230d494601c9250a4a7087404c82a8a4a3192420348198936192433e83f5043a024c01c82a91032101a42dc88110b5493e8f681448fdb22043f647ef90ba21143f7524d80a6033a925c62b0c5a1d928b8c66b22e10fb61e8821707d9492610b83ee858f1ad41e782e501ae0b1a923c0e902310f061e083eea48b1ebc1f052438bee1edc2738608a483084c1f7523f8c9619f410e809304660a9c91ec871100548ee91287a6a4730ff43028603085108e610a8238a46f0264153482b916620aa08ecbfd0d2630ca08bc11d03ba045a309c5ff042e184a91ac1370a450cfe1e6833ea42f0f2490b523387fa01a407a8428a463012c067522f814611ba916c6030d5a00ac0bf81f4a4330f243db92192442211c915c8c11041068e2fb8609034648a644287f591721fd2912c7550ea618fa11cc0e90235033e11082388197032c00880ce84b3088c12c51bf814611c28b8c223237d3e067c0917d244a45c27c0cf81090612047c74f81a336126c7c043f187a20fc2913c1790b29489624484811ee5488e35a82df0db9488635a823d059112e630280f50971487e05184728a231d6c28885a8a43b17dc10592170c12486e427888b911a222a90cc3cd06b2485e10583e4a42b01248f0802aa4271ae43d352118bfe178c307520f8c020f4c3b187a6881b0144206520d842e0fc20e6c0e9042604520e5c1cb03b20732118c64704611f4640288b50fa1482e08780c6a41308644018230a40f1d643d352059136201a901c279045d48063138621084908ce10c8037046547fe33d8696a3fb086411951fb872607d244dc8af113547de0db810d018920668fb8818a3f31cfc0b18350a3ef22cc42a51f58d9a13d242fc85f1166200a8f9c025002210328f8c73f02c6157a8f7c14723db20243f5c89f0fd547ae026840ca3d307740ed82d70f3a0d4a047c6bf05ad0236047800f011947962ff86128d3b0ffc8f246998d3a185c34c51e78cf6121434d51e58d1e02b423851e38ec20e728f0c12b025207d28efc3fb0ca2103225cc6c9097147761eb86c905ad476e1fd84ab081a188c23851d987ae0b52416c6050d9212f2003c007000620b28ebc6050971475646088a0a39b22cc42f489787f64732438c8b310311f1e3e388708f831f0444b48318f8e20c28e9c3fb0cb21032416c67b08bd204640888b51059474634d885f116622628e7c8b51021473632a854b08210b461eb82d0a3970fec206480f9166203a8e4c82f103b22bc40e51c791121f8e45487e28d5b05740b0802a8d531ab431186a8a38b057c0ad802a87df0f441f751c38eae06142d451c181ae0b8408151bf80de096a1f1c3c907c546f60408083005546ee2be857b0aca2b9a8dcc6d50da6451289bd1b92256120c89b51b9890e12648934ca7959e32c42b88ca6a36f06040c28472a27746dc89d849b224d46de2448483225d46d624d9148a367112c8a7422f843208ba528ca51192b135c27084cb192929465288caf09c6293a528c4d509b2130452851b180ce01ac0fa51af809a10427f7c5290a663fba8d6c20b07c1) (ReplayFast.packedGroup 6 0x2da29a8c69318712d262e485cb0b662d229a7c04701154d3654d8693152d4d2e0a781c2a6932a642bd8a8ea68b084c07481cd268a0fbc1f883b506e24d2416b806324ce18ac15c801101154d2607482cd25ae4d1e008801901154d168ec82d10d8e0fc41be837124cd4d0e1be83f0a6830efc92042d586e20b5499fc00f0032033299ec1830772070a99dc3d3030607d299cc18307412be657c85b515d54cde36480f509754cd60508687056d4a8625f92b718021354618522b84164a82163c207058e1ee4915884707c94bae0fd87ab016a4baa999c0d903f6134497191c702014cc6078825105ad4cbe285855ea65b144c2a6532b89ea4c4e3649312a6530b44993c1eb06a94c9634682b8a64707fc26d92e2a6431d343b9531f85ca1b6a98ec043010d4c6e4348888a633058c2b0531785d62d9a95dc7ad25754c5692682d68b4f10041ff85a6a62703d416b53118f9e21b2987c37707e14afe0bb874f257e0692913c077244d4c3628591f0a4bf03d492f530b84221842984c0ad056d4c1e0f2811aa53b011c2054e9d84164a72747cf051d1e099c74e530587c606943fb884ea5d71a4c975530382fe06048de522d818648b21c8c17707214c060bf818100550e461d58390a3ef19cc03d86d923ee0412433c87710cd4946339807b24a14bfe3ee889ca5831ebc1d492c0a5fb3d1479e847f1e814bee24190d6a5f31cdc3d352f788aa4bd635b84a68dff1bfc3d352f3807202f2978c065010d4bbe9778499090e433a977d0d309064392976c7570bb21e22975c0d70d6a480a974c177074e0692973c3ad0f5e0f8a972c1fb25c60eac96252e38b9a1eb430443918e9e0e42970c68705694b7e3d783e30ee64b764498848a5b701e408152458f6e491492152d9809a102a96bc2d105ae1b0c15c52d583aa4b02969d22b0fbd4b462ec860ea59f1d4422a8594a59b038c25452cb8ec616b2964c5ad0b564b1e28585f2a58b1d3c2e687ad110a224c3b852c381b212a421e86dca5830f8c954810086171d740c3830b07454ab634987ab0baa05e43a684550ee64ab42ca52bf8ee61fe445e52bd80c6096295dd2450c114ae63288408a56f08442f28610a56b08448f252b3830a16aa958c66b084d4abe3a68594a55b211445d529fa40a1a6a3c6c1ff253d1b7e3ce85608db31b7c3c686d8a5571ee41f152a98fca213a953c6030a16470a952c0e923b14a8e2f2928ca5431eec1f1529fa48648a40d2529d8f760f8c90dd21b0c114a6e44a86dca533434c2478f44a52f028c0665295891a3cf2949c7570b5522b642888aca5230854307528f842a4792946c2110c1d4a2e90c8088a513182444588aaa50f1f9c43f5285a3ee040a934c8650fbd499635f91d8a4bf1b248ec52558d6e0b22928c10323ee1b7242cc7c710b149163b9923791262212913d1c702054886139901aa41b0f44906521d841e0fc290cc05f00c207d23f9c7c90fe5484e0eb8800a407040436d91f78fce22b28f4c74d114d470606c8102a35b1af437450c781da0b4255fc6bf05a520fe41f888e9193088c90942cf87ae0b3a16ac22305a9231e1eb925e918b088c93441a383fe068a461c2e92431230616f922087930f2490e48bf8bfe431a45cc48924a922de24d9250916b0f3c93248b386c22afa457c3c9248922a633f9236914f17e4913489f83be47a2118c2190461223602091f69103191c90142fb843e0bea115c21904550f961e483e4854b087415242a9843a0aa2153c21d054d118e1fb846290fb081c8e046098bee18221a0c3cd0681090e10d8242848b086c12242c9879e0b2222fc3f708bd0cf61e6833c845b086411642a3843a0a8a17fc21f05fd214e1e491ac87c30f241f043df87920f7a1eec3c907b9101e1fa84068a0f0fe428345938bf2164a2cac5f90b29129e2fe84a68b2317e42c847cf90a61f3a428c85310a120fe429883e8fcf214c3f341d7911a075a3fbc88d0fed21ae446886a908b223443e47e5911a1f92006c84500192036422880c8fbb21143ee47c991021f223edc8810fb5026e454809a80bb22a402e48959152229a434c8a910d1208e4548822912722e445b4877917221da431c8b910c51ff646087fc8f9b23043e647cb91821f2a43ac8c110e9219646088649077230441d4833918220ca0bec89f02f9210e44f88429073227c41c4829915e20a23ecc8af0fb1209e45a88268c3f22cc30f47bd91661ef2437c8b310dd1e4e46487929123230c3c94801918e1e4a3ffc8c50f251ff645f87928c3f224430f47fb912a187a3f9c8930c3d075e3ff81d68fab1ff40eb47cf9002075a3e6c7fb03ad05f63f9817c81371f5404d405d8f9e01723e5c7cd00b900363e5800c8f931f2400647c58f8a00323e1c7c300191efe3df800c8f7b1ef4006528380a2151c208438f87960e3a1c8c3cb072112962fe84a4895317f4254446187ee1182284c3f90a113fbe29b8feea4e30fec9384aa387a62a8a207c3fb081d499e1119266a35f0fec8d74fa187a63e82935c40124d5490e1049242a42f1eec90b52538cfe494a940c213248d48be1ff922ea46b1c1491a521f87fe487a93fc64b046548461089210a4fb019490051bf87fe46fa206c3fb081947ae1fd91ea8a231804288408f87ae023a8f1c3d323c5470e2ef91c285a70f5c16942d987ae0b6225ec6050979)) (q (ReplayFast.packedGroup 6 0x5146c693a91b364ee4403889b01be331c1e983c707ae0e9c1d686950f7236146c083151afa0bec37986f10dde05546c883410a7a20d461d86b50ffd36169e98d79277a357401d8cfd90161fb44d34cd9a7a626d46ca8d79100620ac9de8d5d0076202c3f68147028a36349d48d9b2772064c403889b01be0f4c1ea93ad1b0a0e9c0cd83ad05fe33f434d8d7d235e0c5437d8d871b020c342468167002600846c7920b19b14eb606f8323063236046be835b05f94ea69de8d5d00764f4c4da8d951af2202c3f68145028e200c41580df07a61e040b58d8106460c546c28d7d074e0eb417f8c6f0de614f46c84d998dda0bfa6c6d3bd1aba00ec9e98d7910161fb40a286410c9a361c9d593d09af34ef46ae803b23fa19043268d87275636324dad3d3277a357401d89b519b2363440587ed028e05140cf81671af1363666c93bd1aba4ea49ce4d799b0a0c8c6c049b5a77a357401d82a11b0e19344da880b23f926d69de8d5d0c9a4f4c01d87ed10b6051c203819f092e36146cd878313690a8632a93aa81bf4ef46ae8d990c8e4f6401d93d323fa202c3f680df1b0a0c8c6c082a1134f05ac0a242a1a7b2269c06f8d8505422ca60e083d307a21e141e242a1a77a35746cc864727b200ec8fe880b0fda4f4c6bc8147134e0a845948d869af30a846c38cfd27b206746ca8b2981be36149ec83230caa151420793ce854333f49d68d7901be36149de8d5d1b32191c9ec803b23fa201c44d880b0fb60f4c1eb83d117662f541508b291b364eec24c84831b2a36343c393df8d0a4f7632786aaa7774ef46ae8d990c8e4f6401d91fd10161f6c403889b01be36149d68d7907a60f445ea83d717660a845948d9b2776064c3c183c496530f4c1e8849b0d362ca49dd53ad81be36149de8d5d1b32191c9ec803b23fa201c44d880b0fb60f4c1eb83d127860ad41598d9b0cf2024424d80bd0d362ca60c98767078914be24d93be81bf0f449ec813b03be079c1d280df038633f40cd8b1281bf037c9d68d7c81bf36649de8d5d07a60f4418a93c91b02364413e852f01be4f72297d3bd1aba366418a8d81074a191c9ec803b23fa202c3f693d30276077c0f383d507a233f40e1819b165204fc1b193b1166d037e9de8d5d1b32191c9ec803b23fa202c3f693d301be051c298852f1b0e46bc6ca40dfa77a35746cc864727b200ec8fe880b033e0eac6ca80df0a62361c8d7c655235d4f761498b7aa7b70eac5ea53d99a520ca46c093bd1aba366413e83d116ae4ef41494c6b8a8a10224dac19307a60f440cf83c51b09269e29a8d9481bf1fb49e993bd1aba00ec10c8cc707a60f1c1ea83d707a205140a381f9136a32146328c3f18ae269c38b817702aa320c06f9364936b1fb49de8d5d00764f4c0a3814503f2086466383d3078e0f541eb83d10e3a1c8c64889b518d63174621936502ee055406fc83703ae037c06d87c8a7af1be439353d59b0a0c8c0b58d80a35f15148d753d3824604846c893c91af94f460b48cd8a7930f4c1ea81370e0a0c329dcc67d277235e2646d3b701713166646836318b14eb61e983d117aa4f349d653bd864e36049de832b1af735ec6c253bda7924f346bc83d307a22f5418d832b277a35f29e7cd8107a233640b38a88a79b0f4c1eb93b4a7930cac9e453cb80a6196420853c999fa0c9c6c083d303be079c1ea83d11b0a0cbc69481c303362c3c5888b1306ba0ea462d8717164935ee1ed8d7aa78f2fc41ad8bd0a78b0e240b48a86a7870f4c1eb92e0a783190c9dfc6d10d2d4ef61c48d84a777024c05e53b987a60f5c33c867b057602b46c64f85871219f47c253b78fb2201a9dac0a105654ece01d814523da08ba9d8c7a10e914ebe37981270a0d4eb61c48d78a757011c8e553a984ee35ea9d3c3d507ae4e960318254a63f1ad498f53a389d247929d0c3cb0e9e1ff29cfc833108d146631684250a311c0e112822305a5146628c85628dff1c0c37f47738e9e1dca9cec03b04554e6e05a81fb03494e6632a91eaa72f08542778610a72b1c3438f925ca727085427791e4a7231a1c35152f581c64bd29c7c79d0dc94e3644588450c12073c2ca538b831e1d8c2d4538981ca039c0155387a5520f92059c0b302ea06921c7c1770e9e0e3a9c2c73d06a94e0e3d685b50c111cb627a91e482b31cb40ac8340a703084c9b6c38307e14d161d58bde85ab084c1e880e9268a4db416883ef07e20ef41be82d4a6ff17340d25371a06e3b9c13b90caa57f175495f536d84260fbc10980e9268a02849b8936726fa0ef41da837126d94df610983f0a6ef09ec80d5237a6ee4dd23bad2370ee94dee1bf83f0a57f0eac95f537984260ef41f74cab8b6a32aa9bbd377050609d482d5377a03a09f487a5375a6ea4ddc8158277217d4dde142827f201d4dd67568ed504f23a229b9d1c500560c0c1a8537187de0ed496b536f8d5a15829b6c2b90c56096c00780cca6d7162461c52158142089490a5369823a30ba9b3c21326854d16109934326894d961b181550e560d0265cc5770b0632e29b1cc310b162a52533c5870b0a299a616d363185a16dc59253638b6a173458e535b8b0e4d6a9b0c1630ac54d7e2da8a68a6bb1d3495d535b8b0a2b9e2b68ae6a6b305fc0e151759eea22e48ba849b23414d5e2c48ca6826b04d409881f4a6ab15c461253538d26) (ReplayFast.packedGroup 6 0x43c4da42bb8f064f7a0cac12703290a8e0b58dfc832b1bcc2844097812e0654701424180a208bc1308dba832b11147054097812e34342228d1e824b14dc0a3409b87124f9c680812107ea0f541eb83d1033e0eac1d38d1d01b6348c3c08c5d18860be404d40db890219ec34d409b80a2086c1e983d7048208fc3fd87bd0cf2024415d40979ca20d8404d8d3f00763774665805106620a8c1d78e270c9647f4401880b1012201c402887110561fb444d87c1012e36a470786230c6636fc39382610e86388c32f93e4812f210c1ab812100a20f1c1c4867d032a0bfc17d82a505521dac3b486ef06720afc16282c3012e200406d81d703f204921d7d3f10c9e36a41c48dbf024201441e983d704c20afc9ce8b6d10060e044158d990e4d0a8e69f805107a6077c0f383d70ece0a8c71393f10f0236a470f81c70712067c9f98b26854700ec665864b23fa200c404880710e220ac421889b032a36a470786791b7e1a540ccc6d11c4506560908051078e0e2433e82a505520bfc1d883b305f61a5416282c3012e1bbc37887b903320ce4909409b8662026c69a81950a6e01441eb8db7057e2ee20cac03f0c9a47f4405885b1b4614dc8fa93f1080e37942408df2813700fc32691fd100e226c401882b10e2026c29b81951a5a47d49f88e0f1a8e356433c8d3109024efc6aa41958712065415282a30c3a002c17f4195a58201420bec6850d5504961c48843075e080c3d783e5109e211c0eb87fd024a025c3a6817c81b70f4c1e8813f075a2ac204dc64d007e01449e993f9013608bc13093cd1b3d026e09083f500a2086c1e383d507ae0f44401880b0fda216c0a38145080e06640ca8b7d074e315c61f833905f2090411f861f0f7a19e422d80db1c1e026c66487d496fb01441e983d507ae315461d823d18da2df29fcc1210c9a00fc02883d307aa0f5c1c491fd18aa30ec405823d0fda2df40a28c6d8702162c63653d380a20f4c1eb93cd1a5a0e2461d92c1857e34c2905c80b10b6101a728cd6b088a35d26b4c20725813586121861b05f933ee39183c486c30d8418d8cfb062a0c646b38d69279a35846b18d4d80a20f5c1e8920a86c34f2402883610c9a386c18a831d1bee34fc131803b27a64e7440587ed0df714ac4d34361a7f20c741b08d4d1aaa4f247288531024600fc02883d307aa1bec18a830d1bfe004c00d8263045e202c3f6814502ce021c67954018aea141a9ffc03f240608ba9fec021002603229fdc019019126d602089b4a6af004c01080c6a407480c0284d4da7f20c749fd93fd19ee4f246a6805104c603dc01f8319045e34ec405880710b620a429484071a624d5c69691f527e2351c2408d58a7fb4fec9fc853727a6014401f8cfd84c633f411753d3823e4f4a9fdd3f927f60c5468353fba7f60c542238ce0a7f7043c18a843f1bf54fe61b08e22a7ef09846df5357857e0f6c177520b857e0f6c5d9520384c2098c6dc4e17857e0bc2707c3d307ae4d5a672c69324050d86222805104ce08b46868803100e21c4407882906c233947078e2724160144133822904761e941e88319062a380c6fb86e51b7e0a4c1ed8b8a9c1f01049f88da91c1e36fc028865f04ce0afc12282f300ae03dc0434e0fa7e236a4028865f04ce086c3668dbf0daa0afc70b82451152043c02d8e131c1e12ac27a43619006203c68680510cbe099c02c824506c2389c9f893f59b524fce15f8dbea7e30f4c1eb868726ad0d8602882670cbe01c440287c106c2482c33b43618452014411d83d507a20c5414b83611bed4fbe2c78460a7db00841865205845a481434b53eb817a17048f353e9a7c6200a9f3cd0123ea34529f2c6d10ced4f8e8e6845e953f0b941768a9ea7c31be48ea53d986b628a29eac35b175d4f4e1e983d50df60c329e8c36306d22f129e7c62b0d55361e1e983d507ae0ad46c382b29c6b2d441708b5681bf18ac351405181be014471a53bd8c4218ac35353bb85ca4c7c41088b4a7730bb41728c3ea75b1a148df53a98c9e1e04393520b8da236fa71ad20b1c6a388a9abc0a1057538d66c8842d1c69487e04980b8a417364422284391c1d47d61e983d719d31a3c05682ba80a3037c02883d707aa188412e806319d13786401822c99d33644674843b08a238d2674cce9087233ca563c54f194a4d5c5634d9b8a9e2b1c2c48ca49adf19fc22f4d4387021d22653c7bd2411153e2a78ca70ade15dc5654d118c5611c2028c0df081201448e54cd387aa0f446694cdf8bfa038c0eb4cd38e3a0e12028c5251b220f4c1ea83d7001e004c0168051008e014c026825504ba097c316830d1a22334c71a8ce91a8635bc6f08647024208bc40587ed02d20512669ccdf1aaa10f46694d95894603dc8fa4cdf87a60f5418685250876335c66f81210456202c3f68147033a15146774d119a3e344421e8cce8f931f244054d9187aa0f5c6c7c66b00de09726c6c46d08de361e315801904b935ee342921e9a53194420649b5810e006406340df936a34a46bd80de9b0300fc326840710ba20348fe4d7b86520cb46bd8d809b0b025440587db017935f6255869c9af301442a3840a9abb019421349b5936a149429b8d8719b319542044cc78da21a524dad3d3277a357401d8d7910161fb40a293d519b24f4c4da8d951af2200c41593bd1aba00ec40587ed028e))) (q (q (ReplayFast.packedGroup 6 0x153c7128aed24f6355a576c54f1c4a195428d8169081e33d2575c7850bd11f163e387c495d3019491c4ae38c0618145e44ad99c4a153e2a7842d1c6d2b5e31093ce95ab19448f54ad18f0217fc30085490bd12b362418406959317fc3008b450ade2d1a561c6030c021814237846d004218cc2914aaf8c021814056868f08e9297e3c285ec8a9f180c30284470846019467a451b999617fc28d856d1595146e300851b0bfe153c3b385e919962b0c6218e430e3a17fc3008a5f08aa2aba52fc5ff0c0a297a561c5ff0a3618042a787670bd2397456685451c49298602991d28a9f17fc3028a611cba2b0c725854f159a38942788ca709e5153e5648ccb0bfe2b4438a854e9593298428d8ccb0c022b545648ac509fe31b47294ad59cba2b347128ad31c8612248d78d2095a71804302846f08da00443118410959b32242408e4295871e8c2ff84bf0dc62b0c5668acb098a2bba566c4c3099e2b32561c5ff0c0a2b4c56184db15a9298630086051886390c5308aed15b211545684a618f02146a52fcad30ade2b5a28dce570bfe180428d8a5f14c207840f48ae30652071a571c32314c12b76301860118c12ae630186010c0a1084211862b003211d217dc03f05f52ace24c8406955f2ba42b78aea8a37298472b81e103d22abc3c18329038e146a557c79915530c8c3c44aa7849e18fa530ce570bfe1804553851b14bf298452f8ae90b9a2bb252fc5b70b822bca28dc5ff0c021c8c387851b1ca6149c56e8adf0b6e297a553ce011cae1e640f781e103d21e7c3008aa71c1a0fa40e481c7029e0c740968351073e394c55487891af6390c293858f15b92aa63008aa915722acc1d48aec954f07bc2ff879f0c020f0c18c83bd06a22aa45748aa715722bb41ae85c515d61c7456e4aa98bfe18045578af315762aa42dd835d15be1c745784aaf8b6a16c45608aaf15c60d7438e8af89997180c5484ca7994e33260f981e10ca24eac8f58114994f1e8c3724c898c0218149178c431a42126c72e4c7387ca4a6c4264c71a5ba1dc261dcc3b1a4104b63018601025931b637c851a8a3b070c2f5412d825a1472630c4012469317619982fc98ab344c9368cfe988718043028c3f8d0a11b261dc6030c0a11242178cd11a262f26032842296fb300c5fe85b517f52db62ea84df016a07ec3d583ad05da4b549824b4b8ec6063c1d04ab1875a0eac5584b2da5de4bf2594c22304420a4a593c06f25612a761dd8fa094c329849af8a6290b315042074387870e0ae2421c05b048920c604a848727dd20be401927e80bb01743ea481f89fa16bc40f45a58eae169240fc5a50b1e121c64d48118d0e1aaa3fdc6870d4d1efe0cd91ef23f91dae34284708ed31a3c2394697892a1b3c34b46f18cf612241d786ef1b2a1a5a377c095091202e230bc5e90be606142d643af812a19ec1d745098686096a22dc4eb08490ece8e787be875f122422f42f9a49e49fa154c0ab015a0e82152c73f26c10a8e31186210956109400c84708483025433d848923a2117a11fc03b07120484154881f10e220c440182ff0c3247f20a3c0210199026e42c8406812f39441b080970a4a08fc01f864d054609046828cf71a1204848fe88031016201c406882b0fda226c0a3819f0136347417f853d0de6346a120c2a50c9a00fc29283af1a760904090880b0fda051c0c98447087e338c17c8e08875f00fc32691fd10161fb415283af088a35521d7c5250242051c0a28193033e0ecc223843f075d0ece38e81ed0f4214f42af83d307a2162c2ba8c70854b193401f852503da1e841e88d351bb647f440588090fda216c42184070e3a1c8c15283b3033e0eac1d38ded192214f42af857319110ece69a852503be079c0a38149024637ac29e81c70c1e299c15dc58b16950a966ed8d350a4a0f4c0ef81e7054a051c1d981231bd614f40e38ded0c1e172459642a58a4a07b41e987a107a2067c6f6853d17aa37ac2af83ad024631cc2ba8144854708fc04b8e5106c20c8c326803f08b6193401f85250a12202c42d840705462ca46a882a508fe0aec6a342a3807e142440587ed07a60f441518dd90c2e064c67d46178a4a05ac0a445098c9a4ffa151c121007e14940288803101620ac3f68147028a142419a82a305f914260c98447087e338417c8dfa85471bcc0ef83d5054614f4307858b0b0e1c74630445b8a4a01446828cf71a0e048467e42a59aa2125c6ac423f812e39441b080511bba343469f823f066a37dc1918ddd00a234fc11f81210076380c22d91fd0c2e18643258e2727e236a41c4939d05fe08f4417881d0549116e7018ddd1a7e048401d85251006202c43787ed028e05140cf8e1f0242149429e8e1b0de6500211fc05127ee00ec09080510a121bba04bc097047e116a377c6ef100608bc30c861505fa204412146ef901e20ac6b04509a79a4fd222dcd0d06c237749e68da91a7e01441ea83d7064637dc6df833502d60afc54e423f812e39441b0805107aa08fc6828cf70646341c19a853702d62a921e3c4811a450bde3e68846847f08fc299823f0a6e2ca46a8429f83fa4c1211fc23f279a368c14f83231b4d0a7e02883d5066a2f2211fc23f088a37c211fc3c700a20f4c1eb8bd917720bdc14f864d007e0fd410d823d047e329a1e3c3d517910ebe67782f91c910bee905822e85f3) (ReplayFast.packedGroup 6 0x2df222cc0530a361e640f081e90c020cbc67c8d53009635ec6a4831b06560c9c69b839f038e34f469c83e9019a11640508d4f1a5e163c1c48bda88b331b438e874518b5014e22c8c4308b213fc28d80530a5e1514282405387f213fc693845d08b22abc69783ff0c0618040298d4f246a31b469b85250a82350440c83890a59014e27f83f91a4e195c27e85e90a9a014c8e545e989fe116428d852f95a614162828d408a5b0cac69e44ff8a361164300860509fe2be4237846d003218ac91c87d68a071fe43c944ff8a962b4a22ec51b0a0611621fcc4590a3613fc22e8d5b0a5a0fe45618e548a5b180c302865f0cba2cfa1fcc52d0c8e0864300860507f219e4236452d900608ca1fcc3f90c3e1bcc5644503957210e471c445d88ba140c6994505937210bc6a245038a5a19f4049845908ba00dc28d8647043218043028ac308de11b46e680190c56188c91c8dc50cba140c24e849b1ba24a0c6e0450387f2180c300860517f62fd45fc85050836140c3f9452d88b22abc22e8da089ff310c22c445d88b2310c28d8c61100e226c3238459155e1e8c2ff86050dca11746978d5b0cfa1a5c2788d4a88bb1e8c372851b08ba13fc0968c61100e226c405885b006e191c300860515a611b433c852f1cb23954714852d156514be9df849b093a388227fcc61100e226c40180370c8e086430186010c0a2b0c237846d0122006433c862b247213fc36893bf184630a46068969093a393c4188e3289ff1494405885b006e191c72c8ab30a9638a222ec7a30dca146c22e85470f461b9428d8c61100e226c32385ff0c021814236867909e213fa28ecb6316be15c453544ff8f461b94058851b03e617fc0f0860502322944726852f1c31117663088071136202c3ed80370c8e17fc300860508de17ac2f4846d0122064c3b38679016e03dc07d84f7198e393222cc51b0bfe180422e886109fe191c01b8ad10bda318440587db18121164723869b0bd602540c980bd0a3a2d0a34dc5ff0c021a6a22cc51b0c8e00dc6308459116d30262a384451c2a116471445ed88ba218427f8ad1006e146c3238dc91bae49fc22cc4890cf602542a485ec88af116422b8c0898c300dc4404af389e2386252fc4f11c7513fe22e886109fe2b441978d7689ff218422e851b0f461a44372854915e6297c27f86d1065e359252fc32f1ae513fe30186011832308c27f8c288d3706fc2f545ed8bfe180440588070fb6226c05e869b03261d9c2f648b794be15245798e3d1016216c45b851d1c2922de1fc8529116d2d1e32f805904e609125a1c4831c512cfe71c926d1b39297e0df85ff0c02152452f4b3b8d0e0ae2579c53f02592bae32f865d1abe49b46b84ad98bfe18042a28aeb0a392186430845c9373180c30284490846019466a486183c207a40588861038626e457c8d40937317fc300854515d521862ff860115f235042a285ea90bb180c302865f0cba34ac9368d4490af114421c8cd515c6351242ad311094d20c6282841b0f79207e30186050cbe19746c4926d1c211f761fb8195024e1f123ebc4391c211f1e021828d0c3b018c04545c78a3611446788ae3087238ca2a7c6030c0a197c32e8d9724da38ca22ec51b0a9e171c93d87dd0c3a388424180390a3619146368e4f012a0fdc30186010c0a1f5c64c8c9b192626e420385030a0a117442a87bd0c3e015c20d87c68faf31b42948e4e8c3b1f743cc88310c8a207c299848718da02c430e87d71ca9207e296881e9063121c63686011c3a163c5fd47d78bfe07840f48601193632742da85b719461f5c59d47dd98da38f471f8e150a5a12645fb47d78f0607222e3cc6d016207840f486011aa635240e28d4f0b1e171c2938b3e8b8f35246a98c6d1a9e163c2438799103e17fc30085c71951153e058851b03c207a42a78d531a92071404a84870a4a1f5c43787dd1a4e191c01b823310161f6c42d80bd080e06846a08d3d0a820c646a781951a6d1f7638e832b064e34f469c81a10e8a2c8a3ebc71d012a121c30087d7100608cc693832b064e34f469c81a1017a00e46a085411a9e163c3a28b468467191c11941958b1e065230ec49d0072101c42a885d10ae47343ee889b15e5153e28d85250a96150c2a788610126087430e8e4f1c7e38841fc867f0c8a00e4241840710aa2174437831d1bde049c3798507001a187c2a880570f8f196c91c8e328c3b146c292854b0a86153c4308093043a1f1c71e8e150c8a00e424c840710aa217443788310c3a2b6418e8de695b3150c71e83f90a4a180c30281270a0e00342a88057084638aa418c86f07f2024c10e831d1bce049c3798507001a187c2a880570cb648e471547c78cfe20c470e858f0f8d20c633f84870c8a00e4203885510ba47344068831065e35cc4408dcc90c336ac6d78db11b66191401c858f159a21544378195063a36922a7c5430a9614942a78ad915f2387470a8e210b1e19ec3e3c83110c21f1c0ca831d1bbd2be6222851a95e7025433d8461012a4faa56cc51b1c8e396472a8e290906163c3228039080e2154437819515930c746fa454f8c9e146c2a7854b0a8602c430181e103d218040e484451c3a38547108e050b1e06845a1871d1591153e3c188108a372b642a7851b0a96355c0b482a119e92bb62c48cb88a3b46bc2ff81e103d2180493d851c8a9f)) (q (ReplayFast.packedGroup 6 0x332e3908cca99c3043c666c04101910aa63cb84ad055211c2665c657206e1e5c5b48ccd19962d5466fc315073d336e10681c299ab12b48df4cd1a57a1b248df4ccd96d2332c5aa81d903060fbc6364ccb87520eac5ab927315f532e6032842497f709b4142900717f61c4c65c4cc78f2e2df461b837d062a2fbc1cf83ad03062c82662cb7d062a30ea65fc4b124f9316e311862118b532e631186211d2a018c95e8509059a30ec812900b07122f7c3388be097f7188c3108e9500c64af428482cd187640948058b7d17f60e241748bd4994f002c05e4c89841a0452636cb6915f60eb45ab4c5d85ce2fba5becc3717be2df41d4927317dd11d63cb82a9073a0e7c15b818f0d9211d262dc2cd04b2315600c82b698771e5c1ce839f059a02a415b434386862312604c2cd05692fee1f7927316fa0bac1098bdb943628ac1d58a3e96fb2c849a28c368c3f139430f47dd843e1f725a1c64b24090be601b82f8967f1e5c3744af985d647da096c03d02591efe01b87be95e316d49ae4aeb8d6a4eea574c1ff26fd294626f92ea918b4e9c46247d794a2233a3e3c7d70f8d196e2b4865a89ff16dc27f4ae7806e08ba56ec03b045d2b4e1e9920681b7192406d4ad1879e337a163c2ed058d2b3607192f6959305ec96748c1879e230240fc15f103d216632a8858871f0eac1c74ac383fa4b9a454c1ff25c5087610e88a890a71eec42944598276116255cc60123852ace0ec81e502312abe32e865f20f1294616e8930949f252c16d8930949b013494b4a01a6ea09d41418e92854f024c33e82a693df165c23949b98e7e4c624d3c5cd24892426395833e920f028404e91d8916f182498d84a88eeb1edc34987752645225e0c285a890c301b421145198036057428c44758d1211d242ec6630849215e3d2879d0c0605842b0883180d207d2415c82b09c6138426a8a4e905720ac52a84d7149920ae27284d9195d207e126835290330a043fcc28726ed1fce10680e703e91f463f987f90fae10f43e847f98fe61f1c77684351de51fce3f987f890230a3c04647f38fae1fcc3e847f98f8e3ba23f9c7d7089e45a23e8c7d122f51f5e22187d687ef04841fb47eb8cbe09123ebc4490862463a3e8c44f086e45b23e3c7c71e0a10bc77b47c7888210ac77d479f86260c3c0e3479980a209941308cdc8f27181407581f48df7241c484863e8ddb1d0c6cd469b93de15c450046978d2e125c24091588d2f453424291488cb746ec57891bb0ad632fa30fc6b301b2213c42687e510d6225496181028c371ba414a86bb04b91856360863e87931eec1e445f5842e183a2f6c0ab0b3e11ca2a7c03704ee03e4298c22f0fa201fa291c0a1057113fe0bc81ff034911760fe92e888af1be429143f980c6021a1fbc03b23de08ba1c3c28f01150cde32a85450821017602e84510f250bf68f6858e80bb2b8c19b8e0705fa35c42258e2f00ba18ac31086010c0a0e1c07b810f0d2e3714029803518c2202c3ed84ff0f0611b49d588111c5638446d68483243d0e1e571844b1c5e17fc30284f2866f2b8c17e83371ae10bf657182fc866f017431083370d2e010422291cb1c210cde02e862d0c8e0fe419b803b0f7e1494636852b0fad0cde3018601023e048c29187d685fb362c02e862105160114067405d95d2362c031805d1ae20a2c0f7c0450115017602e87eb03de0c7422e41ef80ba1fac56e87d70c2a1a6c01d827d0c8e08bc40587ed032f048c37d412d8a622b3202ecae91b16018c038861b0a9e1e8c0f981ef0bea1e7c3008605043e0bd42f6869b06a2096c12e825f051635c48ec8647155e38ac1fb812d024200ec1178803101620ac3f687db0cb61f5c379861f05fa0bfc1c383370d2e02543de8457017a02e40bb819701aa01721c3caaf1c560fdc05083868cb731b429289a6870f20ac10f861f05fe19e41c3412d9b160a2c6b8864704be0bd410f854f00a6117434b812d0fae1bcc19680a1155e38ac1fb879903d20e7c11688030c3e19e415c45ed95d2362c2f6865b064e35c232dc7c71b160a3403186030c02191c01d8dc504f208bc401882b0cb61bb437987d70a46004c04547c79b161f1c22e47eb8c0618143fc465b86660d0c6f1812105f9186e3018605199a49b4662461595c6362c14680630a11153e32e865f0a9e1f5c63685411031163e01d81448a9f206427e854f0fe6197432f86150c36196c0f781e9064e0ca418a83230b1e217409c803b0246207c0a287e90fd620ac404822f04fe1e4c5718d8b1bc631742f6481f80760fec3d181f302d21e4c57180471b16381c111828d00c64af43df802b0d2e02848ec454f8cba197c2928c6d0a9e1f5c294881e8a9f149432e865f18da1f5c295852700a6153c8d786968fe7197c32e87f308ba014c34b8049088a225c40f4819888a207a3fccde324da35fa3f9c65d0cbe1a6c0b5879f0e921d142ff8af10c062b9a3ebc6030c0a364c9368e308f27180c3028ceb24da336a34dc6030c0a37e49368d828d2f180c3028c548bdb0a3493345e98c661894355458f8c061814575452f843a0afc454452d81420ada096c5430259141661d8d0e88bb215c28d445988b211740de85ff0c0215242f544ff8f4617fc30286e509e11176029832f19f11166197845900a633e46a98d5b0c0a18049178d49090a1e642ff832b0f12) (ReplayFast.packedGroup 6 0xa14135907096ef29f45c5835b16ed3346668914499eb188c310928119ea04626f5c5d70be9367604f8d9c9bcf028c0644de5808e021a6f1d0431e5e120c8264d4b8082352a6a0c0e907ce18746a040bb81764134821847f20b1377e03782589bb73a141368e929b1301ac6c44d5b8f6a080c6ad4d3b83ca34ec1684dd98b0e4d226c5c6c90f4a1e8c21492330032362a6e8c6d122f937366e88dcc9baf13ac67d4dd18daa1b4c7fb4dcd9fda1b447f54dc9842a13c2154c2a90e3636ba6e2c79d0e9136ce1da83bf077a0dc45ef8c3716422f3c1e581770e9e1ea46d8c72b02aa484a6d7cc351b5b162c54b4da794720bac5b14da5a6a230026d1ca9926aa30c26d0cb5d05d628ca6cec1af0189360e6c182df05d6289a6cdc4eb0c25366654182df14d5365e2c38b629b2b161451c4d9385ca01e45414d8b80da4b5c8fd82d09a83022c3d287a3003248646a08cee9b130d1c12d4d83943a0b945a849a79b061b4c4d34d83a0b61b548284d57896201bc2124d4b813e06bc0664d4187264b5a4d3c6d1209d0aa632b82a9074a35046a583b5077e0ef490683f126fa076c4d38d569aff28441728a82999700446654d7b950616245dd4d49952a161454c49a785360a4c6a48063134e1b4c368904f00c618843ce84f90d92355612e831906a1269e1d28d5514222a1c54d8a59134e2a526aac087008635526abccf7011a35246ab86d11d260a045aa8afb16c628740bb85cd01f21e326abd23716aa2bec5b18a1d134f1d3c4d34d4b9a82195c1548d571a9535de2b98a909ae72a241718a829ae316145f64d658ace306a6b0cd4f17e1357e1718bb49ab74d949cf83e09aaf352414d871b065a19546ab8a990cde416c82086d3209e32fc6acc42d2089355e6aa86d102d63e8a6aac16b1f49354e5f882e306b62efc1238bd09aa30d745424d4f85c62efa6a5c6571a821c6c6998cf11a5e352681686d12055351e69c82e917ca10545f44d399a722d6a6a2c35b06be2d5a6a0c323055134fe2c58bf099f708543118621047233ea69ec02f1d1934ee1c980a925ad34e620a8b5e9a6f347461a4d3594220bac5354d3394d60ba45444d2f86d20dac5ab4d2d978a0ba45a94d2b95120bb45084d27a62e28f2691cd2305c60ba45a84d2396ae0b7c5d94d218cea2d9268ecc2f0b122a5a68dca3305da2f9a3ecc7d91a2707ac08a4cfb823633d607586ca99e32fc41748b6699c72fc466fc2ed14792f6e51e82e5177d28d67c780f91e0d204e40982e505c628b2409cbb305da289a1d0cbe517d62f8c2de845523410aa61548cf107420fac32b881317de40d41ed902a902740d41d083eb20560f6c409872117e5204e81583db07d633d21d0c7970cae40d41d0881317de0fbc93981d9164228d466f93449027195c81a8813146b1c8461b48138f2e1d9c1d68b7d19c62c821d0c3a11026195432b90410e4233ec79648138742195c369904f0caa41043118cd5209612043908c028fbb0bac50d47d98c4618843d28cc5022a1e4c07486ca87430e841be83a104be195c81a86930da6413c3ee828d197e4014822805b0cc228d4796881301ee1f645f148138cc2016c3498d13145a1f6617183ad048a000c3ec8812946b043c6898a2e8fbb195c81a8693052a1e5c5f182e3075a0ea45da8b150fba2f5a1d0c6570d261d9c369904f0f3a340492483ef24e607640ed821301963cb41d08e93197e158428e82eb142228e42b88a34874340d43cb80f9143a2f6c13583a118b6401205fc58b153502ee05d903f090a40ea05dc481092e4122001c0bf000602ea689c2ed17c534265b48cf705d249045f94d078d26340267eccfd145a0ba450e4d058b1228e2680cbe305d22d6267fc58714d533f617582ed16ad33ee24d8c0299f32da43498b5899ef2da41758a3e99eb1a4c5f14cf18552195c82d4cef81d20b42675cc2f152e0dfc663c589186930ee44488950dad0aa61548cc70da20fac5f7865719d6409c677829b0526018c31087970e4230ec61b8b7d04ba0eb41669339164133be32b83eb17de33ac81387970f462d9413693751ff6231461dc6230e422df41808c3a99d71c6c61a8369152d33861708bbc99a344bc2248ed6998f0aa41f5879d0cae40dc81683db0e921d145f847dd859a4ce21facb5716d20ea45aa42a985521f741fa4c099eca12047b04bfb81d2083408d47dd8da2188c5ff82370caa1f743908cc6903b207481d84891e4d207624d84811e511f76817849b09021234792903119aa40ca3e1c4831ed90fd61fa82a888eb028406443f5846e195482190370c4a188c3cb837d06521c9439083151f4a331c812803d0daa41441fa8c3b08ea0e741cf9007052a4134054818f0306061c65f8ce10a4217c48238f2f20aa41647cf805b012a1f721fac121043e00f41fa86231812401c14a8bfb197e4134823805b0f863cbc2418c0317ae0ea45f147c399c2148c048900b0f8620742974c09851a302474a93c52015332e00c8086998b07640f2811497f7188c31084ad171a1b2c86384708553195c5fd86d116ca09b41428bff0c46188466586550552123423d84951ffe3a3481d8cd11e4d0aa632a86230e4233145be8fff20061204154900086870d0c61d4ccb8c4618847fe8e8b257a1b2432a902f0936120479291bf20612fee32b8ccb17f640da671c18319bd)))) (q (q (q (ReplayFast.packedGroup 6 0x217c5f782db177a1b24606826104ea30dc20d83a510a6213c445846101d2189c31087a50f46083406080c3035e07040fa817f17fe37b42e4906e82e70ba45f682e91a461b245f284cf0f6e098413c82750c4e1abc27f8bf302ea073c58940b3855204c413b826104ea1e340d48bef05b62ef412884a10e422fbc59081fd074a1b246068969016208643208c37115e213c42387f717fe175405981a7034a00ec0ea81d302e647f440187bd08321f2a128c7210f1a06a40988bef05b62ef40748251042a0aa4130827501621e943cb87a3186e0e8459081fd075a22bc425884f106a1fdc5ff85d508ba06945ef81d302e20e7c0fa82f5068a0cf45e743a1835204c45f782db177a1b243c680e904a2085415482770452189c31187a50f4603040618bff237e0e842f181b1183207d43568a970ad6308a1d0c2150f2e184408783a116fa060c3cf839e87434dc476e84851dc506a612882a9026209dc130878d05d2348c71281a909421c8458983a51a461b245f282150c422fcc1e28d010d264ab45f5818f1c0a42040878ea0835306a43908d0883531e34154813104f209441748e25042a09dc130827504520e8458982e91a461b245f286230a060eac5ea81a9021e335468086931d423c0c62d845516962faa0d4c62319f606a483f4503a51e043c683937087431eac69186c917ca03a431386230f4a1e8c35780c1018605fc68091bf1a5a1a4c26286d7114a20d40ac8be90d5a07d40d881850741094609882510a0630bc42fc71f0e2630642bd8c348a070ba45f684ff8e3e1c4c5f3857b19e10946154813104c209d43c6825117de30bc61b82db04161eec5de86c9181a106c1d283e1109e222c25084619642118445444a18c42382220dc2db177a1b2460687bb041630dc313841b16420eb42e683e1109e222c304846189862ffa20dc2db177a1b2460680e90f76082c61b87a3041a0304061817f17fe2f3c26185c90c12221c447883510a205644298c2316fa1ab499d425184c209e413a862705d22fb45f9817504a22c4a1a1c85f08c109463578d230d922f9426787b7039f22a444488951c3d06a63cb87a3068505d669186c917ca133c3db80e90d5e1e7410680c1018605fc6808d2d0d26172436b88a5115620d4445886b02b218245f481d10d5a28aa098c7210f1a0aa45b2825126fa04c410a8d230d922d6c07486270c4a188c31087a50f2e1e8c5b4817515f631b40d483c51a0246fc34992ad16c2063c2d685ab03ea04d42eb8b5d23aa05840b18d3304b634b409e8cef1a8a48547e641a996ca140c69186c916b6340434992ad22c62d842eb8b5d0b0234ca0bacb69042a4df469186c901d2189c31087a50f460304061817f1a0234b434981a902ea06bc0fa8ded0d5a34cc6c58d471a8a44d20d4c2151a4603a45ab86270c420f6c1fa933b0d5a10846a3913482eb4df469180e9018603040bf8d2d2246351469941318e42348c3648b5b16c6133c5ab820b0f7224cc05882190c821e5c3578b6902622bec63685cd115238044418885007621943fa822f09fe2ba44018b6103aa05c40b98175116e129c3de8453083616b42d592c716bd04c669186c916b6133c5ab820b01d21ee405886270c4a188c3d287970f46083406080c31a0246fc34985c90c12221443184a108aa2d840c285ad03ea16ac098853d0d5a47520d3c1a7039e06a2281c5d516b109463c6825126f202c457d821307de0e945b286230c421abc9a0837f06e20b541da8b6916ce2d4c3658b550f561cac1e681770e9e140c6cd8b628a0717dc2818ae884a30c8c1284e0981d2083406081af0772381496b42519c122d8c3c68b650e4234245ab87b906ae094457d8c6d03fa0f8442688950e3633c43378e211c4b085425f91e49c432d5c3dc86af1c3f341c36b425196ca3874699417f8f4a1e8c8e2933b03ea4b5c0bf8251005538769088e0d8b022d72704cb651a661c6c3ffc58919e11e36154878d19fa1b2462e8a3b181a1ffc1f5920d07e230bc10784d116420e941da83bf17be30dc6d9d2c511511ffe3c68a3b19fa1b2460680d90bfa31743578e09164207ec3ff4a2b9c1a12a23ffc37f152e30d46d98589249230ba3c6c78d19fa1b2415e8c5d05d628c470487dd0ffe0fac90683f1147207dc26783a5076a0efc5158cf702ee1d3c2e688a92576220c442883b0fea0e4491f8ae88fff0bac51885fd04c21abc3ff4a298b5e17d23ffc37f06e234d46938a290f620f34395858926ca28e441a92490ffe0ed41df8a2b0e9e33da707c3232419382662e8db1877a49ca3c6ccfd0d9231746d883eb241a0fc4107878c9b0702d45ac478d874a33f415e8c5d076a0efc5b287dd143a360c5b18b5519ee173445481770e9e220c3c69245107648fc1c84db19c12383c6d84e1ba55a2d826d8cc5d06fe0dc41da83bf16ca33f436486af0fba28745ad8cf716aa29ac5b38b5303f617f406c87ab079605dc3a78db09c1f38241de8c5c9c1331749248e089c1b104c2b04e0986fe381e5b18a6b0b122d9a702c7970f461e746c482ce9c03173445492290351360e50e84d316b51f763ee8afa99fb360c5b28a3b05ba2ef262eccfd16ca317451d4dfd884a03c41684df99bbe01bc364885c9beb061c8de4df3850609a48024defa3724504368913e9bdb01ac12d4b8b97163b541368e989717) (ReplayFast.packedGroup 6 0x4632049ccfb012605d65dd85871505024e114829504be188c32086c904920b3442e81a7115d016e15480b302ea024c02d82ef0d9228ec5de82e117de08a4310879d05e20a4c1f583f100c6076c6aa42f185c20df45f742ef80b628ec3648bbd05c22fbc54b822905360e0c07dc58b186903e60b18352812713d415480b302ea024c02d8a3b181a133431186210d96097c32080f9197203ec1778ae710062014438880f0f8210643208a3b099a2abc6d6867685df3df421c8f8c81f7188465c86230d960af412f8641059a091c1468bcf05de2b9c4018807100a21c440788290f820a9c20c82f1212203ec84f42ef9efa3e3421786551ee503e615e80b304be0aa4114864105360a5416682ef15ce03e44018ea710e20a9a177c37d09fd024e02d8a3b181a133427a809281f70d7432e8676812718848d48a35197210e48c8405b882e097c311864105de332c07d86d100b600dc5738803101621c440791cd0fb6024c27a84a30d9212b41d782b7214a0a9c15f907b051a02e690684fa81271b443698ccb0c46106436482b7214e024c15382e5057e02e483f849b00c637948bd44198c4618843658cb9057a463c15390a7059a1e7c83f405b8da21b4c665825f0452188c3208f8d00b6128c36484ad056e3e1c79c8099083219ec62d8f77100612049f1405b997e3dfc12f86230c8218843d287a30d9613e415e9249241a085c1468f331a76016c3309219048a021c407802d241103ee20b82ef1996097c31186410a9e3e5c01b822f1006202c438880f239a1f6c07d91a9197e117425186c9095a0adc8d188432156011c10e8087057e018c8414843812a462461d84831add117665f919704be188c31086cb09f20af4906828d0f3e420a07dc45d01f6135c364921f056e42aa3e5c37d2419153e1778417045210642a784fb0f1b383c924454f888a1e3220cc047010e018c1be829285df105c1ec825f0452188c320862105360a541bb838308321b4c3688b5f1006201c43891cd10521f2c17786cb04ba2f6c2518057075e221c3688641095a162c2a78f0085df0af416682ef054e03e475447cb9cda31b4364885e883308a420b829b0706106436a845d1e1a3e5c36480f9108510661148295082e0a6c1c186210832355c3e58f0d116f10ec8cb47cb882e08a414d8383116e19bc5ed4419946a46a43378a3c882f1064368862112d2204c3648cb908ba1f2c15e825f0c8224cc6758ae71006203c27a907f082e463a675c6d110261b2422e8c6c92671b4440986c908ba0af412f82cd126531b627a8f8c98b708bc573803f1eed106632a841896fb006c04344198c4225a440986c91972117427a8b7c882f106420b8244987742ac84e842f21452df63c691a9085e46425afc22f15ce00c47364a2b85da28ba4b4c8130d92117415e825f0452190414a82cd116e1b44499c4f51f1a429c573923d054d22de3648229052a092442e84f5115f3c1c8d4843d23211f2e5f282ed146105d63e58174914b36541728d7a910f0a6c782838310bf364c421cbdb0fa3162c50847cb9b62032a3c6d17d0daa4622250cf01043a21c46f041a78da23c148538031045e200c438821d237e46620bac175034e2fbc51d82e1177a1b246068a3b01b21334357820700e202c407e87df10ca12a420a8c2308262a5c27a84a0834f05d405982a90452204c0d3878c8f7b471c07e479f8cc2210a3c6c041010e092414941a78702069a0bac17517de28ec1708bbd14761b2405884f509fd140e43584a889ff1b246068bef152e133406c82070d5e01e407e87df10ca12a42098415184612863ce85870ac230bc230c1db23c905d640986c909ea02cc0ba82a888bb13942658a3082eb08a40ba41a799c6162c695417590261b2414a824910ba19543e840b385521e340598175034d09461bf937c82eb0944130827904261f6467a86230c4205d416a86cb257a12b422e8bfe82eb0944130827904261f6467a862105be05d436484ad176a4af422ed0831e66122483d41758c4618840ba433da3463e5c241918884a3084c67a87d90c46190431082510d9613ac6cb8a6a84a3084c1f7937d07b203dc15e8d4105de00b44138805045d069e059878d0552069c5f78b6505b609d45de86c901d230341a28251185e085408c833d152d106e0fe83ad115d0cf665f8bff0f3a080c2c085750c1e306461185af0bc6175c2f0855b164230a461b84fd02f211541d688af067a164a0d3c1a705d20aa4130878d016634cc69186c901d20d145f28d010c461e5c3d1841b023232fc27885810aea183c5f38be90bae17844dc846d17d62fcc46284550d2641f220dc2150743161c5f64345822a372408b41a7834e34cc697871b19e1069e3c68cff16c608546998d011a461b245ad84c516ae1ee43578203068a38740d383e1109a160444a860f16ba1b5c2f09352868b19bc67887191c190cf643b884884a3161c54b41cf826a14820d4cd2316c9069e3908c6c82ff05fc77e842d1de905fe223843b22dd04c6851843d215502ce3c686230c4202cc0988d9b02eb0b54365413181661e349be813119d505ce6638a96826302cc3c6934102620b7c05982a904f21e34357937905aa2c345e08bbb176a1eac349932309b630ea059c2a9026209d43c68229016605cc10a9375021e47920b9c0b3055204c43c68173185e)) (q (ReplayFast.packedGroup 6 0x354e1238d529aab091c1bd80f89aa70c141a74d359a6a0bb44a5894d0c7d14362868d498abe156c0b084249a8f10041fe855a9a8b4f449e34d418aea308244fc377261e091c44f4d3f86fa34ee1df83ea9a672d6c0598a8e9a5f23ac477863e9a4f25b44b7863e9a47258c4b2863e9a43255c4ac863e910f0c141a847dd8d7e016c3ee8c5d1852221c4b5925d0e161afc6d74c1f8082022a443c6bf00b61f7462e8c29183e0ba44a6888724b9307e02d8d33110f1c2c3ee8886980f301c5fc8b1b184e4ab460f4d1d9b4616142b98c20984b30942b98d64984b304c2bf8c249a0f161c60b4cf78cde34823eec2d50fb930a6112822319dd2d6e2c1857b15291f7635f86c91a46347410b9249074a341c45f92110bea184c2d785d7097e2d6c3ee8a3b181a2ffc61b8b211852080403b80d90e9a02d422a88a7250e03f23eec2eb19ee1f745188a2f255a28da5adcb6516b62d645b48e1b15f5341e68e920d06fe1afc6848d070b06348a68ecd3b1a4e1c2435f8d2f1a3934ee35f86c30d8e016c6998d3505d6259c4b5925c9a6b2344467863e9a6724c449a925c9a5f1afc696cd230b123422693c6bf1a3a341c35f857d1a4734d454b4d1d9b4e30ba684cd2718692806500828126e9341e6d08c189a0b0b6c5dc4d01a72612845b14c6398c62d8a67fc2dd145d33ee2bc8a9490871584421855a99eb162c6584c519592219e4338acc83ef161c2c58c5080b700b40fb939300b512865dd82db17d9016e02d84a115322a5438c8579151d128602d871b0941302e13c82611d3d016e0fb802d2726016a3a1c743181613045fe474389aa1d0a675d13f226210bc8944ce1875a2c7a61dcc3b19c12fd653582db15051d0e2648bf480b7016c3a1858926c53386827826120fd30ee13c826d20052f762c48a8a96230a141358277200907de0fb8a110e36162c51e41f783ee00b435f87a90b1600b435f8b1105c21c6c5f84b118e362efa41ec5df25651f8e5f182e117691ea654182e1151107de61d8ceb03ee284451e837d241a34121c7c357053507de0168c3b0d7a1afc310879d19c208dc6d8871b06fa0fac90683f105360a4c1d283b5077e07dc0ed806304ba0d4417a838f19ea302c2638bfc871f01c406b838f0f5220f454d88a914b11ea603880d70d7a221444488930fc603f427986eb0d222f7405a8b25162217243b987a916452f7658a8bd7258a300a41ec589187222a4591438f963e2ff46198bdd016a0e3c07e87e5107933d626884dd17e933c693480fc99d71e741c1874899c330ec01686bd0d7e2edc5da84c71b620df458683eb241a0e941da83bf17762ec46d98bc09987330c6708a2d05b6289a670ca1d198738d417382dd176532fe18091f898db058c1aa4c3b805a1afc38d8c3b18da162c62d4c6d8b1629aa631ca3905ba2eea62dca1105ba2a0a61dcb67147a0b745df4bbd86fa36625afcc3106c62f32557d3410d5128d651c82e5177525a60ec85a892670da41ad8c62921308343c948b78b122d8a443ccf10b1634ca42fd2a30d51214e26584d717e9210e0ae85209053162c5444805848e0dcc149479f8b0a4d8a377d04104ee3bca33ec1e306a919860aa89088cbb1eec90d88528c8317642d5454f902628ec6708bee835306a46918bef05b62ef227fca8915060b8c54b402d8c9e00b227cca970b0e30ba22fc5870b16330a1d0c4eb251d02ce2be8589183500b638d802d186a36b4016c629016600b41c083a1153215fc3928a8e8743162c2c0872518350b362ba8c2485530e04098c1311a91016e2c28a94805b1c6c31480b3055208a4149805b26fa00b407b825f0c4618841d08def021e32fc22f84eb0d960af416686d1087244d222fc2290526097c22f82e3059a19bc54c84a18b0e30c2166c6230c8245147ae8ae7006e200c40588710fb60a9c377909322720b3498443a18c5202cc15482290526016c9be845f074235cc54c82471aa1117e69f8a8888331a74178d13b1ebe3d4c2408f56805b18a40598419070200b461a8d1d005a18a402d80f70166097c15486230c8218846eb86cb057a0bcc413880504590bbe7868f01091239b2016c2f1097e18a402d802d0d9203a41778344805b18a4059841907020bc4314805b055202cc25f802d0fb2084c6b0862900b6084c31186210d96375c6b882e308bb162c54144198c520aa4114829b0165105e1718bba85e318a402d80b30552045c67d82f100590ebe5d9836915050e861b48d5285e3132c2708c0b0d9203ac5dd811b05c6084c5f642ef855202cc016805a834f063c0c385208263161c9b1402d84be08a431186410c420a5401682bd05c61b2c29684a31bae04c46ab8cd5034e1b441778ea91e0219f404c82f10caa3bca178c03f09024fa411742ef85e20ebc3208031045e200c8e6867d0132117c2408655043b10ec8b641a7834e114445b413181d6046c109809387422a22016c229052a097c31186410c42024c0888d5719aa00b429681310da208742508ea8843b190410e402d8c4633543108d570c821b2416682ef0da200b410ec031045e200c438821d075f10ec850421d843a0bc621d918a805b3aa4780821d10e2200c117802d007e00ec7798e81081613c42a3860e85df188c66a81318c8204c40d3cefd08723c32098c031045e200c43881a7043a04c20d3d1a3087a) (ReplayFast.packedGroup 6 0x37b442188c9069e059230dc20d0dc21af435d87a50f461e746bf8c2b022e046c3f98dad018601a430d82211c1d2b7e62587170dc21af435d8adf197231d46408bbd114532066258adf01063202645d0e321a243ac23f8dd919e932066cd86a1019a008c6824c75a726312a627c4350882433256fcc4b0e2e1b8435e8adf1856045c11a80cd003236b442e821511471b7c68e486390c6228a625c6810e421a9a576c9af0b1223ea56fc2950536045c1b9933f1b2d2b6e0b48fbe954f32ec2b88ae0912322b4955456995da15a456d8ade910f0dcc448816301f2221c5534c41832207d25a7ce31040607f45314b2f8b02279a41fc8a9107e0e42550d32f0bdd26c64d88916953f2a7c1d483ad165d2a7e5a783a718e9294e8f2860f0bb21a24256846c91733dd48ba88b9093a12648bc471f8bb64a320a7c14f03951c3638f870d14dd291e9dc8c8105c2312a521ca4714a60b8c5214a558f4a1e8c719927704b91ef63de8608826f04dc2904a498082021a50cc1d90c21285650c8a1505da2a8250cca4914a9285664582e1189d284e50c8a9f142a0b8c5094aa185ca310250ccabd14320b845504a49948a0b8c5244ded9bda132426a89b69c9722941ae88f4936326c41ad898e9c9311fc24c8f869c871e049484e3f8c9e1a8a6fac18b1be938f610a80eb09d6046271cc351051a0d52503c227026646f24beca07135e0b8c4be4e3789063f9a578c69315e138d671a86d50da23c1a71acf050da63c3262cc0eb096d2aae555835d157924ce4998c589c6701ac6cb4e31841607fc1028a5c903f207c9b94e2f8ac23472712ce25088a114476c4e25a29e111c7724e219372347270fd29109e1387633184209a27076c68946cb8c421b2a70dc06f10b933d667a8aca9c1f3474704cd4726dd30ae0ed8c2a966b2aec0fc8b349c0b38147048a029c0b16147024e098ada27c2702c57313d9380633282948d97188c3654ded938213044e94de18baa17046544d978f4a1e5c3d18d969baf1a242384dc9a32610c48c24db381d613c26d6c7a50f46369e04f809d03e901a603484249b4b045407481a89b2f414c12e4d8b8356033256dc56f15b5186e14d83730c3535fe0ec93069a8707941d14d01876a4922631c5e5272d2fd62f09396977b076c5de498582a60d5247ec37d07d5235e35f8a348347172c0d148a591fa0d8c4c247dd91ae0d8c4664511844a088c11393288a1b1434288879d1a8514465fa88a50fba1444631937d1a01318e5fa88a50fba14446318d0097eb229428685110b0e2fd41288a8898c70dfc28648a58a1a14444528c63198635ce1bf920c914b14442c388a48fbb143438e87dc8e131c2431f47dd8fba2a5c3ee8d658b0230626abc6631aad25be00e84248fc71f8c51749658f021aaa148c22304420a42286c50d0fba2a5c4b2851112de4e4c3d4496f92ca14344b787dd27262a5a4b7c50d12ca4834288837d114914362c58d6f0fba30d435e805b12de25b453786bb0f3a14341664cff99fe2ed23c4c5e507861e2243bc62d0c661b2a3a8c5fd15921d4443b4beb97ca2f8c22a8bea9a6730145fb8455182934865f38bb905c228ca68dc1db0abd34163878a6e98b734145f3496592ca016c47787dd152e23ac62d496592ca30c402d896f0fba30d44b68a6f0afa1c4460d49658fba016c2c48c2f12ca258c62dca6f0e2202ca615c1eb02352ef60f581188f531ea45084b5b83b20fba059cb5b153202cc6184b5b96b634cc60b48a598b629aa3eec511114a35cc28887dd114a2ef49be48a5914a1c742888c2b0b022f6a611cc2317c930ae45282510fb9229628888a50b163582452c7dd0a224df42c5837d1149309e34086a498470b8c5db48918446089c1a7487790ee2242603c2e316192f6e5dc82e317cd28d634086a6914b2efc16f8b668fbb229438e87dc914b229428886cd10261f2c67e48a58a2222945ed46158d8a18523eec5110d9a33f44098d7f0fba301c671857d1469301e28887dd1afe160c5ed47dd97720b9451945118d7e144402d87dd152e1afc4b3896b24ba1b243638c070aea308a603c79d0a191f7635f85111832144435f87dd00b6259c4b58d8a8a07140c42747dd8d7e144454b86bf0a22160c61a45118fba1b2402d8d650a22338c69092111a36085430785e10bae30ac3648ce32422085430785e10bae1e7436386c31852365c2ba8b1b17d2309c1d68c069b2f14346a3863e9a43144402d8d211b2d368e54785671521348636186c70b021c2c69047c3a2ba1f0c8a84da19fe214a47f34d9b802e00940664d978d861b1c3858d2e9b171c2c92e4d3586b62f4a68dc7dd1aca144467186c30d8e016c3858d3499c7085c9b645119aca1b2402d8ce31852085468d860f1ade48442f085d70a22162c615ca8914b22a6c1d68d8a8a231afc36186a70d8e1b24607896f1a4e30049ca8da5242230e45f88b23075a4ab42ea8c2b0bae14448b1818f0789364e1dc839e9b172a345458d7114b135be6b78a990b02306a6b7c58b1b15346e16a8ce39ade34ac6b78ce300b61b1c3618d350b061c4468d4d8b8afe2a3a6b8cd71153535ee0c18a9c9ae34ab45494d5386e6354a6b7cd650f961f726b2c6c30d8e1b2402d879d1aca348c54a85750b0230842868c169acb1b0c36386c900b61e742c385790ada2a44697850d151d))) (q (q (ReplayFast.packedGroup 6 0xe34c92ff00053fc601184729fdb13b48d64feb87aa0e1445992031acd3f9e39985609cab1ad406b8e54948f18ac3198a469d0b18843128d491086291e290801b0849290e5238a429bf33a146fc827d04e23fe270ec4211c3a3e9633387a69f472c9c16b86c91c393e7e381802b249a018c16b4f8984c209d48384f8184460b62044c015003a022222bc4570a993dd610383e29043081c3dc861f07c50b2635a82c9104227063d889c09ecb00ec11791ed027d3d865198be705da30624b7c63112dd3d76316806881bf188406f4f598112017c03284ba9d0b42fc742900e9e731a2c236414985d21acc26586dc82871e5c3724005829200140a147c98f9208aa797c1dd011d3c9e22a86b30f561a4c2de874d0dae22ac422886b0b2a3c960ea84a69e0f048c090910295fb0ea457e4b8f833a06847d54b7b95fe2e3c1d58b7a991f1edc3d68c8e9def43c486e842f21a533ae33986d898eb44a4222913e885733ac63a912d085644ca528c2e514a1191632686448c831d5c3204d538e72354a6aac7351aa919861b186609d531adc96645198e6e1462753c64b15cd20f63ab883c81f31cfc07c4ddf8cd6377a66ac68919a921562fe88549cab1394928402d805a3954391929c9cab143401689b107423952719c041021e38ca6fcd06904c6406a332c6651bf13a86258885c9d331e0c1984e8584ce418a719d2b70199325e17482e316dd2b3e7c08c97091a125423d8f70956f38cc55b8acf18f92ade1b3836b156d184610a8610997b12642458f58959f0d945674aa78a1a29524f5c0130036022a48acaa719791a6e4f5869b122927ae742890d0aee27aa742c5890ade1bea72cca8b0b0e2ff2683cd07151d39566ed8a5498272a3c60b8571182532de2b2857d152132be31f8d2f1a4615c44ad48178512205c4254c4b97c6312c58a4c97992e11f42479178992f3de423b8f88987730ec8b4843922f530ee222842d231d09ce61d8272992b32bc64a8cb70992325a700c015003a022a6edc06510b937662168445087e463a488c57d122132be64a8cb7195d36b626b8baa988f0b6c6234cb7992a13542608cb69b4719449d54aa98ca6033a30dc49309324342139d01721da099c833402d8c361e746ec802d0e2e4e4c9a08d131552368c1a988b30a1a42fc756906304e6381a6d1c7170d7e1aec6fc8e2116212aa69a08dd9005a368c38b83270a1a2aa42d7835727261aec30d83851b5a37e47104dad822e1fcc25f8e589b471b8408b4c0b81d20452588c66504ad1fe63db92890db51fce5888e008fb31fcc45244ad9d5a42fc1399062805b00b4193861b0e2e1434605831b16f237643ce8d1306a222cc728402d895a1c8c10a802d1816376430d87d9022a102407481a90e1d12b6256802d0a1a1fe2256c7170c36381a120cda30aea1604609402da68239546ed850d0c363a140168aa906ae37643b387970f461e746628d131c02090410a8115059e039c7174241897e16bc6d6867320363d1c278864b094612b412090e69cab14346ec8e55042a1c8c3ec84090e1d39566ed84bf0a1a186c0168aa90b5e0d5c72a4e8f8aea304a742cddb005a37642868ebd21ea10f48708663096201a41a24e5d96ae29ac1b48b669cb34d0472a4e579d7a09fc80e4e5596ae0f245b14e538fe64aaa728d0bf217211247564e4f8cea19cc57a47f3915a1fca725cbe716320e9c5ec4ddb9bb2045a605c213077e0fa2588cb111816376a719ca73172e0da45c046458c92191482d4e318c8e192c32691889c5f199412c4e019c363aec7008e869c37386c9108ff89c3709fc13290688ff34dd43fc8e0f9d7609f474341478026051a700c27f04ce3a5a6ecc50d1bb137b64dc8c249bb34e643874d05a1ea114475e402d946a00b4328870e8887110c75b90ed08924342221c4430882113c75844439d76110c86a47218e4234126d6cbef079230ba187c385061e31b26a8cdad1d1d215e210885d133635442cd88569b5b36b4139827f200536b6827826520fd354642e899b0036148209bc705026d313e01d8e78969f192c117461b8c364e4c4d8c7171315186e39189b10106102c286861b0d921b1c65c8a5594aa437c21690d494ab10e422290cc9363186c39180e90d920d1496c850d0e1f1c3c75d844721a91c3e22884451d61186e38b898b0c3602043ce87230e1e4a4494785d909d621744d847898f12313c86a842b21bd1e2686890db085e43b230dc7170c36295439187890165295652a898a966b2d3c59a4a559aa21c8c27592910bb221dc10a879d14aa0a6470d89b094ab0dcc1938e01052a365c52a933f19893546947898a99eb0da45654cbb9a8a2a22554c7971551322e1108235005532066a28d51153131d66758441086a44925eecbdd18012cd67188b3498970e9c5eb47d5912a1f5256fc015004603324e0c66f0db91e263cb87889363210c612499b8f3a198c6a48e1c93171c8c059492b8416080c48648a3914626c2464c98b13a624ac4e0899b13ea1cac2df8750914b1ee41f248a39c960da4452461b8c361afc62547f38f721b6a30dcadf0e46312c37092b70e2e1af435d879d0c3632e43f98bbd1c5d1fce3cb8adf0d02312c35e91bf107a1a8438b86e1256e186c35d8cb9275602041e1820d0a1a1e943d1879d1146078c3c081c719161c3c18e814b0652) (ReplayFast.packedGroup 6 0x41da800d00104f2098483d5001a09609b480050ff84da3cb2856c0eb01ca11c2847d13f08ee44e27fdcf891ff609b481550858a1a1ba2836cb5917c60b9c5174f8984f23e22831c9070199408e3ce86e89f6f0afc1c48bb09e732cec15a80a505ad3c9e8bd87452251385e399874898db03a416b4827810e0114149481b8e66157a3f5c1ff0b6e18223e0c4c51e4d19de34385228cbf137c98f42f98a1a1b92179c2f3143a01f450842f380f601e453542438e7e31b202cc327063647e202bc2f90936122487f8057015a423c79c82f31d7e4214836805904850bce17c849b091243fc02b80ad211e3ce424a9101268e332c12f80f721621b44831906d054e0afc40d882705e5090e3f590b080af0be424d908520da3ce424a9101091243fc85880571d7e016421e87eb21fa35f4847405785f2126c858908520da122487f8f39092a44048118c61203e015c14790f90486423c347869d095e3eda121c26d0da2197c32182a7057e206c8e787c1104e090c33b835d1c2d408e79c849b092a0be4880848921fe200c43882a7211e35f481140579e724214022808b05f2126c858906d091243fc02b805f0fd6423c3478fb70d391fae13682a7057e206c8e787eaa10b3ce4244849b05f243fc24a910120c73ef4811c43921f91676345859d08e53ef625583be9f731da492f846e9f6f477415b4f3989360be488240a7814e12bc23745478b3a3ce217cc49d05f23edc66c8fbd0a8e445a7dbc43905f21254244849d1f6e408c7c291131af23ee2811cfb51af244327dbd10f1af23eda7c2c2a30956472c00780111a22109217cc2f9002219548e542f999b21254244849d20c618ac84282f90a76443c88990231f090be685682f8a047408c8ed50ada10a418c311862b19b2122424e91cb001e10ec85684250956151488750ad8a8a4432811c00f0956109217cd08519b2149424a9111024605a417c8a612045421666c849d20c6188c2a293ab1d85418e32a84950912127486d910f222611c49d584ab1d863e1621d910c9f03165c2904f3b848e0b5a788d2a901fd2be62728af8854f0afc1534e27838e46bc0e14b47857e2d1a417cf8510e220ba709c60325f123f61da88fc99cb1bfc1864cd78f563392351c6250d4532ee32786a695eb42148568389216d0f0e1e181d1841a071a082c93315e903fe07f81d10209325e1e681550f9d2bc626d8af084d7014466b826b1ac50a7e3d781790b820a7a0e7c0f5206e073a480c7350e9123fe48088ff005531ee323822c988f1a142394c3d85b63c425c0cc47170230f416f8c7a988f325c6238b949903320465d40b7806e47f49db80b69c074d4461a4df78c6e18a43514ddd8c6a189c3514dbf97c630041b48a8a9b5308947c04d6b9372377c07c4d0d87ae1afc3d34baf86f61d22181c30306992d0e98081c2876729bc372431789d24c2a122c3b3048902f601a819b0179000e18b87a500061b9468640039b7e000c6fb8b4307aa0f5c5d7835b150534366df80031bee2d0c1ea82e317df2f3c1ad8a96968701441e983d507ae0f445d98bc51e760cd415a82b31bba18cc9f64199978e2f8c1ae8c0080070f4c6df83171c4e36a45c693cd1a1a384c24490630332000c70182db05c60f5c15a8679063e2d0c6b541999b7e0c5c713819907a20c5c3d286e517dd000e17182e117ae0e9c1d48002a0c70c5c7138da9279a34341e98b8d1c261224711c3d7176936a618b8dbf1b523cec7118e030642388c7018e27063e35ac91f80969c470f5c1e98bb107120c546ee43179b7e0f4c0ef81e707ae0f4418b83a5278636a479d8d4d17662ec46fb8389074e3774586869986261a641b043179b7e380c9e18f3b00a20f541eb8baf1c460c7c6fb831720c5388e7018e2300a208ec8a6c3230525388e6df80511c4609b49e18f3b07ae2d42831c3351bb93cee02882bf1b5132061ec8c809b43368429b852b23053c461ac823d20c52e3e5c78f11033e3cea83cc4db20f13e6601f803d1f31452627980ed09e945060c282110bb6071a384c7190e1144ee53786e8a2470df41f650e5863247e286dc54519b106362ec860c831306340c4509180824242863d1f9026e47c284fc21307d11cde1ff864f213d06260c4802a8a2b145439b8d489a3747943998d1a9fe33fc431f50aba756045a852c1e50b5928660c792ca8c83176450c86408eb71d6c3af863ea1471af48eb44bb81d612ea850c015004e054284fc6850c7d0e1e0228386a1270194045453f8a7e49aa848c0a30055027604e80a323ad2b7613e8adca0fb076c2ae50798f6e182232ec20b0cb941c638387130c2941be1ea87350f4d4166394879d068208ec16b4e5585ce1ee472a4769815a1da282ac4ed01d2023c1dfc06f077d413602d86e8a08b46c412e43bf8cd61092076c6bf24ea4924906837106fa0efc1da8ad701da2cec82250498e7615821cac39526491bde35f808f0dee0b4a823c42d1d65411616991d901e2096a076c01901da096c047502d8d3a40b4238503fa1e643942448f44a06f1c0437e87a6a0671cdc3d387010ac540c63b5869d205b03b48ec50258a764ae237bc0ed05711bd637b86f50f4d40760a5814d2499405e07192548e5f1cc4397863ea0170dfc90e5003840e400a802c5e10c19400e9c381029ffb0bb44524ff789d246b234cc0b10385)) (q (ReplayFast.packedGroup 6 0x18662bf89168a0f32fc13ac9e70b162412130c26504c23aaa0cbc8bd10a2106a096c945065a0c8c18c83fb0802252409685510c9a407c7a68fb321f200dc783819702d61fa443785070c324ecc13a90b08c9b2524216812d87f60ff41ff910921fa40847da8f4f21f63e64326812d0fde065a4a4c3fb07fa1004881842d2215251620089450a5214dc19683191f7525161fd8401065a0c647d9852b220506560f487a6813700fc326847f0136065249ac735069d0bfe093838905fe4724929491f87d2228a17dc64d05f523be01692a491a31cd45d7489f86560cbc0e5478b9be637e237bc5b318a11b9e453878b0fd518f61fe83ff0d7a13a425a41f383e60b544a641f3929a07cc6d8891e876f0d2412d42cf841e4db20f9c94d059e07cc1db45098bfa240a1dbc8d103f6378c31c86270c6a18bc4aa89730bfa03641db889f128a1f2c69184d11152223c2848c9711dd14261ff840102f205dc4b08a1912910ede46885af076e02d44a843b7926a378c4aa80d912e607ec31c86270c6a18bc1db82eb12d603b469184d10f5a1ef403b88ee876f378c4aa80d912e607ec31c86270c6a18bc9998d2301da25ac26986b319ae25420f9c94d059e234437b819303e6378c69f862f0c6a189c31c8d2312d607ec2d7893505d61b9c31c86270c6a18bc4aa896b1a5e24d406c9227248507ce012863503e60fc41f581dd076e0ae493241f39a7e009431a83ff080214241f783b70efe0ae40f990a524c9142635f83d703ba0784284808f0f4e0d2431e46f7832623446f18025002e031c2f085d907f60ffc200895512c225647b88950859f253437b82ce938b271450187b7141127163d887b313fd1bde1e08627004a18d41fd801707fe03243558ffa859f25340128017018e0b3a373c4d109ce275a2d2c7e50205142601286350f2e1d6415c91d8859f272c37386270c6a3e842d286a7003e18bc4e281f3076e2d6c1f583ef0a123cba0f9c029003e009431a862f0dee0ae40c8825b24ca07740f981eb07e20d2416749c5804a18d43ac877d057227141f745a587fe10042d24fa18c4e18d435549cb87f60ffc7fd46e79bc60fec1ff89cb0dce189c31a8d3f0d5527160ee92648dcf22e44e286bf22921b9a4e5d0010d9a189c31a86a713952d6e1db8b5b1f41272e1fd83ff117234fc4e550018d9a189c31a83fb07fe1d9c3528ffb917225427c1c29d107d169e2ed85a69ee3115405a8f830a523dc26f1c6c907fa0ffc07a84bc838f078c0ed81c6997f1ccc6a34c418af2160448745a7830a169a571c43d22d520b62c48571105a279c39989de905b15c46a389de903b03d441646658c4218b41d944f989b61a4c3fc4173903a378a049c4f902e649d404944f982e6024c8808ae309f218ac333866b0dee2b4c56b44f982e632e49899171200213e407a809322021c0c0b183fd1882157a27ccb2726262f220f7c58714ad024e0328173011a03a4250917109f20dd460f83bf03de024c888808c89f305cc04680e91f460194250917120020efc92f8665268e0f5c5718cbf05721a343d341ef80ca07ba250d31310ba0b5a049c4a101260efc0468065183e38f427c409382e60efc0468065183e38f417482d501253fae3d385a1061d316e3bd87a695432a842f94c418df21e7e327905a894305cc1eb8ae300ca4c4c42e82d703ca0774074928b008e3ffc27a84a089db12ac3b544a1887e09ca0b9c17301190c3e81b852082e712843038ffb1c0e3fec28684a1061e1b940b982df22190c3e7fd84a126b613b47fd8ddf00ca022c0228df30942181c2869347183e36bc1c290011fd641ec02389eb15c6058c121830f06022b5c3d386e90ef61d5c089810b18b6053c62044ed9ff6377c032808b008a37cc25086071b5e41ec65c84ed04e613543cf8be2a003199c39f8d5c9b5f084c19183ee894301940458045008e380460f8ffb1bbe0ff488b8fff09421094310862d26c6444c6d7845d88ba2efa6d7c2df1b5d12866ef8f2101d638f4800811904261282800c4ab2002120c5fe511780ca307c88b8e3d16c5445e5b18065084a18ac333862d0c423fec2868e011bbe2b8c1fe911320f60f443d3924926820ed43b28deb1add444e277913aa22338f47034e5b9c7a347268fce5b0936347a886c585177d1dce1d487728f3f0b6c3cf8bbea0772ed45ac82df17fd391624d84831c893ca68868f29007240ea886c037007e3dc287fc6670e6635727fdd0ff221a044c9bd81a89f1311140014df39f1237cc7fd50ffa21a044c9bd91109e673ffc80084831e433c8413090fe9e433ccc13c8f20a2234434276927d275613bc38e8065011601146ef8c5aa21f17242e18ba498b7443c7ff8c5b080a2f8c16d8bb4a21f2d8c535857d16b9443688682510351443637491018d7a376a841c6810d061e9a83dc1a918ba41de2868c6ca0b7497431f868723b1412e980820d03ea046406091c4a0871a0434392a497bb2f745fe4e31872a1e9a6e8c50f02ba206a6c8c6f90a411b566c880a9055e1b540fa46459c621914821864320811c1e38387130c7d1b560b18d8e8da71b4c36a8dd08da745ec369918899bf2fc466f8c34a00f4c4c34e44298cce1ccc214448d891a412a136d05b04da09e4803505ba0b60984841504b88f645da79cc6871e713ffe8258fff04da4102825c27904c2) (ReplayFast.packedGroup 6 0x228c3ca81e3073e03741788691098e065c41645078c72189c31a862f0df6249c28389f08a130cac00642758a12007c31c86270c6a18bc13a8cbf0ade277a13ac2750afe15c44f845099882278a10fc7af20050036284800d043e2582284c56d0019131e3b7874f0e9a265a1f9c44b22d90d7620a8ea885eb1ee417186dc843f007c00641f38ace26ea0bcc3fb07fa0ffc2008972825b27342f18922824f24a42f1891e803f0ff41ff80e10c7a4e4c37385e30bae007c2ba88e91216240c466841508aa02d47bd40e18dce178c2f085d71bba007c2ba891311d2246448586930aa211544818de3074223c452888cc803f00a400f8025002e15d447f400d8aca003406ec029003e009400b88ff197e162c4e3400d87fa15946a3879d07fe10042ae81eb097a078c3ca85ad117a0f340a98cbf054a04b42d783f307f6037407089c5024e0d74284819303f217bc0bc8a0313ee276450484db0fd611544418f2910ea00320bcc19307fe10042d682f50b12274c4ff86b3153a2322093ccbf0af503862b28cbf0c72189c070812702f223a42f1872682f332fc0bc858b0c3105e631c86270a4a1c9a093d2a30bc223a42c0892481c3159406e8cbf025a0bd40708581043e159409682f501ba03842c083fd080215740ed91e502a622f465f85af024e05e40fc84bf079a0fcc1fd83ff08aa3ca4006887b10d24bd42c58a0d12fe282495683ad03e503861fe8d470f3a0ffc200855d03d612f40f187950b5a22f41e68729197e16bc48b890b1206244c3d886b30ea223e41cf83a5255a1e1448c40dd87fa15946a3879d07fe10042ae81eb097a078c3ca85ad117a0f340ed8153197e0a9409685af0afa03748f29393097e15c426389051216240c46685e103f60382263c56507fa10042ae81db01ba15c48f284bf272604b42be88bd079a054c65f82a50b5e07e4093817901c2087e2f0858b13cd05e61fe84010aba078c1ff8d470f2a16b465f858b13ed03861fd83ff08aa3ca4070412787fa351c3ce83ff080215740f584bd197e162c4ec40e182f217e41f9800d10f621fc43488510f9e4bd406c88d311ce1f744a240dd825a15942be819307fa351c3ce83ff080215740f584bd03c61e542d688bd079a054c65f85af07e60fec2f585250a1207e406e8a0313ee276426184551e52003443d887510d2220c97a860912fe1eec0f940dd82a60fec1ff858913ea274c22a8f2901ba12fc2638bbd11c103760bc85f903f20f341f9800d10f221ec43f883510d21f3c9b292f501b208ec4bd8ae511c100360bc821f114e164c3c78127275e215443980dd01c20032284c21f07e60fec1ff890f122e242c48185090f6607fc0bc84c308aa1fac794888310ea1f342c980dd01c2049c3e293ae8afb32fc416835d0af71604487857b122d0d761fe8d470f3a0ffc200855d03d612f40f187950b5a22f41e681530e5232fc2d7857d121e23a448289171216240c28487b30bce130c22a89190e9a4e3441b88010d6e23c40f9835d20b115f617a87e90af9212631c86270c6a18bc691457d87fa351c3ce83ff080215740f584bd03c61e542d68cbf0b5e280c49689f713b215f444188751592364c4cf464d997e19342c3858b140520b665f85710c32162c47485e3120918664f385e3125915c62c08cbf0c3115962b8871d13e218e431386350c5e162c37d4507875a07f43da85af0b120da44f6841b0bae213c42489bd13d21fdc422889302f206948f48489264104b6283812d0aca249c2bbc5710bc6381438e857193be18e431386350c5e15be2c086fa8acb04b44168565025a20b42b785770ae22414096882d0ade15dc2b8871d122d15de501871d13c515be2bb856f121d20b641686e6923f159c4f0455187fa0ffc2008550905b178c2ba88e88aa346742a8918c825b141c4ae812d0dcf159c4ac412d8dce252409685e112aa15d441646e7825a1b9c48f896b090625422b2c5650ad6243a4bac52b0a6e452a4b9d1730aa2459a4b5c3fb07fa10048a58551228d2526283894913da25862ba890e9293141c437491f87fa10047b185511ed121be2b688338c72189c31a862f0b0e1bea416c3ad12311b9e1fe83ff0802454c2a891568a0f04b42d783fd07fe10041528d470aba32fc39487950f3a054c0f181db03d616b425e886f117a0cfc41b8833108e247c48b89f713b220b449681f902f22b444bf81f30836283428389c71406115426186e6905b32fc1fe84010aba07ac1ff8d470f3a12f44ec81e30f2a16b44fb89170e52054c45e833f106e222c2be8a030bc62cba2bec57d040a20b42f389c7141a130c9c1491f825a1fbc65f86390c4e141c48f87270bc6162c474491f9a8e0ff4200855d03b61ca41528cbf10de054c45e833f1066211c41b81e307fe1e542d681eb0f3a247c1fe83ff097a00a400f8025002e23fc4df89b703f205e44a28ad112e9141e2f08506923f351c1fe84010aba076c8f284bf0e520a9465f886f02a622f419f8833108e20dc435884503d61e740f187950b5e0ff41ff84bd080216b44a2891f1292106c4aad249129925264ee8acd13f525160f9841b12e5247e4c0897712f223d622a91e8917b0ff42008cbf054a23d42c5898e90df0d5c48f46e79116211437347ef8c9a1fa631c86270c6a18bc2c48d228c9b32fc48b8585121d141e65f85070b02))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89c1128099154607fc30c899283ff49240b8c2c1044e089404c8aa304e6088c19c89471236258c0bb81ff07c2098c832838d058a0b0c11e894302e2252c92083770afa24c211ec27305860b142fb83cf047a18f449887bb05ed0f86113822501322a8c30c8511129505c62fb8273079e089c11187bb2456213c42381d702e21ff219cc27312c60ce44679241149e18ec31486370c6223ac2c48d2707022ca219cc09904e603dc17087d705ef34fc4a542c1813209cc01180150582490446780c505ee34fc3eb42f79236089479a80b5129d0b061608227044a026455182731296293c17b42c192c60f7c2fb8227044a02645518273079e088c4a5891b0c32082c3dd817720be423484382c10672075c42783e106ae0cd4267894287bf089c11280991546251a17bc619210d0b6e17b83dc81330b6c04c863b0c5218dc3188d2f0702162c4b642db96520262131c273044e088c112908d215e0afc83540998b2602644a5418f844e088c112905d0712418204cc27312620b6c04c85930c7608843148637044618c44b889470a4e1ebc8328dbd2022098c1ef884f108e063c1018d2e8b2b24ac4d5820511f5149e313894a847f1214778418f84e60f3c1138223044a419484390af047a0b14161838b12864e840eb81718e52261204cc59304e6089c112818f073a0e6c2fe874b02e207640c18527136624fc4c889f9125e0b6c1ac81fd047a026411f85950b7e272211fc27310f621fc4118851202e485c45289db140a4e8c50540998a4e24fc2fe899104e608f42c989b305b6089c1108223044a30f48328ff920ba418433f8099047e0ca47d34527844e08941cd81831236164c29383ad1295149e29386388c9b08f449846398bfa250a293c227044a0e6c0c1839d0e96063c2c98273149e252c498895f12360d642e085268bfb089c1118225073a0e6c3ca867c86ef089c1118377069a076c1f44593a492258c288c5930a2216244b645938c7618a431b86311a5d0a2611e88c1102a0a222bec01d0442088c00a901120ca02141328eae84e72504111822519de09ca288d00b044e08841bf83310e3a4282268c63b044e18a431b82230c62090c26783750d35133e1138223048618ec31486370c6224d434d43cd8442088c3f9427384e625042c9857d0c7213da139c9410bfa09cc61484cf0cda134431c88e284e725041398c29119d09ce1398931128217f41e685110b4f2ca41c08aec8a23089411182d103ba4d0a1e6c5fd0bee25042c98223044a169c35b86e70c9a1c0c168879d0d5e034428883cd130d1b9e4a085a70d6e0bb436e4339844e088c0a9833912860dcc1a646dd844e0894859838921111ade31c89668b4f25042fe85a7044e088c1128703157e0b443cb8d43133919b62c98223044a2afc4ea45a78b26089c17685a71d3a19344ca818f139e16dc2da89211af6276a326c2ed1041169e1d285a7128d17f62be89410b262744139893d0c7227f435985fd044e088c1128c290e060b4446f84cf0f3a1e5c06881e503ba14441d1898913320f349a189aa879b0f341138223044a0bb43dc820721664224833838b0c7b0e3419c833b242518e61118225157d09ce4a08223044a2afc13943558e520d52139c9410b2630a431c8273099e238c26889d484e7088c11082728c732504614857d0442088c4fe84cf04e5134e06c9002899f15f44a0859309a6133c46f44d38afa25042c984e709a6274231ac8cf09ce258a267c4cf11b518be2e68e9c8c4f0ea44a3461f84060d941ff43fd840e1ee41fe461992360e9c4a345a7844e08941cd839d03ca1e5c6d4459381ea1b246d4457d928230a41119313044a2afc16881dd0e59141e2d7928c831f063c283457b8f6a400a0b1c00d01d60f540b1873f1c721e4c503809f023115de3dd82e7200515c68038cee8adf0df490e45658dc21bd22a8c7310cd9149e3d78c7107bd14265c78c868a0f089c11287630745131e0ff85cb09ba02d43de44019e82433c24d90e887ff1ee463943fd8c3e3ff21fdcecd085e3b521f6cea924d221f217fc87d25a622d2152d1371eb509d68c28f77090e45da0f9c4050da5065e05a8f7282f33bc477c842f1e1104b60168c6c824f41f4307409b8d7a1b92014c0e91e75005e4358845098a115479292ae801b0ff4200800d002e15740ed860f0c9900967f78fe30a5645fa00bc00d10de00944f6928d001a21bc01289ed0bea253431a862f0c4e18e437d83fb07fe100449380170a4a153438e89f10e460cbc194832d063a0da44f983ad2232446c87b911f204e026c88e4017804a249c31a862f0c4e18e437d800d00520fec00b840113be054409e8fef1fc603862938fe0804b009438e86e6804b15d42b98916801b065c13a856d001a065c4b08274801b00340709393004a049c0964025804a005c2f180c6825b065c0f98274824f065c13a856701c24e4c31e800d0162009400b80c7032607040dc85e30b4e4ad41f78127025a237425f894d08aa036420a820702f212942238cf081c3065c0708274832f065c0c9882d0c9909d62bb81979b36003206ec6f305fd0036006856d001a20cc0068587197e003430387ef122d007e07584bc801b09d442485e1001a1c7418d8327003e28342c58918803f14241f6894d003e175c2f185af07f60ff41ff84010f5e141c1528d470aba) (ReplayFast.packedGroup 6 0x125c24c8d248cc7102c204800f2401073e364860507ae073a16dd20305b519865588a5b0752297232fc32321c9075e40282471aa608d411b81d707ba179232dc5790b022b2a326c5c90cb918fe38d870b05ed18f66ef89b88c77209c04646398d6a13e231ac49d21ad0f363d586930cbd022634987d8803b142c2ae4015811200741108223002a021c14a408981120f344984631885a3dfa162c867058915ae6098cb7152a15ac61045698ad2196c48a406d80da20c215bc57d038902b6056868f056d18a63cb86e2828b4cfc08a4001800200240a246278092027e04f8d8a843308643e446198bae183c0ed932e89f3172427c4615840201e494289c08bfb198c7d2400d801a412a2fdc00d0f3d17de00687068bcf003433245e5801a4c522efc00d0e11170e00690908b7300343ad43b3801a0eca0c4c00d031116ce0068b428b4f003489d4595801a3e7a2c9c00d245915f600693008aef00343974543801a4072293c00d20e1145600687208a23003444344ef801a322a273c00d0e1913460068df4899f003498144c3801a207a1fec00d0c290f86006938887bf003490a43dd801a49721e0c00d24dd0e360068a6e871700344634377801a48ea1aac00d24490ce600691c4862f00343564303801a46f2015c00d00550bde006863e802f16f435986930f561d3400b88bb0edd0bd6113822306ea24d216dc0511aea09c46b3419583ce0652163c2ed07f90b162de88f485871ebc3b942c18d6a0bd214fc3ad053d09ae316851484cb081c72a42638f3209aa130c64715b908f61038ffc83ff17fc68641d782b60c0a0e8c7bb191d063e050839482e3003415e8273249902663318856810b17243ba405786b6356a011c00d010a015c0b8809904e618ec31486370c62008c7f682c112c6253c46784dd24e6252c1708e9d0b8616cc4ab895f254e32ba011c09902e218dc0118471107a015c1398223044a253c4a9895f08aa425483982bf21890216042817112ce063c02b81d7129607fc4b1922b109e222c1058099129e41e42e185b312ae257c95381d083ff02140b88967031e07fc02b80990c52008c31b8015256e13ac353894f08e2472c34b90ca83ff02640b885e50b5e075c02b894b12ce253c4b1818f09b63a720e8c171013218ec0138ab90bbe06148ea854303a1075e920808582e202641e0805704c60f7c13983cf044e088c11288cf12ce252c06b86b505ca081c3dc92ab210e41946de884707160e343e6863d0ffa054c1aa894280af253c0b8809900ae12fc95b8963010a136c26189671fda254a0c7c171013209cc17183c11295015e113822501322a8c4a3827303fe02140b88221044608f402b838903ae043c1e0894b05c6063c751900904ca0b0a0ebc00d044e089404c8aa3128e015c1c4894f0c6e18a40ff86cd0d4e05c4042820d0c7618c400a81d70bce177c20889571fe2101479b909d0912425a02bc94f0c6e18a40ff86cd0d4e089c04c8171010a083400a826103ae179c2088957080a441c02b8f4c84c308f40ff8227044a02645518947010a05c413982210446043c1e0894b05c640340c7826105870a54498423d844e089404c8aa3128e07fc0b8827307821b74171894a83ff02140b88227044a02645518273004618dc4a3896718c63fb44b1895308e2253c41e86f712bd075e0e581c9236e49ec45c415781d6475a042c3df119e0b0c04285f902f6081c13980d7079e089c11181ff11d625b43da8369047a213c0eb815502ae250c121895a810b02640428171004618dc4af883d0bbe11c40ff8723062e02ca161c59307be021416189ab03fe2bb2161c09902e209cc0118637256e13a44d084bf08e2268c41e89a918a216e490889a4858313a495b423d85c20f92042c17101320f040b8809904e60af49518085142a07fc509858912f907fe38b8098810b08f40ff817101324a8c00e82210446005416089ab0b4e24ec04287f2858305c404c92a3044e089455182730442088c1608b29052a0d5c1c0837300e21654452884b109e20d43f282c3058a0b6c4cc88df121a0b1c1c4866085b709cc2c488cb09ce21f2162c171013209cc950887d11c90b0e479898d0b122622160c17101324a8c113822515460b0c26882c08587089c1128099154609cc161899911b224e406b88c2858709cc326818e858309cc11082231312260c46a8937031e035c27382711c3615da11ec17101324a8c04c8723047907fe04c8227044a2a8c13981ff133a26b447182e1044e089485a8389211507fe0b88099254609cc16082e303fd0b064d588fb0b121c5c4d741ff82e202649518595044e089455190b521160e242688993130623dc1ad81fe847b27f448889e483ff09cc35a863507fd05c648d81ff119e05c404c8629004618dc00a8adf129e38f44a98471047a2fd49cb84ef08221e04567423d929e089c11280991546251c13986290c6e1a9c4b392ed098a257c2df8c5083ff05c4924823d07be07fc4a1815511d507fe4a58177047a09cc17081ff03f6035c07b83cf044e008c1118015018a250c4a780b51e963cc4685833505b508f64a581ff03f6089c111824305820b0c11e85fb12b50b0e4ad815711d50b0604c8227044a2a8c0bb8946847b09cc17080d7079e089c11187cd108e3dd41ee87b506ae24d44b641ff83fe08f41d3894a847b)) (q (ReplayFast.packedGroup 6 0x2d5c535835b16a523c635c86bb0c7d171e02885c68c7b177c66c42438c7a090a045c5ff011523a60f180af067110ce2e4843290ab1d1c42a48e78c9e1c9a472c73510a9238e32785a691c32e141ad8b748b6f16dc0a845b18b624dd246fc66d0e4d10ce2ea8b0887e730ec6ec843307e51a5e34b904905ed237601e8f0e91b7011c84948d9997a44f42478f5a8def1af437b478b870a1e2a298c0310a6122be23d8f86889f062c1e24437915e10dc8cb844f1df910de21a84371e1923464688c0891ab179c37286b90c7d234e38e8cd891a312248da48cf877e10844309384919b090c465c3bf137123261218d1c918f112475e48c5a022432413f8eae9187198453448c1849e229a45ec65923d522ee089810f0046133c9a548a78d3e1a841aa884882cb1ccc0b248a38c4247ac387447788fa123c23b8f409117112c86a416d82d605b4739408fa64e023a410cd4b1afd0e8e1d1875d1041221e37186a68ac31e840f6856091070a4c03182930e5f1d243d0872e8b2703042c948818e62097243fd1f9164d21e633e91d490eb1fcc70348739b3229f2437c6e704a9219e10681c48cbb171c32e477f8efe16d242bc111021207d242ac6e30c7d21263f785b4908b0f5c16991d900ce20c241ec06704b506e600c81b88d5b003c40243e787ce1ab21efc0c307bd20de73284451cd920ce1ab87209063171c12d41b9801e06e2416ce130e760bda318c6311ede10e47bb4631888a18c2413c827207210e48204827888a3562411c58b151d20863b082f6903f05b40b58e8288eb012c23a4819826a475240ace371fd1203e78b8f1f09023c62402c5fd0849200632987fa8fdf1cf439c82f68b5716e40c485aa881f1c74207468b8d1616d23f5c7470b691fa622884391ccd1f7679c82d2819f1a1c17b405b808a033c02d85e505ae006c93c47d7888a45423e7c30307c202ba3e6c44522311f2666580c88f8b1f148a78439228d1f16216844522a91ef618b88608f771aac3a982f68f6b10bc89a47a79b8a1b923d1c6e30d6e1aaa3cfccc519b51e6634e8ace8cd3194c9c843b78cd20eda3c9cadb1d911e161f081148eeb08ec02881f5067219721efc25b0afa0ce40fa41b9803616520d8c1b9036207d204fc11100920f7c04f86e68ee7193c4b2476f8c9e1aac394c6a10aca1ddc394475b852a2b5c12e4119842604623a8c445205d1cbe92c88d10e5b171c12e47298b8e0bda390c7490c9e15da386c4391e7d0bf617e939c8e13077c0f88118820b24cc55581048b471ccc6a443438cf60d0a0cac5a303290e661cc82b888f3025423c418b83161c1e0c3802a8dff150466c46fba25205ac7ef447d9e7a434423e90ce8def1e24221cddb088508de11b86aa8deb2b5432890aa8de712ec7ac44c9899213842658a2309762e72264cbab144a132425d8b9e88cb11943af90a50979154e2a985990b361bb62da80531d411b9e035806703e91ab61e88349068e1ab4054c0a903e9130e1b984c287bf04441ef422d8f3a199c0ab842480db192c116405380a601b22fec0530bf9159602985648dab014c36a46e380a6420a36ec0531fd50c3e029830e8d6f014c62d46ad80a638c2006c05300191a6e0298ce48d2f014c819467f80a6369a33ec053206d19b602986f48ccb014c70e465d80a6411231bc05320dd18160298ad28c07014c37f460180a64cea1efc05307bd04d602981348bff014c90c45c780a6414a2ddc05311890dde02983768b6f014c8f045b580a61e9a0fac05303e916c61ab88191402383a28dc3ad0cb902de0cd80b688f349fc01b8c8c80a7014c28d844508f114162a2929c80a7014c56c85c688f310e430186051c2211445e48ce688b30b8c729405388b217fc0298acb0c0617fc2ba8ca488b316c423c80530c02116438e85048b63014c30185ff0dd914166558cb488b3014c2ff860108b232a465985bb193911e602985ff0c061c5c563445988b217142d88cac88b3328c2da8c9a878716dc2e68cac83d318cc31286a680a70f0c02985ff0c0a07a423c847f15e611641e181e900a617fc30284f1090e11e431b44598786014c2ff860509e219f21e1c6010c0a310c332846c83d3014c2ff860503d238542458a5e83d3014c2ff860509e219f471d8ad50926345a02ec6510d4d014e3d186e50f461ba402e86050c02014c23685ff03d21a6c70a41e980ba1814300805308da146c2ff84991a2e13cc087844919d9017623f848708f2014c2d787a30dca146c2ff86050a0a343c70c84f3021e339c02e8d6d08b2194c0f486ab0786180c302933f084619b202ecdc1021e339c02e8dab266a4154336c43d1c2101760188881087a200c34b805c8a0b17fc3028ad50d363462029c66d00a6141423c848708fe386431bcad51a311416336868500a638ec2498d1709162b5470a40538cda1a1431585050c6e014c71546378c06181421041e1801e4fea029c66d0c5618dc31983c10d0a1414029851b0c4647ac2178e1480a716bc2ff81e103d2180468b8053027606740e28b49163d141633685ff0c0a121c33f85050d373324279467f8cda2b5433f4697901e2d1a33fc51b0c5611fc2ff86030c0a10842798e11021e10f4673467d8cfa12442428e3a8cfb391c23c8e4c8cdb188c31b86330765199631186010c0a48bc23791f30cca38a424e8d0e8ccb) (ReplayFast.packedGroup 6 0x21dc33646898d121a2a361cb9509c22e4a340c517103515c628692a5035111f628686b688e72f246ae86c502ad0dde31b883085730ae444590d0857310fc136c44521d90646389837681170f5439a86e2803b0ae4046826d008e236c23e819101164d3c08993ab253a4d1c30e80610c4615c423984710352007471e937b1a39064615c808d04da236c23e808b269e042c94e934713d6018434084f103221a5e0d4850d037106461e885f524920ed46d889110bae0642340c50d0979022e046826d11b62ef4045928f12c513b636f869685731a04046826d11b60ae49a793ab268e01843118fe708e238f42b642b9811a03dc15c826d11b625542768a6112b51a0604682b904da236c4aa934f268e4eac3118061253a1a042398471003a396a340ca6109da03dc4ad44ed9e8e43d424490e68233157429d9290811713b4045811889db2984136408b811a2acc384826d008e08540454119811a09b402388db1c0227ac30e8e211c0e04643c542b99b4609b623e808d1c0213b413682b9008a18749be805a8b7744dc7a945958b2a44b421691328663178c0a742b984da13b4046847d26fa06a415c8e01011a0cc463686c30d8e18fa2cac439088a4492198c61d00861654136808d057213b404993471c02255423e8331127e499a198c50d254a4df412985bb066218fc180868d11e625922ddc3950c6d165604680e9057211f434088e505ad10664168c24857311f44aa808d09da09b415c8419125206a220cc2d501d2106471e8130857302343548d3b0352410c65d426d89da380423e826d008a187415c837f00b50ae613680450c3a0c7c2768e0108fa253c02d426d89da11f4136837f035209b438b82b8873300fc4ae42b9811a03a4136837f06ea16ec276809313d64d1c4aa847d0a1a1e642ca81b918da4a940898043076e499c31582b9267a0e6471e869d241e22e4439c71d0be10e661eb84f1097a3ee43b187ea84db11f42dd84ed268e02344aa8399110e0dc49d281311c7a25cc2378deb04da383443949739e6621cc49dc58b16cd221e1cc847d035213b21ccc5bb09da024c9a3808d12aa11f41eb82d5070a14343cc907b254a0d241a389110b6a1a341cc45bb910e0dfc1ba84ed011a11f449d802d0352023463685bb254925c626b84c1173d221e046847d155e13b41c2847d0a1a06a483d81b9110d25b63c792de8d031a044b649639fce15b2276ca5512c64d1c4aa84ed12be10042558d11197113b64b1934709da255423e8b2d0f021aa24b6c02d1c7d258e4aa848f08fa258a4b5c561105921261ea884892cb06a4952869d12ca0bc23ccc50d03521e6495249658c6e237220cc50d03520d9c20c91d88f334cdc3cc426d84da3ffc24d8f2092bf257c97d8f4892bf12044af49638d5225843c08b2c92c31a1465d495f89123cf2443c3d5076e221a479d25f171a207246ec8dd11e5103e38d840e92534834098490fa1fe1d2232dc65b1252161c64e46cfa18242ec36790be91bb243c5e2835f1511016e02d81a8807300e446e495d806e00ec78b495b8e1a10e4870901508f243624acc57517f125564a6871d12a72a2c2c08bf692a3300c3b683c8929f4924098411987c204624a6cc010b162a2a4a4cc010ae62fe24a3ca2f16b20bac5ff494585c62dac1ad8a6c928729d45b9835b170523865c3857514e10d66470835918ae0d7c547494196562d041d48b3291cb4a942dd825311c916ee93385bb01bd239670093a711c924fe398874891cb2394933493d9a761aa2443c64f110d24ee23e86a892732e5c2c58a728d4718cc351492191ea005446a48f783b6070a0ebc37303ad17ee49b85fa8b67008c2d947bd8d0a23da381c96f0f790f0e2e583c28bcb1c0c2f241498f720522288c73f0a210e2e49b838a8d831d7449044658d82119249bcc29002924d62cb853b0c4611cc01086250a41171e350869f11ea005417b42458476171a10dc21b04890d1647a834485ff0b8417f46d5814a1b520a4c673029124ce5f38b5d05ce28ca23ec8f5011911de23b847d21c6120c7a14305860a0cc2485c90b17e124be5678ac686cf0d9c72e492d98fe1734598448f891e3d2494a8f42891f123c868849b21dd123e24a848f21ad24ae530829a924f10ec892449391b2249c2498f52826704cc0fa48e191c229da494c65b15890d661b283591549249601183e0895b2e2c2564923924a248a493c8d9225524965bd83ad074e2dfa491cb0b15fa2bfa490c3090739247e18b855e88f3122423c45e78bce1b9435c85f69233246473484811cdd246624d84831e0504d62a6813508ad245e09a830e922b09dc82b43c18b92172c59c43558d420f041aa8e1292270e342da48cb919603e2488c113021607d2460c23b00a2088c460482d905a16d247fc8ff17d915de2bb87770b6902ae055846e8dcf1b9c12c48f991f22a222ddd3470b761d6459d48f591ea4e4c482c71d121915b62b689051529243e1b2835915092436683858119f5242e59183ad187124162b68d4092072a6c2e48a8a91ff338461948fb8296053401548f995360eb452c48f78ca21aac8e587570022311a2b6c56d0b0e2a4213dc8f711f240d413d8ee491f309f41438e8a91ef4484813827f1d9123d69c9813086d73b9421c8eda86cf0d9c5f8836515310d9e1b3836b1511113e2be844e91e7))) (q (q (ReplayFast.packedGroup 6 0x240c54a464d96ae2da43268b62907b499441e82d2932f035c0718a3092e733fc5ac495592aa12f248ad1f90ad114462888568914f24547844729848a0972263c20101f90f0e2198729161504e64bb813883ab0f0c6168b3d169a16f45a241a3898e07540d147298b962eb22eec5dd029d02be4a780ae8d8f0f5445346818d3e1ca21e1c3c312e51546363855083af24dc0eb422582ba1a02067c225019d259e00a88f51385238e00a88f512cd0f7e10683de8edf088c3b7409f9b0e027a3e7c0830f9d00361ea800c8eeb238c375472984461ca230ac2230ee90c26272861485b70c2416d49958d6631224c9c9910342067c78949919f7e447c0ce8f508b6708442d9498f97c628ac5ff45598ab207d24c6c50d05a6153a4c4ca39185e0bb45f64987a00e02b24b9cde112e50606225844d1dc902be0c080ae930b3acc21c8eba924f45c440e8926896f12e46ef84b69307118429d860c88c311842ae498180262df24bfc381003906260c485ac92fb0194750497b800611146e9497981d2497c1a2407f806201fa30dc0f51b1d0e2e223917686170c2c223904686173ac421d90cc81eb497c30d40f19f4603c407a842282e30e2c18581708c37186c1df86211bf925de29e93d692e732cc2df8cc092e3053418b81ac85a306740d08fd882e305c41684965850a09e4748495f850a09e4746495da4be1da440e4033806600f4738437586ea45c21bdc29506f6363a4add01321aa09fc758495581e60972351c6a301be193c39b8c27097924b659391f11b1d0f061e0892c896f12dc25a80f31c5d186e92f83bf07163d74168448b89164a64875448b8c363cf42458f42929f07940ee81c2928b08ec028494382e24762249d01921e209fc75c41b5836a124c22284511dd9124e0da917b088e3c12070c4930b1603824a0c2671d35249e6ef82551622019e03384bc8d3704bc34d47019c3e13d21f7c70107dd22960018447088a33ca2f6c5ed124d06d6226843f08963bca0d6c1b5035a07d2380c58109250e760cd8f9287370e6c2e985d117310e6e58585cf160102f605e88a4834f2d2c09b839d07361c040d346c184061ad43ec4671a30a3e4c241919e87bb19c491142d980461b041cd83dd05b122b63ca879d105902f645686d88017002c05e49298906126c8d145b98a7a053a2d6c5b90b5920de14b836689c7287c46d84e3172511ae51c80b5163d065e235802a815313642028196814b0294054458395162fdc2c18c008e6320dc22384511eed10a6214874886b7317c1ad8c8286c70d8c1b48c568c731cc431c4927895e07d2482ca9b1a6a2fca47bca5906b62c3a472c8e5142123a65f1835b178d20664748a94872f0e5c40c48e997da0d6c5e648e5a7b228b246ec29906cd236e26c84d514450d3e1a7834d0fde07ac34288e891b328b451e83691421171e33687770bfa171a379c6f311b2126424d914291b33d7c24b8f5a91872c4c05a8a2c90cf31e467a8cb0908b19fc06346f3a25e44ac24e8f528cc3198450743fb87f6249c765466194e20b8453644938cc2230c56083a71569038654f80e086cf124c383890110ce0d9c90688dd11b21bcc424929086cf219c38388f5002a0d9c4808dc524b21c84343920d108a330c17988dd1d590d9e383920d11ea219c1b382f31d5a14346618d6f0dd2484483684e9019640c47308ecf0906236c765486791ca371438386e51202219c90688dd0de6436c94848e590ce236e5bc85b11115219e43388d98e0e48342498901276249643a488dd0e661bcc1d086650b29124e249888b927629aa249c707241a0d9c24948878ce630d2433c2f90e1d218667c8b64909319446354821a17e114475648198d1a1d922abc557103120560de80ca86a70efc1a9480f88a23ba23ccc4271f4631523c4c8f509e51c1e48281308de70bcc62e8eac8d2f3a745f1435381f21084430866706a518e6399842682db05b492d461d8cae48c2249c4930b610b660f282d8892708a42494563888a3a021fdc44707f5124e2498451088e40ac5bc912c89273a2476a8b79088a3b2a1cfc49311b244a216dc39d073e0aac38340e185b631a41d58c90804b3fbc012853501c1132605a8d6887df0fbc4a08c850756319221ac43f23650fbe4a083ad074e31ba16dca9f166d025e3bb884880b7078c47b401d803a01040468e010c3a23d41f783d1012e016c1f7801d183e0194046810f1b96370c21a8dd2812f007460f8065011a043c02083ef0f4a1bcc02883d50f420f5c1e8806111ea13245c0809705b625c47168dfb16ee250c4a2841516e22e1c19a8563279237a204bc3ef003a02c49cc8329012d13261f78d63003a307c032808d021e372c02887a511ea03dc9478dd304ce13222d4c4d51b590fbe1f7939900390fbe046801d021e043460f85ff0b5220841f745a9803a307c032808d11ea1a5c0878788840b081431c43b991ea41dc0d441b78b7216a20d7c1b7035e07d2099c3b91c4d04be09781328b7723d43544185830a1e62152d137054a16ec23f8f568f33177443342cd8f320b3454c47998ae6162c548478b901e2054244849b1fb9154612985508dbf1b8c36f47138d1211b2384c9ef0c663e021ffc20307fd06560ca89168c6b1c2479e863521a51c26384849709323d22384d0f309363d12200c95f08011b7e38a8e3e8d17) (ReplayFast.packedGroup 6 0xd5c46588f681131ee41f28089109e2c9443592d107fd034e1d092910e660d741eb85b501a60efc7f3855b02ba19f42cc853d0a41034e1ae8c6c806b01e41d98b2109ca0fb458982ed0f7200d458686b501ae0bfc801823b06ae03e447b403587662c841f68b130f720bb42c58b23040201e458a84e501ee247415e8413164a1aa434984a704be355458788f702aa400c1f287d901a60354425884f0f221ac43f888350fca0cfc0b7834101fe048401a821a894f023475e44138b162c8c2c0871516310fb62c58b2301ee085c9b6837f09150ece2c58b230e660d7447a8a1b00f2129c25f84e9162e0fb41d985f50c1e2c4c0ed81dd1fce104c1df84c50fbe219475484a8898b0d7443e84a985ae2c321f6c8f514360d742da81ff07a215845868b1308260fb21d9c4a709d2246c1ae87330f3612a46a486210c5a1e8c1d944a98f361d2c2d788f51436129c2748b1701b22c5425f873306ba13f433e8599163a11542c8887b10d21294209853d1085129e1ae873323ca183468d81df0b6a18a492c902512fe06d2044c6b3098a02221ffcacd16390d761ae8b230b1629621aec35d07fe2c5c35e8b2109ae2c521ffc4cd09961d021aeca591b8a0d5c1ae8b210a1a1abc1c0837f15f62c4c33983fe86bb218c58f850d0d5e246c47a86bd0d721afc35d8a1b162e2c3406c8a5900f208048e087df10ca0d7425384a91636114c2098fe703b6479437080cb162a18f420048638c0e296442ac587163d127e34987ab0db6218c24f4801803a0d9a3a0cb2111ea286a1ccc01d022d0c86190924085c70f441ea88b280730e6401c42c185c6224416046f78dee0b8c9ea43c79c8a0f1c68a46f791ea2fba09ec99d09fe04f4301464196be2a5230cd0b905f6403a1b4c36917e5171e2ba8c98891702341b3447d8bae142c30c860f0f2a25a223bc0f11039118640083d711ea171c45841e983d21ecc0da42a988ee122c2ec8c3e83d30aa41be838106e61ecc37b828d0d5207a4306847d057107a60f493bd0e821184989854f057111863ce86a9277a332c4c0876b19721904802830f08c11bde3d98b3f204616d428686f68f93107468e47b38b8e014411d87b31b4619445308409052a334a3d9c5c70f660f441eb8cc312f51ece2e3838103da077c3d08131059a35bc307853d0abd1c9e4bf81308c9b0df404645c780ce02341c084190261159602087c88833019c20c86a9011a0e04279c7231add1066033897f0832484495185e911cd106627480671b4602341be897f0dc20054191864f09e61c8c3bb869f083113ce56b8cb9024f242c3e2409780ca4c72033c5c7024e032c9cc84fb09e6159437080970b8e13ec3708565064e0dcc14a868100cd025e6d8864f002a025c3278ad7019e497c4e345c7824e032c00a885f2546159456b928d242221549d441278b8e049c19382950c9a1a0427d464d8b8e0c9c093829506e613ec2b286e100cf193c00a8ad70d5613cc06787370d06497c30d80670e59171e32687770e2e049c32780150e4e1b842e3869f12d63472326c127064e193c18a83230e4e15943d9837f0c991ece39385650c9e049c193831506461ecc326c4bf06ae2b5c35584f3019e478c371925f04ae1fcc1fa864c8f670c9c1b8801515ae13cc39b88748e4f13ec093c64f064e0c541919249118e0dcc1c08295024e1c8c3c086810e021fec95c89ba824f492432786a90aca13a43b786e30e4e2b5c1df868723c61d0419887b321b61bfc09348c7864649243278015137a1b8446380978e2e1a7c04b8384918f26f4274832324920c5400a8ad710aa231a4dec323249231743548717137910b6222844708590fbe1f78e248393072475d49c799861c3a4e2d0b51d5609fc80649c39f6209fc73949c18b16295a216c42d1df5095e1a4825690eb249c43a485f8196217c27d49bf9e46397c13f8f46918f231c1c249bd85e6167c75d49bba4be153c387464d8c9a2d62463c8cd0599051607381448f6f013483147b381c238920e4c1691f6106b63d987b6829b231c86b414b841a07240a5814d035926de21d845123151ede3db8c34882f2fb420b8c2e9297252c17188e29367145c2f849af9942162c56249ad842a03ac275811a8983214c2608c0c89ab13544d644799f1a413c23c91a889ab135426b8c2e935b2ff42708bfe935705a46e6430780420c1c59d490b9216162c47c418f8f2e063c95249a397822fcc1718c368c07268c58943978c060e5c2da49a991ea1434636895a89ff23d427f495b97c6357c5ff4925870235ba48cc689215906fe47a8d36835b06fc49281ac8ddf192c94f8ea68d87111c2228e928a3f246428f46718dde256a2d4c5a90d8509d63388e4904e9269613f8eea88f311e48cc457191ea15c24d1cc07164126765ed8c18853f30745f38c15053e2c62443cc2f0cde30c22cfc99d19ee221a055c59f015524a6494848922ed2346746845120811f0e46887c2934326847bb8f97092e3e4a4d0c9a1231212648d549a1893a126c8c2496591ea268408b46598cb24eaa453c965114d21be1e88cc5039a21ba4d0cdb30229267e47a8da4933b33dc5b34985930a10ec22890de86d70dac228895f88764552377c95f0ddd08fe77a823f1dd5147e77a8eeb09123992287c0210a1e247a0adc51f23aa056c71c49998a1a153c1eb85b49207)) (q (ReplayFast.packedGroup 6 0x29c02288dd0ca60c4423082d8814f194c0b88687014e1afc35340a78ca605c43438aa90bca061c1838a9d046d01d6329893724c2012c05380750cee1a1c0508759077602a409680c88153092412582db05ed029e0258653014e241c35488f50191029e35f8c2680eb012c32988ef27fa235c4a140698c6e059200bc2411ade2434399801700d201d406592d9267e08549479291021e042405380a902a6109440d88a502c217f2054c55b0ac205842da40a78a1a2174185407580ea01a400b8d6f121a0904053870109ea182c05490db02e63f9c4be8099181621da0b9c733014e1c0430587a50f2e078c376855b0a1a05cc7428713146a10020b9c60b25a2165c3548400815309046b7890d002e01a403a80a70e02182c39980a903d607b42da81610ab6198c0a941618b32245a0a9c1610e661554214817b02a617c2054c2411ade243400b806900ea029c380860b098200d47f3866301520f441eb83d3000611142028a8f17ce392c5dc8c1903f20b02054cfe70cc6206c39985530be21adc0b940a78e6647943068d1b03b6077c7f38663014e16d42a38599159e1adc2f840a78a1a110a03ac069002e35bc48682410e6623d40658075014e4794306818d03be3a14389840902de2b3c28682a8814f02a430585d903fe294c05341ff8e6607fc7f3855b0ac2057418741ff8e663a14204817b148e1dcc0b9417b9036168c0f687790bf905ce523846d02de0f1c001416f8e661de42da40a98e66183c0ed81df1fce198c05485b50eae1c4c3bb88b881531434370863480eb005c47a80cb0d9a238c0348d6f121a090439980750152183c0ed81df1fce206c331817304d605bc1c682a3014d05ce3318e850e26291c35588b882df183c0ef85b511ea16843af88b908321c82054c2411ade243400b806911ea032c03a80350e6617c4054881b0ab60584331899b0852054e907837f064625fc1f740a9897e23d439985970b3207fc05385b5241e0f442b08663000610145198c05183a2f9c5ec8d2101b21322053c50d0dc233642004075a3ca183468d81db03be17c47f385990cc617f4039ccb9036901a600b80351ade243412087330742032c03485d10b02284403980750d7a4e8c27481dd03be183468d90a30b6a16842f84075953602d426c81fb152e1aa43498b6d1f2a3e3c57c8a890c164db453540739ade243412083a100d216045088017019600d403a84e900e501d668d86ff015101ce6b7890d074201d46b782410e6624341d08017019600d40348581142202d405384050ba201cc22885b50ef23e4a053c3d10f36266468140738e66029c2da8ccf253a000a034c0171ade243412083a1019600d43998a8f146607e426c80b500d201cc03a80a70b6a0f447b08d02814f005439987570ea61d54421841d0bed01d600a852680e71af49d1860509d2077c10b8e4b0c1a1dfc7b34069806a0e8451980b501961ccc034822500e61af49d184e903ba077c68d86dd23ad01ce60e85d5016a136460c86a90d262db457c8f8f1f2a2f9c5ae860b26d901a62f8860d0bea13a47b0829e802f35bc48682410e664a8c108928d256a1c7c2d780730b02255c03a8017074228cc10080690eba1d84421841d0c7d01a63cd87970cda1c7c60a8bd902f60f2c9518c1d04224e8c60c83a114661e6c3cb85f9256a1ccc421876509661a3448b881b02a6497c5dc80d70faa0f3200bc79b0f2e1c7c10892a30e66005c9258d490cfa245c0348842802f1e5c946879b0e661c7c74287a3180a30549518c1d256a12fc10881830eba210c029842906ae005c805838118322f9c5ae88f505f21ebc03e84d3146501d62c08c15183a12fc3998075180a029c2da83d707a62ee46288bd8814f1ccc7428d33180a30544ab84bf0d5e14340538c19071a1aec28c8d911a91029e3e08445093d01d660e873327460e8460c86a914661a4c3d5820100f201d42da86af0a1a1b2436d8bb91156035c2d2407587a23d846ea4073921a35bc38f92b504224a8c1208733151e2a6c54984050e9a01cc03a93a307422a5c3548a110d261eac0b780a70b6a0f444cc8dd4814f2a4c2fc84bf0a1a1b2425886db1506210c2ad89b911420f3c57586250e0a2a143fe84090676441a03aca93151a3a1422a8409000616d4389850d219d01ce5478405121a35bc38f8a9325462a6c94682410e661e5c3cd8073151a3a142a3845508121e8c8bc86930dca2a5a039c90d1ade4ad4120807303d612cc7f34073848235bc399890d04224ad438f80a725462a6c9d18a970d260e8450886a90f361e5c5478a9311da23ac9468917097a107c03980110482243410887970f361c7c48b8a8f11d64a3466c89711b4101ce2028d6f04821ccc043840b123e3bd46d09183012201ec0398075102a0cbc280821902e5029e3cd8797014e12ac48b855a82df1abc35a85b507ae2a0a0aad21101ff1e242784035806a2962071c23b18d903563d986e4806b00d442a40d385d20d941f2408981ae1ad41728308806b00d42ba8b1a806b0ecc590858b16461ccc1ae803514360e8458b808907a24e042da8afb0ce6035403e80d281ab4e0410a937d01d249241bc82d7003a063c43740d395f62c3407182df01a62c3c1af828881a70de46b540898b162c8c01a8a1b162a0ecc59083a110a62c5c10a8b130406034c58686030112) (ReplayFast.packedGroup 6 0x4f2009cf1d1fe60b4401a401185160072002c349000201247c684911f2600147c889350a76104400880130e11001602f8f1d00923e342488f93066e011c2958e6d0076001411483ed169d0016091880b0fda001202fc0491f1a12446bc8f92809300047c28f7f0caa4eac004c43b1cd900060958481091200047bb90db00bd0006095848101ba017c0d3800100923f940208ef3045219c4036880b0fda005c29e800902464602004c525000b05a42c74001825612040d3847b22f6017c000810f00060182000c12b0902069c23d917b0006017c00280011fca152409481508003001406e812b0902069c23d917b00be01fc3258ef3006247f4403889b10161fb440191cd045205a42c78123230214f400480f70ce2000203fc525002d002600180c726ae02449f081ed0c1621142aa821c800b0374325812b0902069c779803123fa11ec8bd805f0d2206f47f290d51de6202c3f680050a4a064c3e9822904ee05a42958f652302002408f807f1b2203dc21d85790bb602cc27d916d14f649d41bd4005832600120f6c67b0be617ac3b3858d0d2a118c3668378834f46bc02f400582d2001202fc12b090a12048c2927b02561204242918509123e4c026840b0a4a04ac2428ff309123e4c240918508f646940d381691e12043c1a189b51492055402f84bd0a1a43c20d3c12b090a3fcc06e803b09123e4c23d91a50c96069c0878231045e202c3f68005032626d20d3c12b090a03742448f931e12069c32581ed007608bc40587ed089a00120f6c0f7083e43c20d3c27721e103760958481090a03748c28a6120ad037609584810716410406e832f1fc90376095848109123ddc195914f04421a4411e847521360c9c896865703da1d9c349831b220a03741c491810a7a069c9eb90d507d623541ed8c6683db44b423a909b21aa0f6c0f68389063644120f6d25303da0ec2226c193019508f624084891eee11ec8bd810f1de60cac8a7844d21aa18742b78327225a059c11e444da1aa14340878ef30096418c2268167064e44b2226d24109fd110e0878060871704ac24491af06932984796412b8d2204ac7c38929093a436c8cf412b82564e648bb8497233e390422380611e0104ae1a49199021e3c049cc838a800300042984129825604a49ab441f84ee14c400482fc869312fc1a4847b091a12448d7919e883b23d49a6434986921254457434986923e320cac1e703290ffe45d801c85eb0bd41ff418b8046062a04ac64b0129034e10180d283e307c448c43df8026143a1e6c8f50799088e11183de882737dc351437b86f60a6a0cac1d90329101e10685928267060c099409f8212027a200c2150bae183a1ffc73509850fe63a489011101035606a86e887df00d46c18a1c87db39b44df82771e5902860508e32879f264c4c88f5b03363f221e6c64f0ff50f2e2af855d0cce10921d9c71b0e3a10420bec37d003903be328817c818b03bc1d980c5078f11342258eba87671b1425a841d01de475c0ee91e50cd6354414a851c851f3f3c2208fd881df031431093ab0571031636291d701de077425a841d0cd6055c25c83b3210a153c06282950c9a0a4a062c3b30a9e4db43158621078e0a3c022921d1a7e483406286a5239624ba1e3c3b30a9e0df414c43bb8c760a621d9d08519f90de625184f686bf043c42f435da00a1aa21a1c04725e108c612f801c812b122404a8ea7068619ec244818d0b821bba003c899113a473440680070461029e1458669014e34fc2a7434d89564eb21a4c48923310cfe56b85e90d56033c342861b24be255219dc33b03d1018652489b500be01840d8433b91ea1ecc45886512396003c9d58a6106e61c8c3ad41e991ea07a43d987a50dd105ee0e5817a863f434c17d90188623072c01a430fa30e3c2c218919486174f2c387415f82be0d32184d0c3088a4322183c4bd01fd098e12f801d04c50bfe524806302c1052e3cf8cc51a26052a176c5370a663eba16dc04d1bcd0b669e5829a858315642da425786920edc12b8385267e073202ec68500b907e60fc81fd1511062e0c5926284af1e5412282568553142c2eb938a853f01f410187b90ce6205c069415382a623d4039878109d22b5c95c82a30dc2193c14f87a30afe159c00b8c010e662fe214fc3d107ae0a7a151ca5519721c3a14fc0031a4210143f140738f0201cc151853d00e60a8c8f281df256a23d42f88599053e24046e28e17116221e400d89810e5a237214fc64f0e8e0a7a151d2b523ca076456b85e911ea005432787370b5a21ca14fc8f5002a1be42cc891280e70b3414f80730bae35ba039d2b50be201cc328904d057101ce56b91e503be077447a80150d5609ac34290a300e6472c356898280e701cc1f9429f859a47940ef81db11ea0054350869f0ef640142769085105a4ae4880870e851322b42ad426b8d061eea11ec3db151108de146801c844b24f42a7421b8b2e1da210cc3b9198507fe1768f110479036e04a80db25fe4bca0fad0c70ad107b6438884083d701e450f4191976a2ffc1728a2e807300e420341298252215a0c6c0371b0a2b9a0c3c25f003a16c20bdc509006905ce2ab81f482e3251414a4165803a0fe41494161852600720a9c01717ed04b614d8366815308ec02882230321029e32980a711ae1f72053c0a7008a02a418f88dc8153)))) (q (q (q (ReplayFast.packedGroup 6 0x23d423a44b185da14d47d644ad90ba1b92254c44508a22502253c4a7088e111478644a7a312114477a449f8d862342246c70d1e8d00263f480091efd053e191814e860f332c9d58c47060e0fca20fc8f5083e0eea162ca3f144e28dc1628a308283072c0a0447588aa032a237c031189d06ce66580411492367444681b288c7126c17d44618de6015c30c434b86960a4a22ad2a313611136149829b00c61ca2221caf51f5242e485e853917b110ee0b08836885b102c012441f80ca0a6220cc963026109ce4a582728823041c203c295064e0a621f6c0b500690ba628680d518b90ad65b18c2f05d22fb2131c8f5152e143454484ff05d200a4535422f9f1a1b447c741e18d3e1c8203ac0750c9e23d400a870b0b4d01d647a87b300ea007446e826300ea4984370864f11ea07843558683056901d647a81e1045e01d4193872f0aca0a62117c8f503c229243708295053608bc3418266856b0a6c15a88dc817f02fc61c427190fe186a055d31d0535014e05585470c16014c13843d3895601941e943eb893a015a1ebc49700ad0f56149809287a7151c13843d1870a0d9a19ec01d06ae0d9a06ec0dd06790ec676b8ed1092a39821d3c0012351060e1c584210386060c925439d80ae1c3a1cbc42d072e10ec21c8ef2872f203c8b6438b80a6108a1c4cddf01290d6e350869f05050a7e174829e829316bc94840d386b60e245ae88f518321ee454780d3109a22540a48587180a0e8460b4389951e162c60d8381151e162c60d8e171d1d0dee1708c8886f3005c02b43779172015a1b1c7ab257d0d6e411835b04a22f9a1b0d0d7088a43d21adcc8305aa3132001c00308850d5600189088583000c1604349800616da0a5c003029505ce0018172814b000c052416f800605ba144c0030511019e0018066866f000c1cb432580061b9a186c0030d350b8e00185ec8363000c0d8412f800604ba170c003080d06be00181ae85a3000c34442cf80061b7a15dc0030d150ad60018376826b000c09a42b380060d52147c00312210a1e001882c8507000c2bb42818006237a111c003044509de001885684e3000c402426f80061972134c0031061099e00187ea84c7000c340423d8006154a117c0030edd088600187a280a7000c029421d800617f20f6c0030dc5079e001867e83bf000c33641c3800619920d9c0030bfd06ae00185b48323000c0d588fb0366014a0b8ca990cde2a5a071c20125b5015e0f38c01043a077c5e381ed0a1a06440b88a8b03860df45f1898f01c6015a0f3c1e703d908760f681910702000c47a81ed02e22f7417c84191161077e0ef81ec84330b4c3028f3924e907b64a68a8b0e921ccc4ac41e7870206420efc3730321070e0e18191070225320e1c3a50386077c84f803517c60eb460187171299077e72c921112a5070e4c7920d032205c469f856f0a1a2a2c4158bfd180600d42c48c0126da077447e91d91f062f5a0d3c5cd0a3506460c8906d02e2069c0768e58834f251c0c8cb5911ea05c45ff82e905aa2f8a0b8c191034e05c469f8c02834f05c40d381910f962ff20d3c1a70323064447a8972834f181c5ee8171059e0644366896711ea23f44788a2f006a2f5c37484bf25c906460c8903b26ce05c20d0c3df1366157a0b8cbe3176a0b8451788f512b505460a986a8812b097c00e809481b704840cd813e812b036c3f98151050602520a8c15101b61fcc74f82690129054606d87f30502025206dc7f301b60254143826f20d1036e3f98e971d7609c404ac3270959017e7ec805f08a239da02fc17101b63f3c1a1805f02a223d404a8fdb03423f5424a847b09220a3c26a8f151fa63f5c94e85e3149906867ec80951fb6043c78a849b09123f3c7e98f8502e310e47e8415191ea2ffc7d580951fb61b447ec405f80be39da06dc4451fb102567ec805f1cee368c2228fce80bf11447ec405180a20d8c547405186b62b82010ca670576298a001c0030042017c0b840038542000a010c3d700a208ec1e882190041017e5308002804300846dc832700a2358c02f82671ba5017e6b180030caa374c21c84510896370c66e8dcb1f0a368c8f590db1b8e375468180951b9d00866e983570006014411d83d303be079c1e88271004236dc18e831b06320a4c6dd8e2712461c5c171402186ae4ec4010805106ae08ec197829305c5008602883351a620d5c1ea87a10e921d140b58aac80073e240a88e0b07a61e94028823b00063ce40a881df03ce0f5c1e88dd31b6a353415f8dff17662ec41c483a71be21a6401a400380a20f4c1eb800301624ed41b08dd31b6a3edc6f840038042347c00140218042014411d83d113520682010c1a702a2000c02883d303be079c1ea83d71b76367c6748dc725c24f3415a82b31baa340c33c8633004219241868db701b60cd46dc81ed0386017c01a41ed87a60f4419282631ac6063437783ad27b5036e1e983d507a22f0c5e283a70752036a0d3c1a71ba5017e02f8d30834f014415f8e2283430f5c1e887e282a30cac028823b07ae0f446e9914d0431050608f8034827b3c2c22891aa823f047c7ed8f1f03423fd2095cca70281031e03d807d142d028e05184ab018e03fc8a0846e825312248ff411f823e067c0cd8f94823f3db40ce916280c301840cf819d1ed501861ce916080bf066c6dd404991ea) (ReplayFast.packedGroup 6 0x23d438041df80ae43220e7c0750351071603a90c8835306a415081c4838f05ac9d941c584da43420d4d0ed08a23ada0cec7770355063e1438d1c831b31d421f844b225905de47a8a97151635c4546412f8606041c09741658cea3002019c03f006500f601e803b1a79031e06381eb14e5057e1d78bbe82b723ec0e24153a1da0e9c02b4151800246aa09bd10f175a173c5d041339d06067c785412b841a0ada088c4550d51040e3c0860c81fb1f6c3f6819d093a04aa076c9b923e208f409b8243039e2332057c0d7020649a497a40ab8c96063204fca61011f011c0b24077815601dc86d8fc080ef02bc04f808f1e2601dc7e380030155023e24d808e81573ea40558a6101da3c4c7e48fc10932015a055c0ed1e263f247cd8fa91f9609e40558fc1093214cc17d40ab9f5203b47898fc901fa03b47898fa91f963f2402b848701563f1207ec3eb1f9902ae0558e7500ee3f1c7c2843d1f8503b60768fc11f9201dc7e380fd1f52015c23f8fc5069a3f0c05584311ce903f67e480ed1f823f3424b808e81db3f240768fc515aa3f34242808e81db01dc7e38f851f8610e47e540d188ea1aa203bcfcb097e01da057cfcd0156027e73a8403013d02ae6d18fc11f9602ac2208fc681573f2c7d480571b463f0405580af1e26120c24c8fc51f920f4c2178fc2815f23d42b240ab9f52015c6d18fc10d520d7c78984990f023f2204fc4471f81023e02b8fa880ef112c7e34075811e02ac03b80af16c601d4366809f1a5902be03a86cd013e342403b82eb1b29027e03a808f05aa366403b809f116e2d9a04fc0751b3201dc16f81f680ef1e34047407580ea29ac49d80ab011d01d603a808f1a02027a03ac08f00ea36c401a407580ea01dc04780af210a12fc04f821701da4e8c3078d6f0bae015c2f082c505ba1172052c58b177d027e04780af026101de54b80751476023c0578077013e184c22f409f947633f4047850d014a476416b8b8d1a6e483492483e7124e303406c809e814b023c0688d37013f2f7c0bb9249074a12fc51d81fb00ae02d407e87e10fea28a49cd40758326023c05788f50426007454b809f185e483403a8115039a039c2cf809500ae095c03e825903e24ef4177407591ea027c617808f249248340c98095267e0dc403a409f91ea2a5c04780af198d023e04783b911ea06a42b882cb003a14341b3809f070a4cc41298347022208544d683bf014a267c1cb82230f6d044604788f5056a00741b3809f070a098c3ff8d36813f023c00e836707720dd404f808f003a267c10a8d130831027e0478571013e148c31191eb02a1027e047801d11ea06a4286809f17f61edc064409f811e14341dc88f5035215c40888151013e04cc3db4151811e00741b383b906ea0e5a064c01d0369023e0478c5d198609cc28686e50d3e1a8406486c704a61fbc10c40c98192023c17488b318ba14343728057096a1154661827302a20acc078815324ce096c1fd800f23bd054e0789313012a054a0a8c50d0dca1a7c25a8455006a05449898219012a1cec33381539a720fbc7aa4151a2e209143be87590ef623cc1e7902d1a520a92064c08f18ba09cc28680c8811f054c4998c5d02a2330c139850d0dca056c39a808b0bbe154412980f101ea023c986833682b731740a8850d0dca054c4998cc304e62b5c372883d0d0e177a0a9c52506f10546445815110520b9c3e84151947a0b9c5f841398c9e0cfa064c35b0bcd02be12f80ab803a0dfc1b3407584d2063c12a405b849a0a6a02cc20704022a22028c07506ae4874640805111ea0d5c19e831d02be0cbc055405180a21b9402d865f067a0d5c02c8293049e0a6c03a88f5002a115432785e904d6239c39b8da3164e02bc1ab833d05364acc47a898108ad02be22a85e911ce178c710405b867a0d5c02c829b11ea0bfc4a7835700b20c1402886e5067a0d5c149829b03ae01d447a845511ce193c2ee85b9066224b4183405980ea0cf447a801508aa0d5c18d832b0cae08d40af857d02a24e3c39e87390e6e033c02c889f00b602bc09c84ee80b301d447a833d046a0164064815303ce084468e415380b2195c028845500ea0a0419581c70bc634720a8c3570636195c195805106a2071c11086e480a3054c0a8928d00a1054647a80150e221c941c6405182a61ae435f833d00ea14343cb879d11ea005422a835703be01440a881f5071a239c95988970cae1bac14d8cd502b6197c0bd405182a61afc19e80750f2e0d5c90e8455089a014432b823527ae10b20fac35700ea07d20efc32f0841054e0ef815288430c7448a844c83bf1aec35c86bd00ea0d5c90e82110bc61dcc37584211bda32020a9c6bb0d720cf403a8357243a23d400a815305ee0544640415380ea1c9405941518c4a1c44288407591ea005426680750c6620ca03ac4cd11ea00541ab80750c561c8203ac4cd11ea00541ab87750e921cd4399879503be01d419e87370e3a054422685fb08ee07940ee81c502a603fa0a8c4cd03be01d419e889f065608d40a885b31219054622a801b27c2054430b41df86ae0cf426688f5002a0cbc14984d30d7e092c0ef85430bf5134e441829a899b0d5c3d3424d94c20e5a0afc24d02bd13261e692a4898b131429585371ddd131673c85291cf9108621284211336006c29e823d1b21130e03a8920896b)) (q (ReplayFast.packedGroup 6 0x324c35a86730996187a0f2c0571ae631dc0f28c9f1fee07c20f2c36504ca07941638bb904764c4c649416582ca2d620ffc2ed0962434a0fec1ef000107ee3d981a88113022454541ef8da204da0afcbf102be0f6c0a4c6b508b100160028f9680c301841884137952e35942c5871d186904be7018c0081bb0e5c02980dc816b07ec05a812e8203040422a81010292141c09b41498e3a381c908810183fa04041e18149161616f40f78b06829307f408085d50b7e05245d441fd82020e6c58185d51749052608083c3029207be52b858d0aea08d20a4c1010baa0f0c2c682270aea2a02080c1ef16c605242d785f50b5e08e42e885bf020207f451080b509b207fc5b3858b14ed07fe5c28ba314ee01e40ff835712020d620fec2390b7e2d84121847d14f21c542b98b6682032d840808b8508fa2382080cb610202288405a84d925a2183453b81d903ba13a403c92931736114c34e80d9098e1f7c43292f524ca2ee2080c1fd16c211f41218a0f14f2136405a92d10c1a07640ee84e9252629d4229869d01b21054252886d0fce0404932866084871c5449d42398e2e27045b341ef8b9607ba11acb0508fa2c1a113cba908fa2e9a111ce57050a09e474a4217842e242c00e8367064e007447a86a9064601d446288612195085e10a928f117e4a4400e8c2501da0f42044cbff145e2ed40448c00834713740d140a1842e0282055c4890155088610b87a884331ec41ee41e586ca0a7a0cac1e503290436086801c807f00fc2374217805213fa013c02707bd00e6201803880d301a40d5420b80521bda0d1c0b5034505ce37e8172840f236c271420187da28f20fac96d1ca507ce53e866f14fd07c638786631309074e6d7937c82a713ec0d440df94c20a8493d8057053607ca033c65108121c740e98a611b46015c033920d05362adc41040678ca2074c8e5800f0812054c6d1805700ce1ecc47a80df08b62612033c5e12522019a0e9c1530ca2472c00780ff14c210246d181f103a6019c14d41f182a619448e5800f14c210342048da300ae07c43d981f38b6205b453941f181fe074e47a80eb17ba1c5416786390825058e328840906ba20aa0abc4b70129054e02b81a91b460f1a029c4ab00a603fa097c69306c500960128a42802f010494b8016821b0434113812e802f032c00b88f5021e055c0b18ad523d6054c3108cb9074213520b1c10f002e0ae4087805702c6043c947872682af005c0ab4163a11e44b20abc10f18b223d40ab8ad502a64a3c64a4157821e0fca00bd3990196043c1f9801d019602041149399021e04340b1828d020e12846d788f504be07c40ab8cb90c5614b49de897f0572015c27f8c7b0982200c43880170262162c0e990051c0507c60659399021e143415c4163810210ac1498473077e055c25c81631b2d074e84090a90a5e466a0e6c53700ed044647a8110834f045c55987ce834b3ef41cb40fb81f6153a027c32900ea013c021829a82ff13fc2c0899c82ef015c756417197262b2c1b28c78816330d466f8bf10162353a0acc8f50162105a06ac02901aa01d41be80fb805201d407d838119bd03ee01489890b1202866958a96805302c438b850d00ea00a407d8115190202c410a8c6d049609249528171046e02840ac924682e331b4125821508aa092411c8c0b08b61edc1cb40a98c7202a207dc9b101630b540bb813100ea03ec05888f50a1a31b42c581770496092426482150472302c22d939900ae380c0bf40fb82ee04c403a850d099231b40bb80b10052351411b824b049223d40ac8def01f5056622d82a10b2902c60bb850d18da01d401484c911ea02c411b817105aa32048a2841d00ad02c616a80b0822b36bc90640b182ee2a6c08a80b103ea2a64395850d254a0a7403a8c6d049208ec0748029126e32040ac82e11aed05665448a9b006a23e40fc841b1096213c42388350fee20ec0ac834107222a440e98a87034a2ba42e985c1152a2a3c1548a92822b03a428680750052073408a8c89022e32045448215006a12fc0d38a9482ef01d42868c6d04964a9449b81f302ee0abc2ef417783e22a6c0bb81f30ada2a5403a850d254a0a74636824b049203a449b8dd106060dec01a8201107e2a1c15685de83e701d49c081f1151205dc54a820b11ea2a5c54d850d18da092495280e9099224dc15e80d30b8a015c20e9079110a224c1618a87055615ac1038083253a134418b828f03e5081e54d8a8900ae107454a85c511ea2a5c1059079110a224c1618a871112225426d87ab06f623e42f98af125763c2c8b191a715261d2c3c7839325921b5c6be843d232905de03a938103e20de49088401074200d447c8176840323d426a41f18e3a0af40f841f78d26207a0fac50d00ea00a454281f517a208041ab8e1703ed08062868075005223d45e78a85254a31b42648201046e37bc0878587179a13ac02b869d05420bc2100c50d00ea00a40fa8bd10e2e24dc2868075005231b4952824b03ea2f441009381178a2a145e9863f05360ab4197832b17860ea43c94201870201d20fbc575179507d628680750052162c54241f18b02034a06ac50d01a9037628f845101b9072600e8081070d05f602b8984828b0dfc109817d0392097c3f983711b620b540a2825483930df447a80750b3e29ac19081c883d71a7434782e283cf) (ReplayFast.packedGroup 6 0x436c0c283968047008c243849d136e3c0a011c13d02a212242288efe80374a4410a801f012a0c8c01183270652436c02a84eb00561e1400d815d079500ae04a8091003e0c8c1948373064e00ac095821509d61bfc02a929101321de407740998a7a008c47a89770d9602646c893590be102662cc859b0a2e06ac1f08172812304d4015c2150c1e062486d87330256025408a84eb003e23d41cb82bb12de014c015853d047a155404c8d910a7e05bc0ca81a10646336a015c39712de1cc4399807301ee168c40d821d03c60c9c38e871706520c8c66d80550c8a127c71285f1123e1d8c04880b70055062610a860f21b6062400f83968313025410a84eb003e0616662838a82ff16045454135822a025400f82170646052a095c095042a007c6054095825601d400f898509d60efc04a813500e604ac0848215022a23d40bf92a3018603044308703035e18041fa90ca82ff13ac00f933f1146109209dd259038504d6095801f06cd04ae095801f12560a6427583bf072d04ae275801f064e0a541df9399072d013e93d804e8153097c0e740a7a4fe08cc8d4404f835201d4053804f051606d2027c1a9026a00d4095917d00e644a48bd80a9009e04dc09d802902fe07e4337815e82ff04ec027812b155e45f209dc04f015205fc09d81a900ea04ac8be8073053601c409a8035225245ec3a28cdf030a4834443404f835205fc02780a700ea04ac8be80730536018c47a8086830b28f40d681a300ad02a60d48075025645f4039829b014e143437483f300c6143433580a90d5105fe0d4812b22fa01cc286817f0dd21bec050417f82fe04ac8be807307e105fe8bd812b22fa01cc894903d1fbe09844048839035201d412f817f07b20614095917d00e63c9a0c2c6fb06dd05fe0d4812b22fa01cc89480a702fe1bec110417f83ba01cc03a850d0496091c8ec8c810d0e385c3cc83f2826b04ac8be80732252014422a812b0d5245f2053d075035201d4286917b025645f40398299014e426416982bf026a23d409b83f30cde243c5df41358352029c28682d3025645f403990850449029e0d48075025645f40398293053214341e686e9014d04ae34881a922f61bac0f7412791ea00a44d141139bde1b3a087c525124a01d2085c4450da5041647a812f0b16040e20e8a8a810b10e487040498cde04ba016cf3d1eee1b447bc402b80be1e2c625401f803a00ac1c084f3003a00ac0398381003d00ae0158049005a007e00f8d6e809300ac279402d803a0204041810b02260f342dd802d0f06062c0ce804906360d2c1864049822616ec22a801d0106042c39183490f060f34040818b11de34fc3c0864f23be00ac594810f1d3200441a78048805700ac150871d003a020448684eb08522952015c71d005223d4128817e803f0a84392871d003e49041ff802b12ee040c08788f50c6a268404281368057007c1ff92410e3a0a84093801f07fe1c74392924105420074040808304be043c01584eb08b62f24315847d08da040c48587c28207490402b890b061100ae01180ff095600ac3e48188805714940ea85ef0a9a0ddc45c832f063d007e3888725003a0204041810f0216044c191831906560cb45948161005604ac0c284cf0bc614f407f83fd003e09c43358b2705820e5436a82f6803f1c4400e832316521c941fe832b02c2020c0858113020a007c4ae82f708d21852015c3230656058400e8b2906321c44392802b0a7a040c90684eb077e04140f282f6820b0c8c00e8b290e3a1c9431582890599040e015853d06460cac0b0801d16520c64388871d0e4a040c315866b05123472081c161003a2ca404082f70206097416a81e48207058400e81d7125a17bc23280fe80570c8c1958161003a2ca419683190e221c9415080810106042c089802b23f2093c17b854d020604d2015c32b06461c7429282a1003a097c08788f5005648342308199020a18d44d080858cde02c2015c3230656058400e8b29065a0e94388871d0e4a1494150825f021e118407f83fd0056007c45c8d8f05aa0662015c0ff003a0204041808508ce4cb4015408581fe12ac08788f503aa04dc01a86411dee015c4d080850cde30e20f2c01d1652020404183c5089e0e8c3b0828f055a0ac419c844c831f07940c74145854a1bcc34290ad03ca05141cf41e5854a0e7c0f281e903ce0e7a0f4c6f3073e0a940cb81e5895616520cbcccb0ed5063e152839f11ba3ef41fd4145868a12ac1fd407782d201da081c5ab0a26065a01ec03d1f39012664080770092110a062c24b262501ce062807303d201cc062833b2571031606280730d520e044c540c58d52390c06240ef998a09bc14a40c58f66040c3544073828a1ecc0628073200a01d495c82b880e71aa406280ef00e618320abc1ed27b903be0a287b2818b01d40a280c503f503264538492818b12fc064814510561d0c35e8327097e005432880ef0d3e0314141818e818b194413587bd018903be1038743097e03bc0ab414583ca007447a8117044e0512103c20711ea16a20a2c327028a0f3425f83570d2233bc04a813700ea29ac5ab86c116a1089e00e8cc51a260f349de8979064a377c10a841883cb2b5400e80750e1d034e4d78a8b03ca0e0406941e59c2e171a069c65b0b062e4402b801d151635cc63b81e5149623d44d680d3193e))) (q (q (ReplayFast.packedGroup 6 0x16c7354077815205a417e405b9f1a3dcc02d84391ef9016e1a18051801a06a2014c01f0d51009e375801f8052007c01388f5002a01cc0f084e91315009e039880127be01cc01486bd004e12f407988f507764f7c028801f00521af401384e91c4204e2028c0290d7a009c25e80f3103a23d40398749127e1cd412e83bb091500a6014801f803e009c6d183f28053007c01388f500e6368c2ca864f00b603fc90685650c6201440138a5500ae01cc2ca88f507da230c1ed87c50f0e00a4355405b9b46009c52a805711ea065c6d1802700e6165400a80ff241a1594946863104ea0fb43a28a3d00521c8200fc02700e6016c00f406b82f237242248ae28053236404588e4804f23d4039848b00e6009c1a986bd005203e439f88c102ad00a65938028804f23d400a80270cd62c9c1df861b0d7a1a1c15993dc805301cc47a801505320194213862b0e42108c7fb8ad70e4615a2013c073083d005e25f8162801b00a40e988f5026e00240068399022e03dc013801700e6072411b822f134e0e040538d61100619bc43891a920fe11e415380ad214d005e0068017004f23d409b84e10996105c71e8c22802f0884004800d00d6005c1f9802711ea04dc004811702d6368c6e64027a27e10e4898401784e623d409b8009001a0e6408b80810106005c6f7818d079a017493881a708e608b40134017801200341cc81170102005c1a984291901005e11088f5001a005a035c22111ea00240068117009e100c1f9806b002f38f400b406b877e0cbc0b040178b0e105a006c00d0012005c0358075080e0efc075850d23ae29340da406b801a074c11088f5026e143400484bb07e61f1c6118ad5099638d402789aa802f00240068d7f1856074c47a813700ea083422a80570b760d5408d812708221a4c1df8436801b074c139822111ea04dc03a800901060204083801708aa015c2dd80c1001a049c26b810d0d2644548d4866f01620e041d98def07e6082c6c78bc5066a420200bc0750102020c286800911ea033404e80170dea4ef421283f2802f23d409b805709ae074c13980750102051c2e181fd002e0024041803503f237bc1d3866f02be0ecc085401780120d5c03981c9002e414202ac781031d00ae004928e8047002415c402182da2a2a00dc053072d002600d87170e46002200fc07306cd002600480b2803723d409b8023003600840e9800911fe2cd403a801f097e23d43549369005601545c48abb00fa3af202ac0750f720f8c426889519d62eb421981f480572cd40b88b9318f219cc05e4023803601d4010803500462da454d802b17e6084c9bd936a80572a6c25f83650792172c60140238046006c03a8021006a12fc454888f10a22b0c444889500562d5c5f18035097e22a4444889511ea04dc3498cea805723d409b80750012007c25f821326f60ed41f48073064e2f74703869304461b62011c01b00ea008401a84bf1152223c4288ac31112225444288930b9a23d409b802307561d3c92b402391ea04dc25f8b5517aa084c9bd82d517c208645d8401ba6ce002400d815911ea161c050401b803623d409b401b8012008401588ff00462cd45f688f50d52006c00f84bf0f720f8c4268895029a1b62015c021004600ac02a8009166a12fc03580771806172c3fc83c90d6a24140eb8bc080ef12fc0108009166a008c015805500d6161c534406b806a17341d681f480ab23d40e88009166a12fc35483c10c12222444a86d90036007c0a6402b804201542c3802a80ab23d42c38af68057002425f88f511f22994577862f1579008e47a800926d2161c0814021801223d4015802100461154081936910c20e042c4812e80470084039801b003e129a010c02308aa00ac004801f11ea48742dd806b0042030c0608055012201dc050890321e501de011921d08aa16ec01080c30182024400f802b00d6015400d8009012a206448288e900ee17240c8830e812b030406184550b76007c19c82770c4e207a048c8f5026e115401580090206218404882f517ba4d4434983688123024448240558182030c08488f5026e11540de81b10672241402a810301231a4c474405588aa16ec00d801f11ea01dc050805480ef007c40f4021803e00ac01184550b7601ac47a8137243a083400484bf1912052c66280e901ca039c07583a502b623ec2d78021024e02840fb8056804301dc048811d0041024674e8a89176608145f940778d2e2ff2035c2911261015686b84471d79008e90e84550036007c47a81370046044402a812700ae1a4c6684055822223d409b84550036002425f90c121724da402a806b12a22f8a035c693092e0f245f9405588aa04448608103003e3ab485b81bb00ed00ae12f80750036007c3874023841a002400f896480432fb40108203152900860a489951ca5006e469801b00e600249cc83230652436c66c8723029e041408f80208037007c530829b0012234c0c38e068013007c27580950256006c02a8189013202440158a6106ce002441b89b9052201ac12e86210c561024144847d0a763634011406b801e01ac08c840a813300ac00d81891c2e015404a811509d6007c1b38397077e0d4c14b822901ba32040a2409194c2006c27583bf0875015600d84eb003e25344698e1702760e5a015c8f51c861aa200dc01f012a0854275801b2522) (ReplayFast.packedGroup 6 0x16e04c8bc080ab12b44c2404b843e15ec6088717181d011e3d78a9a806f00dc530804b008e0a54013817d1aae01f2025c047006e009c02d80011f0a03d44c24037808e0e74013804700b600dc00f800100aa012c00d89a08097009c02983290096028c1cb405580b600040138047034a0a52023c01f00aa017402d807d1fee1aec6ed80f50546011c94e93ab0e32029c6eb80b10002252202dc01f01ea43d202ac09b00ed00de02d801f006e24ac253403780b624ac01b8001004e016c0d28298806f016c02b80de802f016c14d400b83361fb43ed800b027d003e3da9144800f005c007803721720634814912d00aa44bc2ca806501260a4c7de83bf224e128c00380ad05e1001e33d8279000e4f0202ac18d00ae022c02a8028806f004400740178542003e0818ecb002e3b5c56a92b900ce39840078ecf090e1514769400f8ca21a140074017802e3a240818a611d95005e11485b102063b2c00b93991cc1005e76a864b002e3b4401b8ea71006202c40391cd0fb6226c08381031d96005c0828ed0820f1bc476741059f0a10e4766401782ee040c76580171dae12fc23d83b101ba3b3a081c4451da900be09b84e5005d03fe03283f281fb2a2c4a9858b0e3a31f206fc0df0e1d03ee2e69243110a224c3d6874f0ee103e672781f281ef007c04d40f5803e0be2079c01f24e9039600f81428027072c009403f807e2312063c029003e1154079802509aa014404f8057009e031c2c280e481e701cc07980e7003e01443a48733164e0fcc3288715081103ce00f80750049039e1498011053100fe0048285000500f6222800105f500ce019803f0079034622a809e80a701cc02982f901a2014c04f81c1251a039a068c3bd013d014e9cc80d10e1d00960128052802f009400b408f804a023a077c0251bc903ae0128ccc81d300942b240e7804a03ea044c02501110396012820081bb009416d40d3804a2632068c0250365028e01280a2819f009498e40cd804a0d0a04bc025012d032e0128996818f009423540c5804a2362061c025018d0306012854e802b00542ef40bd804a0bca05cc02519bd02de0128f608167005427340b1802a3822056c025149102a60128812814f0094665409f804a032a04ec025147d02360128a10810f009451e4069804a289a022c0251481010e0128a448083009427a402f804a28ba00ac025002900ae8d1827f1e05009647a802f00561352007c01f0d4d003638e800d12fe3712006c07d010e003c006808d1302332c008809d004a183c0208045046e0fe470b8476808312bc2ce80690c6e099c0f591d90899009604e8087008e0104021800f001a2604046860b004a07fc0698b2d12c218d2012c60b03b6076402b8025095618e445c80730e91009667180151fce4f84012871b018a06dc4ae409d801a13d2043c00d010e018c0468011008b25fc1494011802200344088045010e019404f8a5480230114006808700ca004432c83f280230034408805b00224cac006881100b602e42a74083964e0a4a02fc00300120a84041875100be027437c800305421f5c05391190e8a05ac13e8261101220e41b684390666451c05482a107aa430a054c64f1b1e19ac06780f4814f1114001409d80060a8404e4083800600241508083013b01cc3eb408380be002415080030106048c4ba809d0ea2191c13e81c6813b002415087cd0005020e222914a8013000c0418ed900123b9c0398a610ca24ae4764827b1d161034292864700be071c2a081231dc10026001864301063b640048e63014e3abc36880a91d163184403889b02520272054c08314c23b62041c4031c49002605380091dce3abc0418ee300ae02a476c848100363b72054c083235e3b8a041c0091dce3abc05380831db2015c242809d9dba3e141b540839d5e00241eb8ee680130024039801f0106000c14d859e8013029c054809d00123b7424088bd1db1002602580a70012379a054c08b1dcd020e05384c301063b9c00181ef1d5d029e0c08ede813b015c7574099803e23d400a85150dc9025694e81f081230e043a4805d803e4e3a029c82b02a5014600484fa804714941fb400d80461c9c00680090a0a1842011c051081e0036006802280a300ac01781bf00a24df401584d709c2219a028c00d217e112c017c00900a1000e001912100e645940298099000644840399165005e0a84772809d1f0a257a029c0951ed6014c16d80a91ed5014e001912100e64594017c00103bd000e0ef8053005e453c04e849b00063daa029c02f229e02740ef80911ed60174241915b00a61f1202ec0a700c2017a017ca6100ba4594053805f05423b940b3802f06ae40d413d865521b62d3c8f5916110163dac29a80fc80bb017486d9160814f0cbc0e280a7071d026604c914e8153453c001809c814f0d5c00e8095065e0a4c031931c813b0274150843522bd02760c0915e802f007c00b40998936077a04ac00d2191017602e8ad51ed5017600f8067090e01748ad40038806432402b8091092e000c8b04091a2ca022e00f808380120342001c0031c49020680a8439203501f600f86e480ef03fc013405b804e016c53088f5011d016e00f86e512fa2a9a027cf8d088a3dcc5308f2b009e3c6c03b8f73009e3c6c02d852519b101de0918f8b00ee39ac2288f8c80ef21647b9405b80ee)) (q (ReplayFast.packedGroup 6 0xc03a8323002e192c002800f000208a44e28329000e00ec09091fd10161fb4004809f004a064c09286708013005c3258007007647f440587ed001e000411489c5024200fc4df80db0b021efa003c001138500160218003800608a4000829a80070014001838106fa01cc00b800d005d0016039804500070ca4001838100020014003801906460024068800b002a008c12f8001080a00f4020801b095601aa011c25f02fe0bea00cc0070002000c77980671d61001e2238006802b000400181b48017125c3b68a8b0b1632d2003c00700060df40b4845100b64352002c25f045200040018033169e202c42d864b00e60c8c0058009002a006429b803908c6111400240198002158a00ac25f0002192c0078e791d7e3994090882f03361efc75280ab0a6a1314775821b1de1002e223832304be08a4000800300662d3c405837d00e6001c0b4805d00b600bc016800b2185001e0018fe500ce3eb2001c32900e6097c00780010452001c0018f0d1d8e3a0c3238019235e0c8c02f8f0b0266005200cc0190007001c000864b00463a040148053235e000c06e80271e1100a600780011d8a048475d864b1cda0c8c001810f0f7d008e12f864b000e0004007802900a646bc00480dd004e3b0c73f809f25b2064c0114029864600a2003d399000e00661918073002e0df40a085450095001e12f80310456202c3f6837d00e60c8c0148003000e15140258031001e3ec485a80191e8d001e03080068053019c86d817a804f097c03688071136003c000876d23ce39ec760819f002900660b480da802b14d41fb400f802a0c5400740158452000418a829a80270004114812c801f000411485b10085001e0bd814100ce004a000c00124f608c4021800f0f96001a007c00f12fe000404b807f14a9003e11880430002039c03180ce800f0004067804701fd000600080070462010c02e837d051a25fc039807f002a01040429313017e1a4c032400d8b160132000c0a701d6001c118804306fa0a34039800100f20034286803700a1003603c8acf130e0162003c027046208a400c8085005203a40388043241a0174006804f0092075c64080bf0056001c0c782f10d260f4c007404980ba00a4028808900ca0124045404f80ba044c03e80791b7d00ae0cc802a801b0034027402b846201c4003802b05f5013e70b804301060fca00cc047018e006402e81131b9a05ac027404580ae005a021c075010a01bc02a403589ca038a00fc01f011a05d40218035076a448a021cbb31506011404280430b16314a021c043008b0f6402e806f176a1a4c0444035806a02145e040438e2e2f0201ac045006a2eec107801f011a4db48864035806a2ec4022805d00d2010c05a8c4480d30eac07d8068808b007c3e5808c803f097c02e808d003e01ec043401f80ea011400f808d07122952046c01d00ea2dbc00f870e8117435424d8f468113014400b405580aa005a043c673003a01d475d406f810a00a2027ca8b005f01740178a95010a00a454d8693002e016c3e58074805f181c027806f0112181c0638087005e2a6a037c08d009e082454186b505ca13e4037408980b6035490e408788aa013e303808d09be0fb404f8047009d0016002873080ef0b9435a882500ee22d2042c71709e501fe026858b00b5000602b80008097043c0254001800206a203ecc8103ae014203cc01f091d01de11d80e680df115454d402f8d26005a000c001005d0126000804880cf00040f740658002022202ec001026d016e00080a080b30004069405580022182028c0010181013600080b88097000405b404180020102023c00100a100862a58021003f000400f801700e6368c6948a610b620a6c66c8849020205b4878871d01f1007e32a8c6b004a007c7a28491035212147a08f850919007e348801e804b000402680250816484404f40278452023a00fc017093a125481f90f103523e1421c90dc8033000401240179a0a005687a8361019a0212000c02700ba03940d586bd0d721aec00b80750032000400f80bd1d7a3ad472f8ebb0912059400a81f0803303dc00b80470032009c03a801f00a9011e238805d05a100ae0e68006804f005c00e4001802e007401380f7008e0004029924900ed0006023802b00a6130c9cc84b5002e0c9c1c283971c4a012c27484b30956016400088c900de19ac59383b71b1206c45504001802e007c70380010191016618a80468097005c1c2807700960c4c18080e1042245040aa928d01da060a025c8cd119d00ae261802b09d22f72015c0472732130c00b80c315160c9c1cb849f12720efc2c084a91b023bca000c5af01760004025847f0055012e11f827f231100060008497090a2692023c367002f03cc00b4037837203ba00bc091026201f435d8ff701ea0a8c07a8ff7002e00dc04e8c1100ca2a6a01bcff700fa02cc04a401794c2005c01b808d0702162c04340378ece3fdc02d802714c2032c00b835701ea01f435784bf006e1f2c02c804b00ce2a24023821f07ca10f4281406786ae032c025805900f215d4057821f17d22fac07e847d00fe2f9a025cbe5151a01e40254065804e3fdc02d80cb01ea12fc01b80e30fbe219421c8ea880b703d40138ff7097e016c0328a61002e0d5c5db80691506036403c821f17660e0c052406581ea01f435d8ff70545) (q (ReplayFast.packedGroup 3 0xdf41938075002d000e383920d0003000403a800306ce0c9c05e800480070074000c00100060e0403f400180060c9c0004003800e00246b7807f000600440108e5080131c7470b8240800f001c38e80091c2e0034009929d05b10026073805d0016002414d806300290026008830a800f039c11d8c81001e017400580c509ca01dc06b87e5059200d454c4001801211142288001000e03340024017817a00740024013802600441cb40018002020200ac2bd07f1004e0008826801f075c00f400d81e2007a005c2bd01510026000901a800f0004809400580023a1a001d00f0003000c1148073000216c400240038026) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29469 : (runProg 6 (evenMask 217) (s29469,get4 s29469 0) p29469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h100 h102 h108 h116 h122 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z7180,(R u1 Z3 1)⟩,⟨(R u15 Z763 15),Z4714,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6484 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z173,Z3756,Z7381,Z173⟩,⟨Z987,(R Z4936 u76 76),Z987,Z987⟩,⟨Z1930,Z5735,Z1930,Z1930⟩,⟨(R u113 Z2727 113),(R Z6745 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z377,(R (R Z4088 u76 76) u102 102),Z7590,Z377⟩,⟨(R u90 Z1262 90),(R Z5064 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2090,Z6042,Z2090,Z2090⟩,⟨(R u113 Z2955 113),(R Z6860 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4368,(R Z7756 u116 116),(R u79 Z646 79)⟩,⟨(R u90 Z1435 90),(R Z5259 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6246,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u122 Z3220 122),Z7009,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,Z7218,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4777,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1812 u100 100),(R (R Z5404 u22 22) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2525 113),Z6556,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R Z7458 u116 116),(R u65 Z226 65)⟩,⟨Z1038,(R Z4963 u76 76),Z1038,Z1038⟩,⟨Z1948,(R Z5800 u102 102),Z1948,Z1948⟩,⟨Z2790,Z6777,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z414 1),Z4158,(R Z7640 u116 116),(R u1 Z414 1)⟩,⟨(R u90 Z1326 90),(R (R Z5085 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2134,(R Z6092 u116 116),Z2134,Z2134⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6901,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨Z691,(R Z4518 u102 102),Z7813,Z691⟩,⟨Z1497,Z5294,Z1497,Z1497⟩,⟨Z2338,(R Z6296 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3259 127),Z7049,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3598,(R Z7254 u116 116),(R u65 Z62 65)⟩,⟨Z935,(R Z4804 u102 102),Z935,Z935⟩,⟨(R u36 Z1830 36),Z5460,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2541,(R Z6618 u116 116),Z2541,Z2541⟩⟩,⟨⟨Z275,Z3881,(R Z7510 u88 88),Z275⟩,⟨Z1135,(R Z5011 u76 76),Z1135,Z1135⟩,⟨(R u36 Z2031 36),Z5865,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2846 127),Z6810,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z481,(R (R Z4254 u22 22) u86 86),Z7671,Z481⟩,⟨Z1366,Z5177,Z1366,Z1366⟩,⟨(R u122 Z2170 122),Z6132,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3068,(R Z6951 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z717,(R Z4608 u102 102),Z717,Z717⟩,⟨Z1542,(R (R Z5326 u22 22) u86 86),Z1542,Z1542⟩,⟨Z2358,(R Z6364 u88 88),Z2358,Z2358⟩,⟨Z3320,Z7108,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R Z7307 u88 88),(R u65 Z116 65)⟩,⟨Z971,(R Z4916 u76 76),Z971,Z971⟩,⟨Z1896,Z5648,Z1896,Z1896⟩,⟨(R u49 Z2610 49),Z6719,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4036,(R Z7537 u88 88),(R u15 Z318 15)⟩,⟨Z1190,(R Z5040 u76 76),Z1190,Z1190⟩,⟨(R u36 Z2047 36),Z5982,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2888,Z6833,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4296 u22 22) u86 86),(R Z7727 u116 116),(R u79 Z556 79)⟩,⟨Z1403,(R (R Z5203 u22 22) u86 86),Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6174,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),Z6982,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4656,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1629,(R (R Z5361 u22 22) u86 86),Z1629,Z1629⟩,⟨Z2386,Z6414,Z2386,Z2386⟩,⟨Z3393,Z7131,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R Z7188 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4724,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5392 u22 22) u86 86),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2478,Z6506,Z2478,Z2478⟩⟩,⟨⟨(R Z190 u100 100),Z3761,(R Z7404 u88 88),(R Z190 u100 100)⟩,⟨Z995,(R (R (R Z4941 u22 22) u76 76) u86 86),Z995,Z995⟩,⟨Z1934,Z5742,Z1934,Z1934⟩,⟨(R u113 Z2738 113),Z6752,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z383,(R Z4100 u76 76),Z7597,Z383⟩,⟨(R u90 Z1268 90),Z5069,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2108,Z6058,Z2108,Z2108⟩,⟨(R u122 Z2994 122),(R Z6878 u116 116),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4454,(R Z7766 u116 116),(R u79 Z657 79)⟩,⟨Z1452,Z5264,Z1452,Z1452⟩,⟨(R u44 Z2261 44),Z6256,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3227 u128 128),Z7014,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,Z7228,(R u65 Z32 65)⟩,⟨Z864,(R (R Z4786 u22 22) u86 86),Z864,Z864⟩,⟨Z1817,(R (R Z5409 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u113 Z2529 113),Z6564,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,Z7472,(R u65 Z237 65)⟩,⟨(R Z1048 u22 22),(R Z4987 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2002,(R Z5807 u102 102),Z2002,Z2002⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6790 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z434 65),Z4172,Z7645,(R u65 Z434 65)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5116,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R u44 Z2138 44),Z6106,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3018,Z6909,Z3018,Z3018⟩⟩,⟨⟨Z697,Z4534,(R Z7830 u116 116),Z697⟩,⟨Z1504,Z5306,Z1504,Z1504⟩,⟨Z2344,Z6310,Z2344,Z2344⟩,⟨(R u63 Z3265 63),(R Z7083 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,Z7268,(R u65 Z66 65)⟩,⟨Z949,Z4855,Z949,Z949⟩,⟨(R u36 Z1834 36),Z5484,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2547 49),Z6638,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3886,(R (R Z7519 u88 88) u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1154,(R (R Z5024 u76 76) u102 102),Z1154,Z1154⟩,⟨(R u36 Z2035 36),Z5895,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2852 127),Z6818,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4268 u22 22) u86 86),Z7689,(R Z485 u26 26)⟩,⟨Z1376,Z5186,Z1376,Z1376⟩,⟨(R u122 Z2181 122),Z6140,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z6957 u88 88),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z721,(R Z4618 u102 102),Z721,Z721⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5345 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2362,(R Z6372 u88 88),Z2362,Z2362⟩,⟨Z3325,Z7114,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R (R Z7317 u88 88) u116 116),(R u65 Z127 65)⟩,⟨Z975,(R Z4920 u76 76),Z975,Z975⟩,⟨Z1913,Z5661,Z1913,Z1913⟩,⟨(R u113 Z2635 113),Z6723,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4052 u76 76),(R Z7544 u88 88),(R u79 Z334 79)⟩,⟨Z1200,(R Z5047 u76 76),Z1200,Z1200⟩,⟨Z2064,Z5994,Z2064,Z2064⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z6839,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4303 u22 22) u86 86),Z7734,(R u44 Z580 44)⟩,⟨Z1413,(R (R Z5207 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u44 Z2245 44),Z6190,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3186,Z6986,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z750 79),Z4676,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1653 u88 88),(R (R Z5367 u22 22) u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2395 u102 102),Z6422,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3412,Z7150,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7204 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1763 u102 102),(R (R Z5396 u22 22) u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2504 u128 128),Z6536,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z194,Z3765,Z7427,Z194⟩,⟨(R Z1017 u88 88),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1938,Z5752,Z1938,Z1938⟩,⟨Z2753,Z6760,Z2753,Z2753⟩⟩,⟨⟨Z394,(R Z4110 u76 76),Z7612,Z394⟩,⟨(R u90 Z1316 90),(R (R Z5076 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2115,Z6066,Z2115,Z2115⟩,⟨(R u122 (R u90 Z3001 90) 122),(R Z6887 u88 88),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨Z669,Z4466,Z7780,Z669⟩,⟨Z1471,(R Z5278 u102 102),Z1471,Z1471⟩,⟨Z2316,Z6270,Z2316,Z2316⟩,⟨(R u63 Z3241 63),(R Z7024 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,Z7240,(R u1 Z38 1)⟩,⟨(R Z888 u26 26),(R (R Z4791 u22 22) u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1822 36),(R (R Z5413 u22 22) u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2533 113),Z6580,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z247,Z3861,(R Z7491 u88 88),Z247⟩,⟨Z1069,(R Z4991 u76 76),Z1069,Z1069⟩,⟨Z2009,(R Z5812 u102 102),Z2009,Z2009⟩,⟨(R u63 Z2811 63),(R Z6796 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4190 u22 22) u86 86),Z7653,(R u65 Z447 65)⟩,⟨(R u90 Z1335 90),(R Z5139 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2145,(R Z6114 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3049 127),Z6921,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z706,Z4548,Z706,Z706⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5315 u22 22) u86 86),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2349,Z6328,Z2349,Z2349⟩,⟨(R u63 Z3269 63),(R (R Z7092 u88 88) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,Z7276,(R u65 Z70 65)⟩,⟨Z960,Z4879,Z960,Z960⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5504,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2573 113),(R Z6662 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z300,(R (R Z3988 u22 22) u86 86),(R Z7524 u88 88),Z300⟩,⟨(R Z1176 u88 88),(R (R Z5028 u76 76) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2039,Z5956,Z2039,Z2039⟩,⟨Z2872,Z6822,Z2872,Z2872⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4280 u22 22) u86 86) u102 102),Z7695,(R Z507 u76 76)⟩,⟨Z1390,(R (R Z5193 u22 22) u86 86),Z1390,Z1390⟩,⟨(R u44 Z2191 44),Z6154,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3140 63),Z6971,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4634,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5350 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2366,(R Z6388 u88 88),Z2366,Z2366⟩,⟨Z3352,Z7119,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R Z7340 u116 116),Z141⟩,⟨Z979,(R Z4926 u76 76),Z979,Z979⟩,⟨(R Z1920 u102 102),Z5696,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2665,Z6731,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z343 79),(R Z4064 u76 76),(R (R Z7561 u88 88) u116 116),(R u79 Z343 79)⟩,⟨(R Z1204 u22 22),(R Z5052 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6016,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u49 Z2930 49),Z6844,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z618,(R (R Z4310 u22 22) u86 86),Z7741,Z618⟩,⟨(R u90 Z1421 90),Z5236,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 Z2249 44),Z6200,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3200 u58 58),Z6993,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z754 79),Z4688,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R Z5371 u22 22) u86 86),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R Z2399 u102 102),(R Z6438 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3434,Z7161,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R Z7211 u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4748 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1772 36),(R (R Z5400 u22 22) u86 86),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2511 49),Z6544,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,Z7446,(R u1 Z213 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R (R Z4950 u22 22) u76 76) u86 86),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1942,(R Z5796 u102 102),Z1942,Z1942⟩,⟨(R Z2777 u22 22),Z6767,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4120 u76 76),Z7633,(R Z403 u88 88)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R (R Z5081 u22 22) u86 86),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2125,Z6076,Z2125,Z2125⟩,⟨(R u122 Z3005 122),Z6893,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨Z683,Z4498,(R Z7800 u116 116),Z683⟩,⟨Z1493,(R Z5284 u102 102),Z1493,Z1493⟩,⟨Z2327,(R Z6282 u116 116),Z2327,Z2327⟩,⟨(R u127 Z3255 127),Z7040,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,Z7248,(R u1 Z42 1)⟩,⟨(R Z913 u86 86),(R (R Z4795 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5417 u22 22) u86 86),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2537 113),Z6596,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3875,(R Z7502 u88 88),(R Z270 u22 22)⟩,⟨(R Z1074 u86 86),(R Z5007 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2027,Z5839,Z2027,Z2027⟩,⟨(R u127 Z2834 127),(R Z6802 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z4206,(R Z7664 u116 116),Z455⟩,⟨Z1355,Z5147,Z1355,Z1355⟩,⟨Z2154,Z6124,Z2154,Z2154⟩,⟨(R u127 Z3057 127),(R Z6943 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z712,(R Z4593 u102 102),Z712,Z712⟩,⟨(R u90 Z1532 90),(R (R Z5320 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2353,(R Z6354 u88 88),Z2353,Z2353⟩,⟨(R u63 Z3273 63),Z7100,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,Z7288,(R u1 Z91 1)⟩,⟨Z966,(R (R (R Z4905 u22 22) u76 76) u86 86),Z966,Z966⟩,⟨Z1879,Z5605,Z1879,Z1879⟩,⟨(R u113 Z2577 113),Z6696,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4002,(R Z7531 u88 88),(R u15 Z309 15)⟩,⟨Z1181,(R Z5035 u76 76),Z1181,Z1181⟩,⟨(R u36 Z2043 36),Z5966,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2882,Z6829,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4288 u22 22) u86 86),Z7708,(R u15 Z531 15)⟩,⟨Z1399,(R (R (R Z5199 u22 22) u86 86) u102 102),Z1399,Z1399⟩,⟨Z2235,Z6162,Z2235,Z2235⟩,⟨(R u127 Z3154 127),Z6975,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4644,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,(R (R Z5356 u22 22) u86 86),Z1606,Z1606⟩,⟨Z2377,Z6402,Z2377,Z2377⟩,⟨Z3375,(R Z7125 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3737,Z7363,(R u36 Z159 36)⟩,⟨Z983,(R Z4931 u76 76),Z983,Z983⟩,⟨Z1926,(R Z5721 u102 102),Z1926,Z1926⟩,⟨Z2700,Z6738,Z2700,Z2700⟩⟩,⟨⟨Z365,(R Z4076 u76 76),Z7568,Z365⟩,⟨Z1248,(R Z5056 u76 76),Z1248,Z1248⟩,⟨(R Z2081 u100 100),Z6032,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6852,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4352,Z7746,(R u15 Z622 15)⟩,⟨Z1427,Z5245,Z1427,Z1427⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6234,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u122 Z3209 122),Z6999,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u15 Z759 15),Z4706,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6460,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3458,(R Z7174 u88 88),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7181,(R u1 Z4 1)⟩,⟨(R u15 Z764 15),Z4716,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1712,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6494,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z179,Z3758,(R Z7395 u116 116),Z179⟩,⟨Z988,(R (R (R Z4937 u22 22) u76 76) u86 86),Z988,Z988⟩,⟨Z1931,Z5736,Z1931,Z1931⟩,⟨(R u113 Z2731 113),Z6746,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z378,(R Z4092 u76 76),Z7591,Z378⟩,⟨(R u90 Z1264 90),Z5066,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2095,(R Z6046 u88 88),Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z6861,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4422,Z7757,(R u79 Z647 79)⟩,⟨Z1438,Z5260,Z1438,Z1438⟩,⟨(R u44 Z2258 44),Z6248,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u122 Z3221 122),Z7010,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7220,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4780,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),(R (R Z5405 u22 22) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2526 113),(R Z6558 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,Z7459,(R u65 Z227 65)⟩,⟨(R Z1044 u22 22),(R Z4980 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1977,(R Z5801 u102 102),Z1977,Z1977⟩,⟨(R Z2800 u102 102),(R Z6779 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z4160,Z7641,(R u1 Z415 1)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R (R Z5086 u22 22) u86 86),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2135,Z6094,Z2135,Z2135⟩,⟨(R u122 (R u90 Z3010 90) 122),(R Z6903 u88 88),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨Z693,Z4522,(R Z7815 u116 116),Z693⟩,⟨Z1499,Z5295,Z1499,Z1499⟩,⟨Z2340,Z6298,Z2340,Z2340⟩,⟨(R u127 Z3260 127),(R Z7050 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,Z7255,(R u65 Z63 65)⟩,⟨Z939,Z4806,Z939,Z939⟩,⟨(R u36 Z1831 36),Z5463,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2542 49),(R Z6620 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z284,Z3882,(R Z7512 u88 88),Z284⟩,⟨Z1141,(R (R Z5021 u76 76) u102 102),Z1141,Z1141⟩,⟨Z2032,Z5869,Z2032,Z2032⟩,⟨(R u127 Z2847 127),Z6814,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4262 u22 22) u86 86),Z7683,(R Z482 u26 26)⟩,⟨Z1369,Z5178,Z1369,Z1369⟩,⟨(R u122 Z2172 122),Z6134,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3071,(R Z6952 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z718,(R Z4610 u102 102),Z718,Z718⟩,⟨(R u90 Z1545 90),(R (R Z5340 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2359,(R Z6366 u88 88),Z2359,Z2359⟩,⟨Z3321,Z7109,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R Z7308 u88 88),(R u65 Z117 65)⟩,⟨Z972,(R Z4917 u76 76),Z972,Z972⟩,⟨Z1897,Z5650,Z1897,Z1897⟩,⟨(R u113 Z2632 113),Z6720,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4038,(R Z7539 u88 88),(R u15 Z320 15)⟩,⟨Z1191,(R Z5041 u76 76),Z1191,Z1191⟩,⟨(R u36 Z2048 36),Z5986,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2906 u116 116) u128 128),Z6835,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4298 u22 22) u86 86),Z7728,(R u79 Z557 79)⟩,⟨Z1404,(R (R Z5204 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2241,(R Z6178 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z6983,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4660,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1630,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1630,Z1630⟩,⟨Z2387,Z6416,Z2387,Z2387⟩,⟨Z3395,Z7133,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7200,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4726,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5393 u22 22) u86 86),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2495,(R Z6522 u116 116),Z2495,Z2495⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3762,(R (R Z7408 u88 88) u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨Z999,(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),Z999,Z999⟩,⟨Z1935,Z5747,Z1935,Z1935⟩,⟨(R u113 Z2743 113),Z6753,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z386,(R Z4104 u76 76),Z7599,Z386⟩,⟨Z1280,Z5072,Z1280,Z1280⟩,⟨Z2110,Z6059,Z2110,Z2110⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6879,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4456,(R Z7773 u116 116),(R u79 Z658 79)⟩,⟨Z1464,Z5265,Z1464,Z1464⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6260,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u63 Z3232 63),Z7016,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R Z7235 u116 116),(R u65 Z34 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4787 u22 22) u86 86),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u36 Z1819 36),(R (R Z5410 u22 22) u86 86),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2530 113),Z6572,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3831,(R Z7486 u116 116),(R u65 Z238 65)⟩,⟨Z1063,(R Z4988 u76 76),Z1063,Z1063⟩,⟨Z2004,(R Z5809 u102 102),Z2004,Z2004⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6793 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z437 65),Z4176,Z7648,(R u65 Z437 65)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z5131,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨(R u44 Z2140 44),Z6108,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3025 63),Z6910,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z702,Z4538,(R Z7849 u116 116),Z702⟩,⟨Z1510,Z5307,Z1510,Z1510⟩,⟨Z2345,Z6312,Z2345,Z2345⟩,⟨(R u63 Z3266 63),(R Z7084 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R Z7269 u116 116),(R u65 Z67 65)⟩,⟨Z950,(R Z4869 u102 102),Z950,Z950⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5491,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u49 Z2548 49),(R Z6644 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z3974 u76 76),(R Z7520 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z1167,(R (R Z5025 u76 76) u102 102),Z1167,Z1167⟩,⟨(R u36 Z2036 36),Z5915,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2855,Z6819,Z2855,Z2855⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4270 u22 22) u86 86),Z7691,(R u90 Z491 90)⟩,⟨Z1382,Z5188,Z1382,Z1382⟩,⟨(R u122 Z2182 122),Z6144,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3124,Z6960,Z3124,Z3124⟩⟩,⟨⟨Z722,(R Z4620 u102 102),Z722,Z722⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5346 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2363,(R Z6374 u88 88),Z2363,Z2363⟩,⟨Z3327,(R Z7115 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,Z7321,(R u65 Z128 65)⟩,⟨Z976,(R (R (R Z4921 u22 22) u76 76) u86 86),Z976,Z976⟩,⟨Z1917,Z5662,Z1917,Z1917⟩,⟨(R u113 Z2636 113),Z6724,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7548 u88 88),(R u79 Z335 79)⟩,⟨Z1201,(R Z5049 u76 76),Z1201,Z1201⟩,⟨Z2065,Z5996,Z2065,Z2065⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),Z6840,(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4304 u22 22) u86 86),Z7737,(R u44 Z581 44)⟩,⟨Z1414,Z5209,Z1414,Z1414⟩,⟨(R u44 Z2246 44),Z6194,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3192,(R Z6989 u116 116),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z751 79),Z4678,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5368 u22 22) u86 86),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2396 u102 102),Z6426,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3417,(R Z7155 u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7205 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R Z4736 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1765,(R (R Z5397 u22 22) u86 86),Z1765,Z1765⟩,⟨(R (R Z2505 u108 108) u128 128),Z6538,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R Z7431 u116 116),(R u1 Z200 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R (R Z4947 u22 22) u76 76) u86 86),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1939,(R Z5789 u102 102),Z1939,Z1939⟩,⟨Z2767,(R Z6761 u116 116),Z2767,Z2767⟩⟩,⟨⟨Z397,(R Z4112 u76 76),Z7614,Z397⟩,⟨(R u90 Z1317 90),(R (R Z5077 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2116,Z6068,Z2116,Z2116⟩,⟨(R u122 Z3002 122),Z6889,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z671,Z4470,(R Z7791 u116 116),Z671⟩,⟨Z1481,(R Z5281 u102 102),Z1481,Z1481⟩,⟨Z2317,Z6272,Z2317,Z2317⟩,⟨(R u63 Z3247 63),(R Z7031 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z7241,(R u1 Z39 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4792 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5414 u22 22) u86 86),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2534 113),Z6588,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z256,Z3866,(R Z7494 u88 88),Z256⟩,⟨(R Z1070 u86 86),(R Z4997 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2010,(R Z5813 u102 102),Z2010,Z2010⟩,⟨(R u63 Z2814 63),(R Z6797 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4191 u22 22) u86 86),(R Z7657 u116 116),(R u65 Z449 65)⟩,⟨Z1341,Z5141,Z1341,Z1341⟩,⟨(R u44 Z2147 44),(R Z6116 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3050 127),(R Z6929 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z708,Z4550,Z708,Z708⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5316 u22 22) u86 86),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2350,Z6336,Z2350,Z2350⟩,⟨(R u63 Z3270 63),Z7097,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,Z7279,(R u65 Z71 65)⟩,⟨Z961,Z4886,Z961,Z961⟩,⟨Z1871,Z5508,Z1871,Z1871⟩,⟨(R u113 Z2574 113),(R Z6664 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3992,(R Z7527 u88 88),(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),(R Z5032 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2040,Z5958,Z2040,Z2040⟩,⟨Z2875,Z6825,Z2875,Z2875⟩⟩,⟨⟨Z512,(R (R Z4282 u22 22) u86 86),Z7697,Z512⟩,⟨Z1392,(R (R Z5195 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2229,Z6156,Z2229,Z2229⟩,⟨(R u127 Z3151 127),Z6972,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4636,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5351 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2367,(R (R Z6390 u88 88) u116 116),Z2367,Z2367⟩,⟨Z3357,Z7120,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3706,Z7345,(R u36 Z148 36)⟩,⟨Z980,(R (R Z4928 u76 76) u102 102),Z980,Z980⟩,⟨(R Z1922 u102 102),Z5697,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u36 Z2666 36),(R Z6734 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4070 u76 76),(R Z7562 u88 88),(R u79 Z344 79)⟩,⟨(R Z1205 u22 22),(R Z5053 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6018 u116 116),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u49 Z2932 49),(R Z6845 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4312 u22 22) u86 86),Z7742,(R u15 Z619 15)⟩,⟨(R u90 Z1422 90),Z5239,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6212,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3201,Z6994,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z755 79),Z4692,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1659,(R (R Z5372 u22 22) u86 86),Z1659,Z1659⟩,⟨(R Z2400 u102 102),Z6442,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3446,(R Z7167 u116 116),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R (R Z7212 u88 88) u116 116),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4752 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1783,(R (R Z5401 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2515 49),Z6546,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z218,Z3813,(R Z7450 u116 116),Z218⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R (R Z4951 u22 22) u76 76) u86 86),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1943,(R Z5797 u102 102),Z1943,Z1943⟩,⟨(R Z2778 u22 22),Z6769,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4126 u22 22) u86 86),Z7635,(R Z404 u88 88)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R (R Z5082 u22 22) u86 86),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2130,Z6078,Z2130,Z2130⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6894,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨Z688,Z4500,Z7801,Z688⟩,⟨Z1494,Z5285,Z1494,Z1494⟩,⟨Z2328,Z6286,Z2328,Z2328⟩,⟨(R u127 Z3256 127),Z7041,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z7249,(R u1 Z43 1)⟩,⟨Z917,(R (R Z4796 u22 22) u86 86),Z917,Z917⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5447,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2538 113),Z6604,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3878,(R Z7505 u88 88),(R Z271 u22 22)⟩,⟨Z1075,(R Z5008 u76 76),Z1075,Z1075⟩,⟨Z2028,Z5841,Z2028,Z2028⟩,⟨(R u127 Z2837 127),(R (R Z6803 u88 88) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z4210,Z7665,Z459⟩,⟨Z1356,(R Z5158 u102 102),Z1356,Z1356⟩,⟨Z2167,Z6126,Z2167,Z2167⟩,⟨(R u127 Z3061 127),(R Z6948 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z714,(R Z4596 u102 102),Z714,Z714⟩,⟨(R u90 Z1533 90),(R (R Z5323 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2354,(R Z6358 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3274 63),Z7101,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R Z7290 u116 116),(R u1 Z104 1)⟩,⟨Z967,(R Z4909 u76 76),Z967,Z967⟩,⟨Z1881,Z5606,Z1881,Z1881⟩,⟨Z2594,(R Z6702 u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u15 Z314 15),Z4018,(R Z7532 u88 88),(R u15 Z314 15)⟩,⟨Z1187,(R Z5036 u76 76),Z1187,Z1187⟩,⟨Z2044,Z5968,Z2044,Z2044⟩,⟨Z2883,Z6830,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4290 u22 22) u86 86),(R Z7709 u116 116),(R u79 Z550 79)⟩,⟨Z1400,(R (R Z5200 u22 22) u86 86),Z1400,Z1400⟩,⟨(R Z2236 u108 108),Z6164,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),Z6978,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4646,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1617,(R (R Z5358 u22 22) u86 86),Z1617,Z1617⟩,⟨Z2378,Z6406,Z2378,Z2378⟩,⟨Z3378,Z7126,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3738,(R Z7374 u116 116),(R u36 Z160 36)⟩,⟨Z984,(R Z4933 u76 76),Z984,Z984⟩,⟨Z1927,(R Z5722 u102 102),Z1927,Z1927⟩,⟨(R u49 Z2706 49),Z6740,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z369,(R Z4078 u76 76),Z7569,Z369⟩,⟨(R Z1256 u26 26),(R (R Z5057 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6034,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6853 u116 116),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4356,(R Z7751 u116 116),(R u15 Z634 15)⟩,⟨Z1429,Z5247,Z1429,Z1429⟩,⟨(R u44 Z2254 44),(R Z6238 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3211,Z7001,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z760 15),Z4708,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6466,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3460,Z7176,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7185 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z4718,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1723 36),(R (R Z5390 u22 22) u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6496,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z188 u76 76),Z3759,(R Z7399 u88 88),(R Z188 u76 76)⟩,⟨Z989,(R (R (R Z4939 u22 22) u76 76) u86 86),Z989,Z989⟩,⟨Z1932,Z5737,Z1932,Z1932⟩,⟨(R u113 Z2732 113),Z6748,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z379,(R Z4096 u76 76),(R Z7594 u116 116),Z379⟩,⟨(R u90 Z1265 90),Z5067,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2096,Z6050,Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R Z6866 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4428,(R Z7763 u116 116),(R u79 Z648 79)⟩,⟨(R Z1445 u76 76),Z5261,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6250,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u122 Z3222 122),Z7012,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,Z7225,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4781,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),(R (R Z5406 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2527 113),(R Z6560 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,(R Z7465 u116 116),(R u65 Z232 65)⟩,⟨(R Z1045 u22 22),(R Z4984 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1999,(R Z5803 u102 102),Z1999,Z1999⟩,⟨(R Z2801 u86 86),Z6783,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z423 1),Z4164,Z7643,(R u1 Z423 1)⟩,⟨(R u90 Z1328 90),(R (R Z5087 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2136,Z6096,Z2136,Z2136⟩,⟨(R u122 (R u90 Z3011 90) 122),Z6906,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨Z695,Z4526,(R Z7827 u116 116),Z695⟩,⟨Z1500,Z5297,Z1500,Z1500⟩,⟨Z2342,Z6300,Z2342,Z2342⟩,⟨(R u127 Z3261 127),Z7051,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R Z7262 u116 116),(R u65 Z64 65)⟩,⟨Z940,Z4809,Z940,Z940⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5477 u102 102),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2544 49),Z6622,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3883,(R Z7514 u88 88),(R Z294 u86 86)⟩,⟨Z1142,(R (R Z5022 u76 76) u102 102),Z1142,Z1142⟩,⟨Z2033,Z5890,Z2033,Z2033⟩,⟨(R u127 Z2849 127),(R Z6815 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4264 u22 22) u86 86),(R Z7685 u116 116),(R Z483 u26 26)⟩,⟨Z1370,Z5183,Z1370,Z1370⟩,⟨(R u122 Z2179 122),Z6136,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u44 Z3091 44),(R Z6955 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z719,(R Z4612 u102 102),Z719,Z719⟩,⟨(R Z1550 u86 86),(R (R Z5341 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2360,(R Z6368 u88 88),Z2360,Z2360⟩,⟨Z3323,Z7110,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R Z7309 u88 88),(R u65 Z118 65)⟩,⟨Z973,(R Z4918 u76 76),Z973,Z973⟩,⟨Z1911,Z5656,Z1911,Z1911⟩,⟨(R u113 Z2633 113),Z6721,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4042,(R Z7542 u88 88),(R u79 Z328 79)⟩,⟨Z1192,(R Z5043 u76 76),Z1192,Z1192⟩,⟨(R u36 Z2049 36),Z5990,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z6836 u116 116),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4300 u22 22) u86 86),(R Z7730 u116 116),(R Z562 u76 76)⟩,⟨Z1411,(R (R Z5205 u22 22) u86 86),Z1411,Z1411⟩,⟨(R u44 Z2243 44),(R Z6180 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3175,Z6984,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),Z4662,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1631,(R (R Z5365 u22 22) u86 86),Z1631,Z1631⟩,⟨Z2390,Z6418,Z2390,Z2390⟩,⟨Z3397,(R Z7134 u116 116),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7202 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),Z4732,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5394 u22 22) u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6524 u116 116),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3763,Z7412,(R (R Z192 u76 76) u100 100)⟩,⟨Z1004,(R (R (R Z4944 u22 22) u76 76) u86 86),Z1004,Z1004⟩,⟨Z1936,Z5750,Z1936,Z1936⟩,⟨(R u113 Z2744 113),Z6754,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z390,(R Z4106 u76 76),Z7601,Z390⟩,⟨Z1287,(R (R Z5073 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2112,Z6062,Z2112,Z2112⟩,⟨(R u122 Z2997 122),(R Z6881 u116 116),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4462,Z7774,(R u79 Z659 79)⟩,⟨Z1465,Z5266,Z1465,Z1465⟩,⟨Z2295,Z6262,Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R Z7019 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z35,Z3555,Z7236,Z35⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4788 u22 22) u86 86),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z5411 u22 22) u86 86),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2531 113),Z6574,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,(R Z7489 u88 88),(R u65 Z239 65)⟩,⟨Z1064,(R Z4989 u76 76),Z1064,Z1064⟩,⟨Z2006,(R Z5810 u102 102),Z2006,Z2006⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6794 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z4184,(R Z7649 u116 116),(R u65 Z441 65)⟩,⟨(R u122 (R u90 Z1333 90) 122),Z5134,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2141,Z6110,Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R Z6914 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z704,Z4542,Z704,Z704⟩,⟨Z1516,Z5309,Z1516,Z1516⟩,⟨Z2347,Z6316,Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R Z7085 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,Z7270,(R u65 Z68 65)⟩,⟨Z951,(R Z4872 u102 102),Z951,Z951⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5492,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2551 49),Z6648,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z3976 u76 76),(R Z7522 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1168,(R (R Z5026 u76 76) u102 102),Z1168,Z1168⟩,⟨(R u36 Z2037 36),Z5918,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2859,Z6820,Z2859,Z2859⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4272 u22 22) u86 86),Z7693,(R u90 Z502 90)⟩,⟨Z1388,Z5189,Z1388,Z1388⟩,⟨(R Z2184 u108 108),Z6146,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3127 63),Z6961,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z723,Z4624,Z723,Z723⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5348 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2364,(R Z6380 u88 88),Z2364,Z2364⟩,⟨Z3340,Z7116,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,Z7322,(R u65 Z129 65)⟩,⟨Z977,(R Z4922 u76 76),Z977,Z977⟩,⟨(R Z1918 u102 102),Z5691,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2645 u116 116),(R Z6728 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4059 u22 22) u76 76) u86 86),(R (R Z7549 u88 88) u116 116),(R u79 Z340 79)⟩,⟨Z1202,(R Z5050 u76 76),Z1202,Z1202⟩,⟨Z2066,Z6000,Z2066,Z2066⟩,⟨Z2912,Z6841,Z2912,Z2912⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4306 u22 22) u86 86),(R Z7738 u116 116),(R u44 Z585 44)⟩,⟨(R Z1418 u26 26),Z5210,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6196,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3197,Z6990,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z752 79),Z4680,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1655 u128 128),(R (R Z5369 u22 22) u86 86),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2397,Z6434,Z2397,Z2397⟩,⟨Z3418,Z7156,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R Z7206 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),(R Z4740 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1770 36),(R (R Z5398 u22 22) u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2509 49),Z6540,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,Z7436,(R u1 Z201 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R (R Z4948 u22 22) u76 76) u86 86),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1940,(R Z5792 u102 102),Z1940,Z1940⟩,⟨(R Z2775 u22 22),Z6762,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4114 u76 76),Z7616,(R Z400 u88 88)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2121,Z6070,Z2121,Z2121⟩,⟨(R u122 Z3003 122),Z6890,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z677,Z4482,Z7792,Z677⟩,⟨Z1482,(R Z5282 u102 102),Z1482,Z1482⟩,⟨Z2319,Z6278,Z2319,Z2319⟩,⟨(R u127 Z3253 127),Z7032,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R Z7245 u116 116),(R u1 Z40 1)⟩,⟨(R u90 Z904 90),(R (R Z4793 u22 22) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1824 36),(R (R Z5415 u22 22) u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2535 113),(R Z6590 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z262,Z3868,(R (R Z7498 u88 88) u116 116),Z262⟩,⟨(R Z1071 u86 86),(R Z5001 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2024,(R Z5816 u102 102),Z2024,Z2024⟩,⟨(R u63 Z2815 63),(R Z6798 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4192 u22 22) u86 86),Z7658,(R u65 Z450 65)⟩,⟨Z1343,Z5144,Z1343,Z1343⟩,⟨(R u44 Z2149 44),Z6118,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3051 127),(R Z6932 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z710,Z4551,Z710,Z710⟩,⟨(R u90 Z1527 90),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2351,(R Z6338 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3271 63),Z7098,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z7281,Z87⟩,⟨Z964,Z4898,Z964,Z964⟩,⟨Z1873,Z5591,Z1873,Z1873⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6668,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u15 Z305 15),Z3998,(R (R Z7528 u88 88) u116 116),(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),(R Z5033 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2041 36),Z5960,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2878,(R Z6826 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4284 u22 22) u86 86),(R Z7702 u116 116),(R u15 Z518 15)⟩,⟨Z1393,(R (R Z5196 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2230,(R Z6158 u116 116),Z2230,Z2230⟩,⟨(R u127 Z3152 127),Z6973,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4638,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5352 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2368,(R Z6394 u88 88),Z2368,Z2368⟩,⟨Z3366,Z7121,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3733,Z7355,(R u36 Z154 36)⟩,⟨Z981,(R Z4929 u76 76),Z981,Z981⟩,⟨Z1923,Z5707,Z1923,Z1923⟩,⟨(R u36 Z2667 36),Z6736,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4072 u76 76),(R (R Z7564 u88 88) u116 116),(R u79 Z346 79)⟩,⟨Z1235,(R Z5054 u76 76),Z1235,Z1235⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6020 u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6846,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4336 u102 102),Z7744,(R u15 Z620 15)⟩,⟨(R u90 Z1424 90),Z5240,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6222 u116 116),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R Z3203 u58 58),Z6997,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z757 79),Z4696,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2401,Z6444,Z2401,Z2401⟩,⟨Z3452,Z7168,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R Z7213 u88 88),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4768 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,(R (R Z5402 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u49 Z2518 49),Z6548,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,Z7451,(R u65 Z221 65)⟩,⟨Z1023,(R Z4953 u76 76),Z1023,Z1023⟩,⟨Z1944,(R Z5798 u102 102),Z1944,Z1944⟩,⟨(R Z2779 u22 22),Z6772,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4127 u22 22) u86 86),Z7637,(R Z405 u88 88)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R (R Z5083 u22 22) u86 86),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2131,Z6086,Z2131,Z2131⟩,⟨(R u122 (R u90 Z3007 90) 122),(R Z6898 u116 116),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨Z689,Z4502,Z7806,Z689⟩,⟨Z1495,Z5288,Z1495,Z1495⟩,⟨Z2329,Z6288,Z2329,Z2329⟩,⟨(R u127 Z3257 127),Z7043,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z7250,(R u1 Z44 1)⟩,⟨Z922,(R (R Z4797 u22 22) u86 86),Z922,Z922⟩,⟨(R u36 Z1828 36),(R Z5455 u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2539 113),Z6608,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3879,(R Z7508 u88 88),(R Z272 u22 22)⟩,⟨Z1129,(R Z5009 u76 76),Z1129,Z1129⟩,⟨Z2029,Z5848,Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R Z6804 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z472,Z4238,Z7669,Z472⟩,⟨Z1362,(R Z5161 u102 102),Z1362,Z1362⟩,⟨(R u122 Z2168 122),Z6128,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3062 127),(R Z6949 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z715,(R Z4600 u102 102),Z715,Z715⟩,⟨(R u90 Z1538 90),(R (R Z5324 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2356,(R Z6359 u88 88),Z2356,Z2356⟩,⟨Z3317,(R Z7104 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z113,Z3641,(R Z7293 u88 88),Z113⟩,⟨Z969,(R Z4910 u76 76),Z969,Z969⟩,⟨Z1885,Z5607,Z1885,Z1885⟩,⟨(R u49 Z2597 49),(R Z6704 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4024,(R Z7535 u88 88),(R u15 Z315 15)⟩,⟨Z1188,(R Z5037 u76 76),Z1188,Z1188⟩,⟨Z2045,(R Z5974 u88 88),Z2045,Z2045⟩,⟨Z2884,Z6831,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4292 u22 22) u86 86),Z7710,(R u79 Z551 79)⟩,⟨Z1401,(R (R Z5201 u22 22) u86 86),Z1401,Z1401⟩,⟨(R Z2237 u108 108),Z6170,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),(R Z6979 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4648,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1627,(R (R Z5359 u22 22) u86 86),Z1627,Z1627⟩,⟨Z2381,Z6410,Z2381,Z2381⟩,⟨Z3380,Z7129,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3739,Z7375,(R u36 Z161 36)⟩,⟨Z985,(R Z4934 u76 76),Z985,Z985⟩,⟨Z1928,(R Z5723 u102 102),Z1928,Z1928⟩,⟨(R u49 Z2707 49),Z6742,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z375,(R Z4080 u76 76),Z7588,Z375⟩,⟨(R Z1259 u26 26),Z5061,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6854,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z643,Z4362,Z7752,Z643⟩,⟨(R u90 Z1431 90),Z5251,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u44 Z2255 44),Z6242,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3212,Z7002,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z761 15),Z4710,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6470,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3464,Z7177,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,Z7186,(R u1 Z7 1)⟩,⟨(R u15 Z766 15),Z4722,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1737,(R (R Z5391 u22 22) u86 86),Z1737,Z1737⟩,⟨Z2454,Z6500,Z2454,Z2454⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3760,(R Z7400 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z990,(R (R (R Z4940 u22 22) u76 76) u86 86),Z990,Z990⟩,⟨Z1933,Z5741,Z1933,Z1933⟩,⟨(R u113 Z2733 113),(R Z6750 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z380,(R Z4098 u76 76),Z7595,Z380⟩,⟨(R u90 Z1267 90),Z5068,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2107,Z6054,Z2107,Z2107⟩,⟨(R u122 Z2992 122),Z6867,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4438,Z7764,(R u79 Z656 79)⟩,⟨Z1447,Z5262,Z1447,Z1447⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6254,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3223,(R Z7013 u116 116),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7227,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4784 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),(R (R Z5407 u22 22) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2528 113),Z6562,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R Z7471 u116 116),(R u65 Z233 65)⟩,⟨(R Z1046 u22 22),(R Z4986 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2001,(R Z5805 u102 102),Z2001,Z2001⟩,⟨(R (R Z2802 u86 86) u102 102),Z6786,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z426 1),Z4168,Z7644,(R u1 Z426 1)⟩,⟨(R u122 (R u90 Z1329 90) 122),Z5090,(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨(R u44 Z2137 44),Z6104,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u122 Z3012 122),Z6907,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z696,Z4527,Z7828,Z696⟩,⟨Z1503,Z5302,Z1503,Z1503⟩,⟨Z2343,Z6302,Z2343,Z2343⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z7054 u88 88),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z7263,(R u65 Z65 65)⟩,⟨Z948,Z4852,Z948,Z948⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5478 u102 102),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2545 49),Z6624,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3885,(R Z7518 u88 88),(R Z295 u102 102)⟩,⟨Z1153,(R (R Z5023 u76 76) u102 102),Z1153,Z1153⟩,⟨Z2034,Z5891,Z2034,Z2034⟩,⟨(R u127 Z2850 127),Z6816,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4266 u22 22) u86 86),Z7688,(R Z484 u26 26)⟩,⟨Z1375,Z5185,Z1375,Z1375⟩,⟨Z2180,Z6138,Z2180,Z2180⟩,⟨(R u122 Z3101 122),(R (R Z6956 u88 88) u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z720,(R Z4616 u102 102),Z720,Z720⟩,⟨Z1553,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1553,Z1553⟩,⟨Z2361,(R Z6370 u88 88),Z2361,Z2361⟩,⟨Z3324,Z7111,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R Z7313 u88 88),(R u65 Z126 65)⟩,⟨Z974,(R Z4919 u76 76),Z974,Z974⟩,⟨Z1912,Z5660,Z1912,Z1912⟩,⟨(R u113 Z2634 113),Z6722,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4044,(R (R Z7543 u88 88) u116 116),(R u79 Z331 79)⟩,⟨Z1199,(R Z5045 u76 76),Z1199,Z1199⟩,⟨Z2050,Z5992,Z2050,Z2050⟩,⟨(R (R Z2909 u88 88) u128 128),Z6837,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z579,(R (R Z4302 u22 22) u86 86),Z7733,Z579⟩,⟨Z1412,(R (R Z5206 u22 22) u86 86),Z1412,Z1412⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6186,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3177,Z6985,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z749 79),Z4668,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1644,(R (R Z5366 u22 22) u86 86),Z1644,Z1644⟩,⟨Z2393,Z6420,Z2393,Z2393⟩,⟨Z3399,Z7135,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7203 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z4734 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1762 u100 100),(R (R Z5395 u22 22) u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6534,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3764,Z7413,(R (R Z193 u76 76) u100 100)⟩,⟨Z1010,(R (R (R Z4945 u22 22) u76 76) u86 86),Z1010,Z1010⟩,⟨Z1937,Z5751,Z1937,Z1937⟩,⟨(R u113 Z2745 113),Z6757,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z392,(R Z4108 u76 76),Z7608,Z392⟩,⟨(R u90 Z1315 90),(R (R Z5075 u22 22) u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2113,Z6064,Z2113,Z2113⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6884,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4464,(R Z7779 u116 116),(R u79 Z660 79)⟩,⟨Z1470,Z5267,Z1470,Z1470⟩,⟨Z2300,Z6266,Z2300,Z2300⟩,⟨(R u63 Z3238 63),Z7020,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3557,Z7238,(R u1 Z37 1)⟩,⟨(R Z887 u22 22),(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 Z1821 36),(R (R Z5412 u22 22) u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2532 113),Z6576,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z244,Z3854,(R Z7490 u88 88),Z244⟩,⟨Z1065,(R Z4990 u76 76),Z1065,Z1065⟩,⟨Z2007,(R Z5811 u102 102),Z2007,Z2007⟩,⟨Z2806,(R Z6795 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),Z4186,Z7650,(R u65 Z446 65)⟩,⟨(R u122 (R u90 Z1334 90) 122),Z5136,(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2143,Z6112,Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z6915,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z705,Z4546,Z705,Z705⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5314 u22 22) u86 86),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2348,Z6320,Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R Z7091 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R Z7275 u116 116),(R u65 Z69 65)⟩,⟨Z952,(R Z4873 u102 102),Z952,Z952⟩,⟨(R u36 Z1837 36),Z5503,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6660,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z3986 u22 22) u86 86),(R Z7523 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1174,(R (R Z5027 u76 76) u102 102),Z1174,Z1174⟩,⟨Z2038,Z5954,Z2038,Z2038⟩,⟨Z2871,Z6821,Z2871,Z2871⟩⟩,⟨⟨(R u90 Z504 90),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z7694 u116 116),(R u90 Z504 90)⟩,⟨Z1389,Z5192,Z1389,Z1389⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z6962,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4630,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5349 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2365,(R Z6386 u88 88),Z2365,Z2365⟩,⟨Z3345,Z7118,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,Z7339,(R u65 Z130 65)⟩,⟨Z978,(R Z4924 u76 76),Z978,Z978⟩,⟨(R Z1919 u102 102),Z5692,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u36 Z2664 36),Z6729,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7550 u88 88),(R u79 Z341 79)⟩,⟨(R Z1203 u22 22),(R Z5051 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2076,Z6014,Z2076,Z2076⟩,⟨(R u49 Z2927 49),Z6842,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z586,(R (R Z4308 u22 22) u86 86),Z7739,Z586⟩,⟨(R Z1420 u26 26),(R Z5213 u102 102),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u44 Z2248 44),Z6198,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3198 u58 58),Z6992,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z753 79),Z4686,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z5370 u22 22) u86 86),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R Z2398 u102 102),Z6436,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3420,Z7159,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R Z7208 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z794 79),(R (R Z4742 u76 76) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1771 36),(R (R Z5399 u22 22) u86 86),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2510 49),Z6542,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3794,Z7445,(R u1 Z211 1)⟩,⟨(R Z1020 u116 116),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1941,(R Z5793 u102 102),Z1941,Z1941⟩,⟨(R Z2776 u22 22),(R Z6765 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4116 u76 76),(R Z7627 u116 116),(R Z402 u88 88)⟩,⟨(R u90 Z1319 90),(R (R Z5080 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2122,Z6072,Z2122,Z2122⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6891,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨Z682,Z4496,(R Z7794 u116 116),Z682⟩,⟨Z1491,(R Z5283 u102 102),Z1491,Z1491⟩,⟨Z2326,Z6280,Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R Z7034 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,Z7246,(R u1 Z41 1)⟩,⟨(R u90 Z905 90),(R (R Z4794 u22 22) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1825 36),(R (R Z5416 u22 22) u86 86),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2536 113),(R Z6592 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3874,(R Z7501 u88 88),(R Z268 u22 22)⟩,⟨(R Z1072 u86 86),(R (R Z5003 u76 76) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2025,Z5832,Z2025,Z2025⟩,⟨(R u63 Z2826 63),(R Z6799 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4202,Z7663,(R u65 Z452 65)⟩,⟨Z1344,Z5146,Z1344,Z1344⟩,⟨(R u44 Z2151 44),Z6120,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3056 127),Z6936,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z711,(R Z4592 u102 102),Z711,Z711⟩,⟨Z1530,(R (R Z5319 u22 22) u86 86),Z1530,Z1530⟩,⟨Z2352,(R Z6350 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3272 63),Z7099,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z88,Z3635,(R Z7287 u116 116),Z88⟩,⟨Z965,(R Z4904 u76 76),Z965,Z965⟩,⟨Z1874,Z5601,Z1874,Z1874⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6692 u116 116),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R u15 Z308 15),Z4000,(R Z7529 u88 88),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z5034 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2042 36),Z5962,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2880,Z6827,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4286 u22 22) u86 86),Z7706,(R u15 Z519 15)⟩,⟨Z1394,(R (R Z5197 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2231,(R Z6160 u116 116),Z2231,Z2231⟩,⟨(R u127 Z3153 127),Z6974,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4640,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2375,(R Z6396 u88 88),Z2375,Z2375⟩,⟨Z3372,Z7124,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z158,Z3735,(R Z7359 u116 116),Z158⟩,⟨Z982,(R Z4930 u76 76),Z982,Z982⟩,⟨Z1925,(R Z5718 u102 102),Z1925,Z1925⟩,⟨Z2669,Z6737,Z2669,Z2669⟩⟩,⟨⟨Z353,(R Z4074 u76 76),Z7567,Z353⟩,⟨Z1247,(R Z5055 u76 76),Z1247,Z1247⟩,⟨(R Z2080 u102 102),Z6030,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6849,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z621 15),Z4340,(R Z7745 u116 116),(R u15 Z621 15)⟩,⟨Z1425,Z5244,Z1425,Z1425⟩,⟨(R u44 Z2252 44),Z6228,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u122 Z3208 122),(R Z6998 u116 116),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6454,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3456,(R Z7170 u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,Z7217,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4775 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,(R (R Z5403 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u49 Z2524 49),Z6554,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,Z7454,(R u65 Z225 65)⟩,⟨Z1037,(R Z4955 u76 76),Z1037,Z1037⟩,⟨Z1945,(R Z5799 u102 102),Z1945,Z1945⟩,⟨Z2781,(R Z6776 u116 116),Z2781,Z2781⟩⟩,⟨⟨Z406,(R (R Z4128 u22 22) u86 86),Z7639,Z406⟩,⟨(R u90 Z1325 90),(R (R Z5084 u22 22) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2133,(R Z6090 u116 116),Z2133,Z2133⟩,⟨(R u122 Z3008 122),Z6899,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z690,Z4508,(R Z7812 u116 116),Z690⟩,⟨Z1496,Z5289,Z1496,Z1496⟩,⟨Z2330,(R Z6294 u88 88),Z2330,Z2330⟩,⟨(R u127 Z3258 127),Z7047,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7253,(R u1 Z45 1)⟩,⟨Z934,(R (R Z4798 u22 22) u86 86),Z934,Z934⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5457,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2540 113),Z6616,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3880,(R (R Z7509 u88 88) u116 116),(R Z273 u22 22)⟩,⟨Z1130,(R Z5010 u76 76),Z1130,Z1130⟩,⟨Z2030,Z5858,Z2030,Z2030⟩,⟨(R u127 Z2841 127),Z6808,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4250,(R Z7670 u116 116),(R Z480 u26 26)⟩,⟨Z1364,Z5173,Z1364,Z1364⟩,⟨Z2169,Z6130,Z2169,Z2169⟩,⟨(R u127 Z3063 127),(R Z6950 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z716,(R Z4604 u102 102),Z716,Z716⟩,⟨(R u90 Z1539 90),(R (R Z5325 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2357,(R Z6362 u88 88),Z2357,Z2357⟩,⟨Z3319,Z7107,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,Z7296,(R u65 Z115 65)⟩,⟨Z970,(R Z4914 u76 76),Z970,Z970⟩,⟨Z1894,Z5636,Z1894,Z1894⟩,⟨(R u49 Z2598 49),(R Z6717 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z317 15),Z4034,(R (R Z7536 u88 88) u116 116),(R u15 Z317 15)⟩,⟨Z1189,(R Z5038 u76 76),Z1189,Z1189⟩,⟨Z2046,Z5978,Z2046,Z2046⟩,⟨Z2885,Z6832,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4294 u22 22) u86 86),(R Z7715 u116 116),(R u79 Z555 79)⟩,⟨Z1402,(R (R Z5202 u22 22) u86 86),Z1402,Z1402⟩,⟨(R Z2238 u108 108),Z6172,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),Z6980,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4652,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1628,(R (R Z5360 u22 22) u86 86),Z1628,Z1628⟩,⟨Z2384,Z6412,Z2384,Z2384⟩,⟨Z3392,Z7130,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z162,Z3741,(R Z7380 u116 116),Z162⟩,⟨Z986,(R Z4935 u76 76),Z986,Z986⟩,⟨Z1929,(R Z5724 u102 102),Z1929,Z1929⟩,⟨(R u49 Z2719 49),Z6744,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z376,(R (R Z4086 u76 76) u102 102),Z7589,Z376⟩,⟨(R Z1260 u26 26),Z5062,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2084,Z6040,Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6859,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4364,Z7755,(R u79 Z645 79)⟩,⟨(R u90 Z1433 90),Z5257,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6244,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3213,(R Z7006 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z762 15),Z4712,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6482 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3465,Z7178,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29469 ok29469)
