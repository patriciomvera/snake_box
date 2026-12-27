import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 101166210285606) (lf 57349)) (node (lf 6509830173) (lf 1008926174237950042) (lf 6509830173) (lf 6509830173)) (node (lf 680003) (lf 123156845821996) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 891817740988891178) (lf 7315742763) (lf 7315742763))) (node (node (lf 92918464454789) (lf 3490127) (lf 111063828348996) (lf 92918464454789)) (node (lf 12349415590) (lf 9150593946049359642640) (lf 12349415590) (lf 12349415590)) (node (lf 44535523139655) (lf 15033172052) (lf 44535523139655) (lf 44535523139655)) (node (lf 17181843692) (lf 1062972120894373958) (lf 17181843692) (lf 17181843692))) (node (node (lf 10035389081661512728584) (lf 3416479) (lf 103361072988220) (lf 10035389081661512728584)) (node (lf 1466419) (lf 1117005965339246616) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 8265105228598277226574) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754200461496) (lf 945832893064970252) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10537361547) (lf 864785697394393132) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648923) (lf 1134992876326518812) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 860280996711710732) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 846758099175309332) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3326251) (lf 8707745999584586399782) (lf 1204363)) (node (lf 319523) (lf 1134986279256260624) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 9298086849239174463532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722662957) (lf 655423) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13624369291) (lf 3473755) (lf 14093533264) (lf 13624369291)) (node (lf 102815948431499) (lf 819747494782369816) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192721) (lf 136355548954736) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 1004423677276291154) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 864780748316999696) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 1135030259721961496) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1117010363385823316) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 115458116829196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 688195) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 9150359772062875484200) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 990868890211549196) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 11140382756) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 8117414162626811232298) (lf 9463472261)) (node (lf 56628540153895) (lf 774698306382430224) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 819750795330633774) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 16376389748) (lf 16980484325) (lf 16980484325))) (node (node (lf 95118293049483) (lf 3309923) (lf 7231970454783723536440) (lf 95118293049483)) (node (lf 59926403964941) (lf 11677319192) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605092909203) (lf 9150449853951027707962) (lf 133605092909203) (lf 133605092909203)) (node (lf 138555110105316) (lf 990866690986508296) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 85771907383428) (lf 10939432984) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 113260167282716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 9150593984532266614870) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 1062926485121794060) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730829) (lf 1008906383028650038) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472861) (lf 8264961092519480180776) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258149) (lf 81370840555540) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 14764703780) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 12348686392) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 8265006115321614434320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463941) (lf 113262583201856) (lf 15906463941) (lf 15906463941)) (node (lf 16040911055) (lf 107764957970500) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3457393) (lf 101162049732664) (lf 5301985295)) (node (lf 129754989961356) (lf 1008906378532012056) (lf 129754989961356) (lf 129754989961356)) (node (lf 64327135158293) (lf 1135012667535818816) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 990866691792273416) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 774711505823563816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 864776895999770652) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890977949) (lf 12818907144) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872510601273245884) (lf 8117333085738890510356) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319055) (lf 1116998271643877440) (lf 1319055) (lf 1319055)) (node (lf 1581121) (lf 1116985074618368040) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 129757338239012) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 103361072824356) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 90119) (lf 3227941) (lf 111061815083046) (lf 90119)) (node (lf 4362346513) (lf 1135030262339436640) (lf 4362346513) (lf 4362346513)) (node (lf 1728707) (lf 7084369473998944649260) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 12819251250) (lf 15906726091) (lf 15906726091))) (node (node (lf 756683911430455428) (lf 3260753) (lf 13154189380) (lf 756683911430455428)) (node (lf 1400875) (lf 10469212184) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 119861129461846) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 1004418179181199434) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 3473791) (lf 1098981670956892220) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 136347495596056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798001593970114710) (lf 8265123242996786741326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332443) (lf 747674510937079820) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111123) (lf 981879287706239020) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393243) (lf 9298140883638609985564) (lf 138001394393243) (lf 138001394393243)) (node (lf 140752589668572) (lf 14966423564) (lf 140752589668572) (lf 140752589668572)) (node (lf 1958111) (lf 882786897804951572) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3506477) (lf 101166478721066) (lf 7158066364012550996100)) (node (lf 1400995) (lf 702640712344371216) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 1116987273641623596) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314407980) (lf 14094426194) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 15944059559947) (lf 3244381) (lf 16375513168) (lf 15944059559947)) (node (lf 129205167022219) (lf 963862685005709336) (lf 129205167022219) (lf 129205167022219)) (node (lf 1513271053890756624) (lf 7600923349557583544374) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 68727597867093) (lf 1099000918718709842) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 1008895936393117712) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 6346436651858344083484) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961290) (lf 1117012562409111636) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 134149814779916) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 16107462768) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221912093) (lf 100066832859176) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 1099000914021089292) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 11408850980) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 1062942977796210730) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 113259361976336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 8265123225404600696878) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 1004418177570586674) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 3228009) (lf 8117414170323392626744) (lf 95117487743109)) (node (lf 59927477723149) (lf 13825064984) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089988771729391762) (lf 9298167921729048674362) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896983) (lf 93467615510536) (lf 7986896983) (lf 7986896983))) (node (node (lf 85771907383428) (lf 756694358065217564) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558569) (lf 123155772080156) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 8855446081551400173658) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719037) (lf 882786895388770324) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939724) (lf 927843788759089210) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1135012671898730652) (lf 864783493069537320) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 1099000914557960212) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 846777889042399268) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 129754720993336) (lf 13356032135)) (node (lf 57727112241189) (lf 9150512881256066826256) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906463885) (lf 131954281152576) (lf 15906463885) (lf 15906463885)) (node (lf 1974385) (lf 990899676537126980) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 3178869) (lf 9003002001051137835064) (lf 13892722831)) (node (lf 11142112669538808283150) (lf 1135009369000722456) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852433477) (lf 8855446067257749012544) (lf 7852433477) (lf 7852433477)) (node (lf 8121131113) (lf 7305577262904345001996) (lf 8121131113) (lf 8121131113))) (node (node (lf 31337759285257) (lf 864783498371137576) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780456) (lf 9298023790048298139676) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980386013) (lf 1004411577682149384) (lf 16980386013) (lf 16980386013)) (node (lf 1007727) (lf 108861583835156) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 1008919577168183374) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601568) (lf 8265123222106065813544) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 1004403883113906214) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 107759119400996) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 11140923430) (lf 1106053)) (node (lf 12953329821) (lf 9663873040) (lf 12953329821) (lf 12953329821)) (node (lf 1459221259480481796) (lf 837764094328520748) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 14966816828) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885902347) (lf 3195219) (lf 115462009143366) (lf 2885902347)) (node (lf 32438613270539) (lf 927827290380009496) (lf 32438613270539) (lf 32438613270539)) (node (lf 1071978770998051014) (lf 138552827412566) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 1062972121162809418) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170760) (lf 1335363) (lf 990899677141106756) (lf 87970662170760)) (node (lf 133602945163411) (lf 1080981565829988376) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120967255) (lf 8855446074954330406990) (lf 8120967255) (lf 8120967255)) (node (lf 16980599019) (lf 765688907835981836) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 1135001675037114412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 9298275991627431346204) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 891817738975625228) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 1098959680724140052) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 111062083518506) (lf 2483101701)) (node (lf 10773348923201055662114) (lf 6346436645261274316816) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 13356277897) (lf 8265123224305089069100) (lf 13356277897) (lf 13356277897)) (node (lf 16175177963) (lf 1564776) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 3408225) (lf 134154512400466) (lf 9887580933094851559428)) (node (lf 8633913990596238000266) (lf 11543085080) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618214931) (lf 9150449851752004452406) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566740) (lf 5460866824533992112136) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7748434236364146507923) (lf 89620666875928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8043537106642709839900) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 1135030259721961556) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419772) (lf 8117396131735627300876) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638229) (lf 16644595832) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187757) (lf 11274977320) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925283) (lf 860285395295158292) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 11945787428) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 11946033202) (lf 1543577607)) (node (lf 100616656707719) (lf 123154966773776) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 131953610063926) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 1004411580903374904) (lf 7449927727) (lf 7449927727))) (node (node (lf 11611021453) (lf 3178861) (lf 7748515317645549535288) (lf 11611021453)) (node (lf 130304812884139) (lf 15033171992) (lf 130304812884139) (lf 130304812884139)) (node (lf 5704933445) (lf 8043708263219759530048) (lf 5704933445) (lf 5704933445)) (node (lf 16712130803) (lf 111059801817096) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 837759151358033948) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136297) (lf 7084369465202851627036) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767837) (lf 9150666047623862812768) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 990873288056274964) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270351) (lf 1080966176089964602) (lf 270351) (lf 270351)) (node (lf 532543) (lf 9150449844055423057960) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 1826852) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 990893079265738788) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 111063291478076) (lf 22541666230281)) (node (lf 31338833158153) (lf 1008885487811330064) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611341) (lf 117661569302606) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323242088) (lf 909835982755938374) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706439) (lf 3342709) (lf 7748515319844572790844) (lf 13892706439)) (node (lf 96218744414351) (lf 1008911876090232856) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 9298239982621621616704) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 666609717644263436) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84626873552489231146975240) (lf 1008898686447255592) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136352328261800) (lf 8265069172313467502620) (lf 136352328261800) (lf 136352328261800)) (node (lf 1135030266232520860) (lf 105012487913480) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 120956211920916) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 117658683621460) (lf 1564823) (lf 1564823)) (node (lf 869299194305118368) (lf 9298167911833444024360) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282196226605860044900) (lf 122606687223846) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 120953259130916) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 7453331373773036159014) (lf 1138823)) (node (lf 15101075617) (lf 963849490866044944) (lf 15101075617) (lf 15101075617)) (node (lf 1613957) (lf 9150449846254446313516) (lf 1613957) (lf 1613957)) (node (lf 1941613) (lf 13289119814) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3211609) (lf 13556645962) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 1116978477548142616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 138553095848026) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 120959097602128) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 774708755769425936) (lf 134148204068944) (lf 5570207763)) (node (lf 1089971177395601554) (lf 1080983764853276696) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510256153) (lf 9298239990318203011150) (lf 6510256153) (lf 6510256153)) (node (lf 16846315707) (lf 107761535320076) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 12886237248) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 774711500521963560) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 1004413776973873164) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 9002956945263654748180) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 11409358890) (lf 4630618117)) (node (lf 1368103) (lf 8264898028930557345808) (lf 1368103) (lf 1368103)) (node (lf 13289160840) (lf 105564793733166) (lf 13289160840) (lf 13289160840)) (node (lf 16175177957) (lf 15838576735) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652997286160605188) (lf 3539297) (lf 15838576744) (lf 9887652997286160605188)) (node (lf 24741897609229) (lf 963864884028997656) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438002440724053245970) (lf 9150666024534118629430) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 81372987424776) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046451145187346) (lf 1335320) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 100617327796375) (lf 774704903452196892) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 8855419057754612645974) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792886373586534460) (lf 891789699013197836) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719763613) (lf 927841589735833654) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021037) (lf 138549740404776) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 122605479264276) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 13288128548) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 103366441533496) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 7084369458605781860368) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 117660227125306) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 3309933) (lf 909828286778523704) (lf 1171471)) (node (lf 129754989961386) (lf 864791188308672536) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045651) (lf 963875879145603136) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 9127657480) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 981874339434151964) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023577) (lf 8264979100320919928860) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839366271999406669852) (lf 122604673597448) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131196) (lf 91269397528596) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 188431) (lf 963875884313002048) (lf 188431) (lf 188431)) (node (lf 1581247) (lf 9298086847040151207976) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 111057050353700) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 891816085010481188) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740061028098951421956) (lf 3260747) (lf 12617318460) (lf 9740061028098951421956)) (node (lf 10920724715757726105608) (lf 8265105194513416765456) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 129757137682572) (lf 136353267253326) (lf 129757137682572) (lf 129757137682572)) (node (lf 140753663541484) (lf 1004418178912763974) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44531361898509) (lf 3187075) (lf 891816085681651772) (lf 44531361898509)) (node (lf 1071961176664260774) (lf 113255335444504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839151175) (lf 1008919572671791182) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315284664) (lf 828739301008506892) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959644179) (lf 1134999476013858856) (lf 3959644179) (lf 3959644179)) (node (lf 67623924949035) (lf 981870486714220572) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 1062954524547579912) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 6936804515414115024916) (lf 2105535) (lf 2105535))) (node (node (lf 1318945) (lf 138549404860500) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119008) (lf 113261241024556) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860044840) (lf 1062972118746890278) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359007) (lf 93469628776486) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 103365233573926) (lf 90117)) (node (lf 2214797329) (lf 1080983768276009050) (lf 2214797329) (lf 2214797329)) (node (lf 1614019) (lf 131952938975276) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 105014769614890) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731907717) (lf 3539279) (lf 13153992772) (lf 9731907717)) (node (lf 11342758024) (lf 9298167898639304491024) (lf 11342758024) (lf 11342758024)) (node (lf 61028331806795) (lf 16107044948) (lf 61028331806795) (lf 61028331806795)) (node (lf 1990771) (lf 1099000917913403462) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512712200) (lf 3539325) (lf 1062952873400860732) (lf 10035389081661512712200)) (node (lf 63225878470707) (lf 119852807913496) (lf 63225878470707) (lf 63225878470707)) (node (lf 999917328870719638) (lf 8855401038958056620110) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 76972793561100) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 927836092177694764) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393267) (lf 8043744272225569259548) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 9395757068) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 9002857866071852417044) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3375405) (lf 8707773021182350671910) (lf 1335435)) (node (lf 352291) (lf 85771570872336) (lf 352291) (lf 352291)) (node (lf 14430101703) (lf 963864884029325356) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930605) (lf 1564752) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3490139) (lf 14764703824) (lf 13624500363)) (node (lf 129205167038635) (lf 864783491727163416) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513271053890756686) (lf 138554572243056) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9224480056519836713138) (lf 115455701016658) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 927831143100301328) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 1117024657037197336) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 1135024762163740756) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 120955675049996) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 14362632278) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 9297933724652820332584) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 1004423672578670604) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 846767993437601828) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 8707709972986590625834) (lf 10000343173)) (node (lf 30239724199943) (lf 8855211853688846254096) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033081278475) (lf 837765193840148526) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906676909) (lf 882810542271004722) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537246859) (lf 3342691) (lf 7305757431078695960632) (lf 10537246859)) (node (lf 33538124849165) (lf 12214255640) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605361344659) (lf 9298023806540972556346) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 91268592222216) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 119857706909720) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 10469670940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 9298167937122211463254) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180221) (lf 747678904554389524) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6936696433977169445004) (lf 1080963977066709046) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100905906333) (lf 8855256902879259574312) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852630117) (lf 1062954525352886292) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 852004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 115461069619256) (lf 13355835527)) (node (lf 1384489) (lf 8855301925681393827856) (lf 1384489) (lf 1384489)) (node (lf 13624713357) (lf 12885590080) (lf 13624713357) (lf 13624713357)) (node (lf 16040911023) (lf 122608700489796) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3482023) (lf 1098979471933440056) (lf 9731956875)) (node (lf 1433647) (lf 1080963973643681816) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 8043744292016778559552) (lf 6241820741) (lf 6241820741)) (node (lf 2039929) (lf 666609713080860684) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 11275624488) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297257) (lf 8265006121918684200988) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353243) (lf 14966390792) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 101165002326036) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 1135012670153392192) (lf 1564833) (lf 1564833)) (node (lf 11806208975238779568160) (lf 1134999473396285480) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 134155384815652) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 1062952873400696868) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 11140726822) (lf 155655)) (node (lf 6509830161) (lf 1135039058432458864) (lf 6509830161) (lf 6509830161)) (node (lf 1613893) (lf 819749695819005996) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 12819300408) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3293521) (lf 129755526299716) (lf 1138699)) (node (lf 32438747504683) (lf 819740897712504856) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 123159664394326) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896947) (lf 990902975072010314) (lf 7986896947) (lf 7986896947))) (node (node (lf 720655664502898824) (lf 3506559) (lf 8117513256112264724548) (lf 720655664502898824)) (node (lf 11289920815357025861650) (lf 138546787287064) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510272597) (lf 8855419053356566134862) (lf 6510272597) (lf 6510272597)) (node (lf 8255332411) (lf 93467883945996) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627467) (lf 1008900885470511148) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 8855446047466539712540) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709958095008) (lf 860288693293219852) (lf 123709958095008) (lf 123709958095008)) (node (lf 1958079) (lf 8707745989688981749780) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3359023) (lf 103365502009386) (lf 1089541)) (node (lf 1466531) (lf 8043483056850111528976) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 8265105209906579554348) (lf 14430036103) (lf 14430036103)) (node (lf 13429788191944845590572) (lf 14966997074) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944059559941) (lf 3277149) (lf 120960372670546) (lf 15944059559941)) (node (lf 6862972516324592599178) (lf 1008898681950502936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 864791189650931766) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 1062972122370768988) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013756563) (lf 1080953530431176720) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 92369446043676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 1135026961187029076) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 7305739392490930634764) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186381) (lf 16643981347) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311917) (lf 102265856147496) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892547) (lf 860280997248581652) (lf 1892547) (lf 1892547)) (node (lf 17249018049) (lf 846770192460890148) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 101167015591986) (lf 13221666949)) (node (lf 100617059377319) (lf 9664364560) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519691862294538) (lf 105565330604086) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211047) (lf 1062954527366152242) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940485) (lf 3260777) (lf 846777891995222072) (lf 9731940485)) (node (lf 11068316684945203691532) (lf 688152) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1089990970752647314) (lf 9298239979323086733370) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896951) (lf 97865662087176) (lf 7986896951) (lf 7986896951))) (node (node (lf 10470203524) (lf 774708756574732316) (lf 10470203524) (lf 10470203524)) (node (lf 35737953558553) (lf 131951865233436) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 9150593986731289870426) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653533) (lf 891794094777729044) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414155484147122316) (lf 102265520816186) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808194401632412) (lf 7896071247040891846696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7852564517) (lf 122606686879780) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 891813885987192868) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 134152767569976) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 9298086833846011674640) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906611397) (lf 136352327729216) (lf 15906611397) (lf 15906611397)) (node (lf 62129856946257) (lf 1004423676336767044) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222795) (lf 3195253) (lf 1062950674377801784) (lf 11745222795)) (node (lf 11142328850567594852390) (lf 927847081589604376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5704818709) (lf 9150593972437638709312) (lf 5704818709) (lf 5704818709)) (node (lf 66528306077753) (lf 666609716033650700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677893641) (lf 92369916166184) (lf 1677893641) (lf 1677893641)) (node (lf 136352328261814) (lf 927827290783072284) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 909832137216704520) (lf 15101304989) (lf 15101304989)) (node (lf 1007711) (lf 111060607123476) (lf 1007711) (lf 1007711))) (node (node (lf 1564827) (lf 1080977171206242382) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705568800) (lf 9298140890235679752232) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1108016365720617126) (lf 1004410480183771174) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326229) (lf 1062957271447273508) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 129753513033766) (lf 1138821)) (node (lf 15100813469) (lf 819734300642705424) (lf 15100813469) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 9297996777246626889772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 13154902084) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3277139) (lf 13288407110) (lf 5033517067)) (node (lf 58827831877675) (lf 85767544340504) (lf 58827831877675) (lf 58827831877675)) (node (lf 999912930287337614) (lf 123159932829786) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 1099000918181838922) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662154376) (lf 89619861536784) (lf 9003002007648207601732) (lf 87970662154376)) (node (lf 133603213598867) (lf 1117010363385823256) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510272537) (lf 9150593980134220103758) (lf 6510272537) (lf 6510272537)) (node (lf 16980599003) (lf 97865930522636) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 11678277678) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 94569274638376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 1004411577950584844) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 8117513229723985657876) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 11409162282) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 92368640737296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1622212) (lf 8855419034664868462636) (lf 1622212) (lf 1622212)) (node (lf 16980484331) (lf 852063) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887652990688889487364) (lf 3473761) (lf 14764802140) (lf 9887652990688889487364)) (node (lf 8633913991695749628042) (lf 819749693805658136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63227757748243) (lf 9150512902146787754038) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104933028083) (lf 630578717038575624) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 92369915805720) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 8264898035527627112476) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 1117024657037197396) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 828739304229896204) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682645) (lf 16912769148) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557187741) (lf 123156577386536) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 882786897200971796) (lf 1990851) (lf 1990851)) (node (lf 9482761497348356702400) (lf 12348489764) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 120958225186866) (lf 2617319431)) (node (lf 127005875314855) (lf 131951059927056) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772377291) (lf 136351656640566) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 101162049855544) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246853) (lf 3195245) (lf 8117450199120411656248) (lf 10537246853)) (node (lf 130303739125901) (lf 16107044888) (lf 130303739125901) (lf 130303739125901)) (node (lf 7852433491) (lf 8265069192104676802624) (lf 7852433491) (lf 7852433491)) (node (lf 16712130791) (lf 9127460872) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 864780749122306076) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136281) (lf 9150404801462079504412) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 9298240000213807661152) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 81370840072212) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778273) (lf 1135009371618508858) (lf 778273) (lf 778273)) (node (lf 516155) (lf 9298023796645367906344) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 122607492284452) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 101162049536036) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061023700435124228) (lf 3162443) (lf 12617121852) (lf 9740061023700435124228)) (node (lf 57728185999397) (lf 1080943082922999824) (lf 57728185999397) (lf 57728185999397)) (node (lf 129757137682628) (lf 119860592590926) (lf 129757137682628) (lf 129757137682628)) (node (lf 13577380161132323242064) (lf 1004413780866187334) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892968591) (lf 3252619) (lf 8117450201319434911804) (lf 13892968591)) (node (lf 131403384971431) (lf 1080969471201902616) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 9298276011418640646208) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554745) (lf 747674506507878412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 1080956280485314600) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8855364982673246896156) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1004418174752014344) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 9932963860) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 119857706909780) (lf 1564815) (lf 1564815)) (node (lf 1153027620231151800) (lf 9150666016837537234984) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108807751488355205487820840) (lf 1004418176765280294) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473693) (lf 1098999263142838308) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 8117414160427787976742) (lf 1204359)) (node (lf 1008911880453062800) (lf 1008885487810838544) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1630279) (lf 9298023798844391161900) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 14966898758) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624254603) (lf 3227993) (lf 13556842570) (lf 13624254603)) (node (lf 102816082665643) (lf 1134992876326060056) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192783) (lf 131956428636256) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 122610311200848) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422740499) (lf 10939924496) (lf 9003002015344788996178) (lf 3422740499)) (node (lf 1089973376418857106) (lf 1135026961187029016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120868889) (lf 981902372551442516) (lf 8120868889) (lf 8120868889)) (node (lf 16846250203) (lf 108861046964236) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 13825761358) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 7895981175048344272936) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 105012756348940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 990873288862040084) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 129753781469226) (lf 2483200005)) (node (lf 30239724216359) (lf 8855193839290336739344) (lf 30239724216359) (lf 30239724216359)) (node (lf 1622152) (lf 11677630510) (lf 1622152) (lf 1622152)) (node (lf 16980517101) (lf 15839518828) (lf 16980517101) (lf 16980517101))) (node (node (lf 86321394720907) (lf 3162467) (lf 16375513192) (lf 86321394720907)) (node (lf 59926403964965) (lf 1008900880973791256) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020455122562727954) (lf 864793388674187322) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138555110105330) (lf 8117233999950018412552) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10182981044251920580612) (lf 100066497314840) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135801968418983) (lf 100066027552796) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 9150566962934502342742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 909804097522712588) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386137229) (lf 100066497560630) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021021) (lf 7084369471799921393704) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315726437) (lf 1004418175557320724) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 13556596772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 107764488110136) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 9150404794865009737744) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314768011) (lf 123157785346106) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194287) (lf 1004411581708681284) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973575) (lf 3342701) (lf 8707773031077955321912) (lf 1140973575)) (node (lf 129753983303820) (lf 927841584031383576) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995624981) (lf 981890277923520576) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 129751499767816) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 1008895937198424092) (lf 12282159239) (lf 12282159239)) (node (lf 66524279021593) (lf 8855274910680699322396) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492372788973043740) (lf 1004393985495842824) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345000124) (lf 7231871355800711905300) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614215221262) (lf 981890282822516800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 963862685006069800) (lf 1564859) (lf 1564859)) (node (lf 7986798663) (lf 14965932068) (lf 7986798663) (lf 7986798663)) (node (lf 3375377) (lf 909830483788398628) (lf 3375377) (lf 3375377)))) (node (node (node (lf 92918464454791) (lf 3293515) (lf 129754989428796) (lf 92918464454791)) (node (lf 10920940896786378440712) (lf 8855401004873196158992) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1062970471896088716) (lf 138552290541646) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175186156) (lf 990900776048754758) (lf 16175186156) (lf 16175186156))) (node (node (lf 44531361882121) (lf 3219847) (lf 8707755018878469062716) (lf 44531361882121)) (node (lf 1071961176664260750) (lf 963883575726948376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986667591) (lf 1080977167783460942) (lf 7986667591) (lf 7986667591)) (node (lf 1153058410315284664) (lf 846753699786424332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107127827) (lf 11544059948) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550665754) (lf 1008892084881096732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 1062972116733624328) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 7231952420594004721684) (lf 2056439) (lf 2056439))) (node (node (lf 2214830105) (lf 1008923975214694486) (lf 2214830105) (lf 2214830105)) (node (lf 565315) (lf 11543412780) (lf 565315) (lf 565315)) (node (lf 13282196226605860028456) (lf 1099000915765919782) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408159) (lf 6936741474914936373286) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 107763280150566) (lf 155653)) (node (lf 4362346521) (lf 1135026963804553306) (lf 4362346521) (lf 4362346521)) (node (lf 1630403) (lf 136350985551916) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 1062972119015325738) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520453) (lf 3211601) (lf 115461874925636) (lf 11342520453)) (node (lf 101166412513416) (lf 9150666003643397701648) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929465358) (lf 16643981396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986913395) (lf 111063492853834) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724190736521) (lf 3359103) (lf 8117513251714218213436) (lf 79724190736521)) (node (lf 11289668611578869858322) (lf 123151745450008) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1108007568553951382) (lf 9150548944137946316878) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 1062926485121433612) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 94568939421740) (lf 14698127515) (lf 14698127515)) (node (lf 103916399583387) (lf 8265105201110486532124) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321745) (lf 12818939916) (lf 6510321745) (lf 6510321745)) (node (lf 2023647) (lf 7748515297854340235284) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3391789) (lf 990883184466690086) (lf 1335443)) (node (lf 417827) (lf 7084252365015470014480) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 1008900880974118956) (lf 15503843527) (lf 15503843527)) (node (lf 13429788193594314408036) (lf 778320) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 852048) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 927833887449874456) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513262256791076880) (lf 138555109113976) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007157) (lf 1062972121699680338) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 89619862028304) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 1135039055815114776) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 1008926169741606996) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732084845) (lf 9396092940) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86322065875085) (lf 14631067738) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860077) (lf 95668786282536) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876131) (lf 1062954524816015372) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 990883183660941348) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 891806191687614506) (lf 13221568645)) (node (lf 56628540203047) (lf 100065222246416) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519692063694914) (lf 8265069182209072152622) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484269) (lf 1004411580500721714) (lf 16980484269) (lf 16980484269))) (node (node (lf 11610988683) (lf 3178857) (lf 7453331383668640809016) (lf 11610988683)) (node (lf 59927477723173) (lf 12482723864) (lf 59927477723173) (lf 59927477723173)) (node (lf 1089990970954113218) (lf 1135009369000935482) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147507) (lf 6936723444023752441864) (lf 8121147507) (lf 8121147507))) (node (node (lf 10470203538) (lf 131952334995480) (lf 10470203538) (lf 10470203538)) (node (lf 9076653868811560468630) (lf 117658213859356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 9150666042126304673878) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 9932406804) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117288054694580748428) (lf 1135007172595253302) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 864795044787617948) (lf 9150404808059149271080) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7315693637) (lf 1062972117538930708) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 15838576676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 120958627840056) (lf 11208417415)) (node (lf 31338833174565) (lf 9150449830861283524624) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906611403) (lf 117660629778496) (lf 15906611403) (lf 15906611403)) (node (lf 16040714415) (lf 945863680263340100) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3506545) (lf 990893080071340088) (lf 9731956871)) (node (lf 25841409253391) (lf 1116992771199516696) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852499029) (lf 8265105220901695832128) (lf 7852499029) (lf 7852499029)) (node (lf 8121147509) (lf 6124985642184786214924) (lf 8121147509) (lf 8121147509))) (node (node (lf 1677910037) (lf 819747502097350696) (lf 1677910037) (lf 1677910037)) (node (lf 136902151184553) (lf 8855301932278463594524) (lf 136902151184553) (lf 136902151184553)) (node (lf 14832853149) (lf 882810539452432392) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 103364025614356) (lf 1056879) (lf 1056879))) (node (node (lf 1826977) (lf 113260637093966) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705601592) (lf 8265105207707556298792) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 12819152934) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 945863679390810148) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 115459861659686) (lf 155659)) (node (lf 6510092321) (lf 702640708586242064) (lf 6510092321) (lf 6510092321)) (node (lf 1459221260487139394) (lf 9150404810258172526636) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943819) (lf 12819333180) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3342673) (lf 134153572876356) (lf 2885787659)) (node (lf 25841543503883) (lf 837755296490422296) (lf 25841543503883) (lf 25841543503883)) (node (lf 131405532717199) (lf 131955757547606) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255332403) (lf 1004423676739420234) (lf 8255332403) (lf 8255332403))) (node (node (lf 79724123619464) (lf 3539327) (lf 8707809066472044118084) (lf 79724123619464)) (node (lf 102816619585683) (lf 981902372551442456) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120885333) (lf 9150566958536455831630) (lf 8120885333) (lf 8120885333)) (node (lf 8255135803) (lf 6789167508031340363788) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 1008913530458210348) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109995) (lf 9298167905236374257692) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564941984) (lf 882810539720867852) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 9002893894868871446548) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 872488965) (lf 3408175) (lf 107763548586026) (lf 872488965)) (node (lf 55528357437477) (lf 8264843985735028801552) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 8855401020266358947884) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314358828) (lf 14765514844) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 24740957921293) (lf 3318163) (lf 14093713490) (lf 24740957921293)) (node (lf 8633913991695816810658) (lf 1080956277062172696) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033618231379) (lf 8265006136212335362102) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 1099000919389798492) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161240211) (lf 1116982327450206224) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 7084306414808068325404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 1080987063388209236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 7453313345080875483148) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230797) (lf 16644333688) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311901) (lf 105564391079976) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 12819005460) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 93463857414180) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3375425) (lf 103366038880306) (lf 1105927)) (node (lf 96218610196615) (lf 117657408552976) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698537163) (lf 12214501430) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 1062972119552196658) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293082253) (lf 3309929) (lf 8707709980683172020280) (lf 95118293082253)) (node (lf 11068532865973856059404) (lf 14362001432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8929206034056095482002) (lf 9298276008120105762874) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 101164197019656) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 10940022812) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 136349911810076) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 9298167939321234718810) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653501) (lf 81369229459476) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414157133615890572) (lf 981886984287633466) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1135011022429847708) (lf 8043645199630836695080) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 6778560549) (lf 122606955348004) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 909828284765110308) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3260743) (lf 107764756545596) (lf 1122313)) (node (lf 57728185999399) (lf 963849490866536464) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832672909) (lf 138551351017536) (lf 14832672909) (lf 14832672909)) (node (lf 62129722695761) (lf 1098986074036666436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706443) (lf 3277173) (lf 9003074058645175894072) (lf 13892706443)) (node (lf 11142328850567594852366) (lf 105558753935384) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852433429) (lf 9298167925027583557696) (lf 7852433429) (lf 7852433429)) (node (lf 8121131065) (lf 7748299120674179547148) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825410069) (lf 963862690173468712) (lf 3825410069) (lf 3825410069)) (node (lf 136351858475176) (lf 7896134290838605381660) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218653) (lf 909801897895477256) (lf 139103322218653) (lf 139103322218653)) (node (lf 974943) (lf 9932767252) (lf 974943) (lf 974943))) (node (node (lf 1826971) (lf 1117005968225271886) (lf 1826971) (lf 1826971)) (node (lf 106115557171361) (lf 8855446054063609479208) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129454243881) (lf 1004411579695415334) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424537) (lf 129749620490276) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 134151559610406) (lf 1204357)) (node (lf 12953329809) (lf 864770297587499024) (lf 12953329809) (lf 12953329809)) (node (lf 11953940565910645915652) (lf 864785692092792876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 13154115652) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3293523) (lf 129755660517446) (lf 9597722763)) (node (lf 58827831894059) (lf 981870486713761816) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998050958) (lf 131956025983066) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 115461539381328) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 734172510832263184) (lf 1062957271447568452) (lf 1204243)) (node (lf 837769598262853778) (lf 1135024762163740696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120885273) (lf 9298167932724164952142) (lf 8120885273) (lf 8120885273)) (node (lf 16980598971) (lf 101164465455116) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069837) (lf 12215148598) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 7084324435803647606824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 909832137485139980) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 945837292588253204) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 115460130095146) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 7600815242275805528080) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13289160840) (lf 8855446056262632734764) (lf 13289160840) (lf 13289160840)) (node (lf 15906726061) (lf 1826920) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652997286160605194) (lf 3490145) (lf 129757136912476) (lf 9887652997286160605194)) (node (lf 1417261) (lf 864785690750451736) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222141603906) (lf 8265123229802647207990) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 76974940848136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46731190542357) (lf 94568939094040) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 9297915703657241051164) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 1135043453861691476) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 846753701128798220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914654638221) (lf 837769597188259894) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472891) (lf 131952670539816) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990819) (lf 1004410478975811604) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 12616957988) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 11946229810) (lf 4764803079)) (node (lf 100617059360903) (lf 136349106503696) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698504331) (lf 105565599039546) (lf 14698504331) (lf 14698504331)) (node (lf 16175194347) (lf 882808887433527356) (lf 16175194347) (lf 16175194347))) (node (node (lf 11611119757) (lf 3244397) (lf 891813888269008952) (lf 11611119757)) (node (lf 130304812884109) (lf 16643981336) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933397) (lf 8855365002464456196160) (lf 5704933397) (lf 5704933397)) (node (lf 16712130775) (lf 115457848393736) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 927831143905607708) (lf 5838921751) (lf 5838921751)) (node (lf 35737953443865) (lf 7084387479601361141788) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718556701) (lf 9298276029010826690656) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 1062930883167944724) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221199) (lf 927847087293972544) (lf 221199) (lf 221199)) (node (lf 516151) (lf 8265069178910537269288) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 122608700391460) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 1062950674377408548) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061028098481635332) (lf 3195211) (lf 115461338054716) (lf 9740061028098481635332)) (node (lf 57727112224777) (lf 1116971880478834704) (lf 57727112224777) (lf 57727112224777)) (node (lf 120959836651660) (lf 123159127523406) (lf 120959836651660) (lf 120959836651660)) (node (lf 13577380161132323209296) (lf 108864469598278) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 8707746011679214305340) (lf 7600842263877932630150)) (node (lf 131403384971407) (lf 1116998268757737496) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 963883575726997582) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 9395535884) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959660571) (lf 1080956277062393896) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 9150512887853136592924) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 990866691188293640) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 129752305074196) (lf 2105583) (lf 2105583))) (node (node (lf 1826959) (lf 123156241842260) (lf 1826959) (lf 1826959)) (node (lf 9445602264933595545760) (lf 102266124582956) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282160193960349040680) (lf 1004423674323501094) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490077) (lf 129749620686884) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 846767996390572070) (lf 1335431)) (node (lf 1335331) (lf 1080943082922508304) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511682) (lf 927836086876094508) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722712109) (lf 13557555274) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11476787339) (lf 3277145) (lf 129755928952906) (lf 11476787339)) (node (lf 96218878664843) (lf 774711497837576216) (lf 96218878664843) (lf 96218878664843)) (node (lf 53331750412305) (lf 136354475212896) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 129757338239056) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 819744752043212816) (lf 1099008059235991656) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 1080987063388209176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967193) (lf 1008923970718318676) (lf 8120967193) (lf 8120967193)) (node (lf 16846250171) (lf 111060070252556) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 688163) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026797) (lf 8264916056523206393896) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 122604942393356) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 8707854076080038838292) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 134151828045866) (lf 4630683653)) (node (lf 56628003282983) (lf 9150341744470226436112) (lf 56628003282983) (lf 56628003282983)) (node (lf 1605768) (lf 123156980039726) (lf 1605768) (lf 1605768)) (node (lf 139104396091565) (lf 16376127604) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95117487743115) (lf 3228003) (lf 134156257230956) (lf 95117487743115)) (node (lf 33538124898317) (lf 1080958476085461016) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361377491) (lf 8265006138411358617658) (lf 133605361377491) (lf 133605361377491)) (node (lf 136355885498596) (lf 9127100424) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10182981046450943836164) (lf 105564055535640) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 102265050841116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 9298140915524447191126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 990868890010124300) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572181645) (lf 963870386754863158) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557073053) (lf 7600878305864728363048) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852597349) (lf 990873288258060308) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 655396) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 108863999754296) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 7600923328666862616592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 136351925076026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 909834889686761540) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3285391) (lf 9002920936257845018680) (lf 3154255887)) (node (lf 1062952877763674252) (lf 100061195714584) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135158341) (lf 1008911876090396736) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 134149546344456) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 1080953531236483100) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242289688) (lf 9150422815860589019164) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 15101305051) (lf 860280996443275272) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513899808129212) (lf 8117315071340380995604) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319067) (lf 1008911880586788928) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 1008898681950863400) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 122609640030244) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 103359462211620) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9731907719) (lf 3342667) (lf 134153036005436) (lf 9731907719)) (node (lf 101716168335497) (lf 8265123208911926280208) (lf 101716168335497) (lf 101716168335497)) (node (lf 129757137633420) (lf 14362001492) (lf 129757137633420) (lf 129757137633420)) (node (lf 140753663541484) (lf 1004423676470984774) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035172900632860393480) (lf 3375485) (lf 8707773033276978577468) (lf 10035172900632860393480)) (node (lf 1071961176664227982) (lf 981897974504865816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839052823) (lf 1117005965339295822) (lf 5839052823) (lf 5839052823)) (node (lf 136905708437688) (lf 891789696731217932) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6107389979) (lf 819749701120606252) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 1080949679992766492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 122604942032908) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 7748461254658811691028) (lf 2056431) (lf 2056431))) (node (node (lf 2214830097) (lf 1080981569252753494) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 117659287601196) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 12819185706) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 8707628905994274553894) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 108862791794726) (lf 548869)) (node (lf 6509830169) (lf 1080987066810892384) (lf 6509830169) (lf 6509830169)) (node (lf 1663171) (lf 138550008840236) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 1099000916034355242) (lf 16846266603) (lf 16846266603))) (node (node (lf 11342585993) (lf 3244369) (lf 120959433146436) (lf 11342585993)) (node (lf 12349415560) (lf 9298239956233342550032) (lf 12349415560) (lf 12349415560)) (node (lf 100949364644900102929432590) (lf 16912449620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 122609103142986) (lf 7852679251) (lf 7852679251))) (node (node (lf 88520417976457) (lf 3383707) (lf 8707854098070271393852) (lf 88520417976457)) (node (lf 11289920815357227327522) (lf 131948912214040) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1108007568553853078) (lf 9298122896727891165262) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 91268860657676) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 963864889196724268) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 8265123215508996046876) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095471648) (lf 9396019212) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023615) (lf 8117450179329202356244) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3457325) (lf 8707854085975643488294) (lf 1597587)) (node (lf 1368227) (lf 7600761199080276983824) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 1080958476085788716) (lf 13893165191) (lf 13893165191)) (node (lf 13429734148749317144620) (lf 1826896) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 3178845) (lf 15838576720) (lf 1155085)) (node (lf 129205167055019) (lf 92364614205464) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271052884099088) (lf 837769591886659638) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 68727597867109) (lf 1098993770618060882) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013723795) (lf 981874338628845584) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 1135043453861691416) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398212635) (lf 1080983764853276756) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732019293) (lf 129751768203276) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914386186389) (lf 15033720928) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860061) (lf 8855220874082240544808) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 1062972117002059788) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 1062940778772611108) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 909820590197129258) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 105562780467216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 963865983540953134) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9298240007368016167084) (lf 122607492530226) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321394720901) (lf 3211625) (lf 846777890384609336) (lf 86321394720901)) (node (lf 59926403915789) (lf 12885426200) (lf 59926403915789) (lf 59926403915789)) (node (lf 981902380672499858) (lf 8265105217603160948794) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 8117315064743311228936) (lf 8121147447) (lf 8121147447))) (node (node (lf 10000416900) (lf 138549404860440) (lf 10000416900) (lf 10000416900)) (node (lf 1515577) (lf 119857237147676) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 9298276023513268551766) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 801722100888141844) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615939732) (lf 864793393975787578) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1135012671898730668) (lf 7600923341861002149928) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7315693605) (lf 1098983322371915796) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 16375513124) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 12348883000) (lf 13355901063)) (node (lf 22542605918217) (lf 927820693713305616) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832722061) (lf 123158187999296) (lf 14832722061) (lf 14832722061)) (node (lf 8855513644349823500462) (lf 1004418178778546244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3539313) (lf 8707854095871248138296) (lf 11745239183)) (node (lf 61026049810471) (lf 864793387331960856) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820693) (lf 9150548936441364922432) (lf 6241820693) (lf 6241820693)) (node (lf 8121147497) (lf 81373255860236) (lf 8121147497) (lf 8121147497))) (node (node (lf 31337759301641) (lf 837761900606865448) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532897448) (lf 9150449837458353291292) (lf 105565532897448) (lf 105565532897448)) (node (lf 139103053766813) (lf 891817738707189768) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 107762072190996) (lf 1056863) (lf 1056863))) (node (node (lf 1269911) (lf 981897979403911246) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 8855401018067335692328) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 14966636582) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 990899676335603748) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 120957419880486) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 756683904919994384) (lf 10805813393) (lf 10805813393)) (node (lf 1459212463387459588) (lf 7084387488397454164012) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040943787) (lf 12617244732) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3162451) (lf 13288210502) (lf 5033271307)) (node (lf 58827026571307) (lf 864776894657298456) (lf 58827026571307) (lf 58827026571307)) (node (lf 131405532684431) (lf 136353804124246) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 1062960575552520266) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662170764) (lf 92369916026920) (lf 9002956971651933814852) (lf 87970662170764)) (node (lf 133603213631667) (lf 1008923970718318616) (lf 133603213631667) (lf 133603213631667)) (node (lf 5839167513) (lf 9298140911126400680014) (lf 5839167513) (lf 5839167513)) (node (lf 16980599027) (lf 6936741460621285212172) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 1080958479508570156) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109979) (lf 9298239962830412316700) (lf 138001260109979) (lf 138001260109979)) (node (lf 140752589668512) (lf 1004410478438940684) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105473) (lf 990873288056635412) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3440943) (lf 108863060230186) (lf 1409359877)) (node (lf 10773096719422698307588) (lf 8855139796094808195088) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489704943750) (lf 9150548925446248644652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 14967079004) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 129756465823826) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 1116985074618007576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 63228026216531) (lf 8855301946572114755638) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798484) (lf 1099008066416705644) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161436819) (lf 1134996725959720976) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 756690504942682140) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 1117015860944044116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 7748461250260765179916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521223348365) (lf 16643981379) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570745373) (lf 113260972589096) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 14966489108) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 945849385739436068) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 107764085456946) (lf 1006706695)) (node (lf 127005338443943) (lf 119856431841296) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772278987) (lf 123157516910646) (lf 15772278987) (lf 15772278987)) (node (lf 7584210991) (lf 1099000916571226162) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537279629) (lf 3342697) (lf 9002857885863061717048) (lf 10537279629)) (node (lf 103915460059277) (lf 14630469656) (lf 103915460059277) (lf 103915460059277)) (node (lf 6241820755) (lf 7896134310629814681664) (lf 6241820755) (lf 6241820755)) (node (lf 7986667575) (lf 103363220307976) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 819744752848519196) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 138548935098396) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057749) (lf 9298276025712291807322) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 945837291111481364) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270363) (lf 1008908582051905594) (lf 270363) (lf 270363)) (node (lf 1135012671898615964) (lf 8265006128515753967656) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16443613413) (lf 1564708) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 101160438923300) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 108864268189756) (lf 13745036271623)) (node (lf 57727112241161) (lf 981863889644453904) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906414733) (lf 13825114190) (lf 15906414733) (lf 15906414733)) (node (lf 70926084153425) (lf 1099000917779185732) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 11745222791) (lf 3309941) (lf 882808886426894396) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 963875879145439256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 9150666030031676768320) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121032761) (lf 8117234002149041668108) (lf 8121032761) (lf 8121032761))) (node (node (lf 3825410057) (lf 981877088682983464) (lf 3825410057) (lf 3825410057)) (node (lf 1116998273120780456) (lf 8043708243428550230044) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980353181) (lf 1004413776705437704) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 115458653700116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 1135020366734786638) (lf 1237135) (lf 1237135)) (node (lf 141300197728441) (lf 9150593959243499175976) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642281) (lf 1004413778718703654) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 990907372917112868) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 7231970444888118886438) (lf 1335429)) (node (lf 15100813457) (lf 927820693310210064) (lf 15100813457) (lf 15100813457)) (node (lf 1876165) (lf 8265006130714777223212) (lf 1876165) (lf 1876165)) (node (lf 9224444023324234301610) (lf 14966882372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3178841) (lf 134153707094086) (lf 10403029131)) (node (lf 90068884478223274941366282) (lf 1008892084880637976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998018190) (lf 136354072559706) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 122609640030288) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 756694357259911184) (lf 1098999263142838352) (lf 3422724115)) (node (lf 1089973376620322978) (lf 1008926169741606936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8120967253) (lf 9150666037728258162766) (lf 8120967253) (lf 8120967253)) (node (lf 16846315739) (lf 103363488743436) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 12483584058) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 7600833269868454576168) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 909804096918732812) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 8707809040083765051412) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 120957688315946) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 756683907872915472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13289160840) (lf 9150593961442522431532) (lf 13289160840) (lf 13289160840)) (node (lf 139104396091621) (lf 15839256684) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 134155183489116) (lf 9887652997285959254020)) (node (lf 33538124898341) (lf 94563637493784) (lf 33538124898341) (lf 33538124898341)) (node (lf 102157552558725185994768402) (lf 9150593966940080570422) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 666607514057605128) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182728842672787832836) (lf 107213926793240) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 94568469331996) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 8265123247394833252438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852565098911132447113276) (lf 8707709956493916209164) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506840682637) (lf 864791194952532022) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399599773) (lf 136350717116456) (lf 103916399599773) (lf 103916399599773)) (node (lf 8929278100447367282850) (lf 105013293219860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 13153894436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 129754318340146) (lf 4765048839)) (node (lf 127005875364007) (lf 138548129792016) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772246155) (lf 12482936890) (lf 15772246155) (lf 15772246155)) (node (lf 16175194343) (lf 891820491177246788) (lf 16175194343) (lf 16175194343))) (node (node (lf 6346382602072256233604) (lf 3260781) (lf 8117477220718175928376) (lf 6346382602072256233604)) (node (lf 103365704237196) (lf 16912449560) (lf 103365704237196) (lf 103365704237196)) (node (lf 51132995625029) (lf 9150512907644345892928) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 120955406614536) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 89620667334684) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 837755298235498524) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492374438441861204) (lf 860264503768612872) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131228) (lf 1098959680723779604) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778267) (lf 105564055699520) (lf 778267) (lf 778267)) (node (lf 516143) (lf 8855364989270316662824) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 122608834625572) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 1098979471933243428) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740061028098951421958) (lf 3244363) (lf 120958896275516) (lf 9740061028098951421958)) (node (lf 57728185999369) (lf 1134986279256752144) (lf 57728185999369) (lf 57728185999369)) (node (lf 129755929673868) (lf 131955220676686) (lf 129755929673868) (lf 129755929673868)) (node (lf 140753663541484) (lf 122608834707526) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1187857) (lf 3539321) (lf 9002893916859104002108) (lf 1187857)) (node (lf 855780147877691534) (lf 1135012667535654936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 981897974504915022) (lf 1761367) (lf 1761367)) (node (lf 140754200477940) (lf 801717702841630732) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6107144219) (lf 1116985077504344104) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 963856087936303132) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 1004423672310235144) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 134150351650836) (lf 2105567) (lf 2105567))) (node (node (lf 8191210140627507527822) (lf 136350381572180) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231151776) (lf 105564659515436) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196222757368004648) (lf 91266445205542) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522845) (lf 134148204068900) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 8707709970787567370278) (lf 1597575)) (node (lf 303139) (lf 1116971880478343184) (lf 303139) (lf 303139)) (node (lf 12027736546106338197510) (lf 8855364991469339918380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930661) (lf 14966931530) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476885643) (lf 3359067) (lf 134153975529546) (lf 11476885643)) (node (lf 129204361732267) (lf 11274616856) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434513) (lf 138553498501216) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 134155384815696) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 837759150552727568) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1117015860944044056) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272724) (lf 1080981565829988436) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846119099) (lf 9395896332) (lf 16846119099) (lf 16846119099))) (node (node (lf 85835946946058649289785356) (lf 1335380) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026781) (lf 8855211866882985787432) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 1004418175020449804) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 9003001981259928535060) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 7453331375972059414570) (lf 4630814725)) (node (lf 30239321546759) (lf 94567664025616) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663051) (lf 136351119769646) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 16375513183) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940491) (lf 3260771) (lf 8117414167024857743410) (lf 9731940491)) (node (lf 59927477723179) (lf 1116987273641295896) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410953375891) (lf 8855301948771138011194) (lf 120410953375891) (lf 120410953375891)) (node (lf 138554908754148) (lf 846751500763168776) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10182981046451145187332) (lf 113260637044760) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9076653869361651925158) (lf 105563585773596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 8855446079352376918102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 76972793921548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730837) (lf 981884785264377910) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472877) (lf 819747496795750440) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047258181) (lf 1004423673115541524) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 14093533220) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 111063023042616) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 864770298930003984) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832722117) (lf 138550948364346) (lf 14832722117) (lf 14832722117)) (node (lf 16040943791) (lf 1004413780731969604) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3375473) (lf 990893079265935416) (lf 5301739535)) (node (lf 1062952877763674252) (lf 963870381587218456) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 46734814781461) (lf 1116998268757901376) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 846751503716155400) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 1134996726765027356) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719529) (lf 9297996768450533867548) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103322218715) (lf 9127321608) (lf 139103322218715) (lf 139103322218715)) (node (lf 9335178535360133824700) (lf 93468420816916) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319063) (lf 1080969474624847936) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 1080956277062533160) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 120952655151140) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 990895278289027108) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11342520455) (lf 3359055) (lf 108864805060676) (lf 11342520455)) (node (lf 101166412513416) (lf 9298140877041540218896) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695823) (lf 14630469716) (lf 1695823) (lf 1695823)) (node (lf 17181843694) (lf 108858631249990) (lf 17181843694) (lf 17181843694))) (node (node (lf 10035389081661512728588) (lf 3391869) (lf 990895278289190972) (lf 10035389081661512728588)) (node (lf 8781505959233624260750) (lf 1008919572671741976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 1135020364117213262) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200477880) (lf 76971182948364) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537361555) (lf 837764099630121004) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 1116978477548601372) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 1004393985764278284) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 7231970434992514236436) (lf 2056415) (lf 2056415))) (node (node (lf 4362346525) (lf 1135024764781297750) (lf 4362346525) (lf 4362346525)) (node (lf 614467) (lf 119858310889516) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 14966669354) (lf 7315742795) (lf 7315742795)) (node (lf 3473695) (lf 97867675353126) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p36733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c04452719f3e444c26f911aa4df1dcc3bd8756978b0fec01e813b243e104a264c6a109912b965e28ae48183060406081c2a4db15fc36e84290a0d32c62bf914524ca1b742834bd1a11a3ddc26f90b0899304bc264439587b60e52410c84b10412f165e8835506962f125e8cbd1069e32c2572cae5155e0d2457a526b824a132a934d26124c9499e00d8088a4cb017412f52638afa15fc26252618bce178c3c64309844a0c2292fc2c91de949762048125099144162739104a4b71c541ca510589aa441292cd2591e9e135c7a8525989e2137c7f752578812132292ac5d700aa17dc929c07524a323343e6c8ad0f99493e04b80290322102420387130ac614da8b3d097213e1204854482ba2ce20aa926c0dd05dd492e2ee868b064a166c12487c511850e5e1ed8396a4930f6c38a8396a48f060c0e452458c2a028c1585243841e033408742fd87be0bf2920c3d904220fc2919d233247148fe2df85f6a47b0be491dc6630cbe16da207c3fb081d48e6111808d0531163e3d6858ea46f2a6450f80ad157d0fe63d883f8a46b16fc209523390361f42918cecd01f63c52917d22f2462312c1ac8c52a4630d2c1a98c6aa45f2b54561834d158d48b63bd87710dfd48ae3c98732a4530f6c34986970731455e1ff860322ae488a913c039082948961ed86930d2e0e4a911c22301260a6220ac5c50829218e45688628fd322b43f452218ea61aea90fc8650fd7212c3f5521d84261dfc3b8856b0b19486e2d385a90e4148662cf85a10e4145162f49144917b1df43bf8423092120761ec87b104320fd2409c7b10b191f7e3d2875c82a7128410587990ae6193c1eb80dd06e622bc459890711c61fe441589050fbe238490a82ef01fe0404339867505121764029808d005a18042dd8299103e207445688f30f7e22f4409800f0b3609240a986cb03b61dbc0b98703072d485e3d8821907ed485632783d701ba0bb2909c0e7021d48461e0920f8f4a0fda906c64f0c4619ca905c79707cd48262b987990942161a903c21507ed48161fd85c5082145862e19160a407206c40252018d1213b408b813b061247fe08987e4a3fb477c3cf878ca3f710142c0857f085d476e10b91daa3f31ec48fc483781260a5a089c8f9106d043608981e1021947e62bd82190b1d47de074810aa3eb04bc266432b87aa0caa8f9c7c910b9470e1e891c2a3e300cc20851ef880a018c079842ea3db0cbc8a251eb8052452c1888340a3d321348f3c907105547967a282671eb1478e45887f192021fc28f0d16710fd477e388870f0b6d477610a91db81ce04428eccfbd2016099c76951d78c1a199a12ec22704b945161139144a3ab0f643d5836107f1474e1ec83f8a3a3075407f51cf82ee14ba8e6c64f0ce9472e327823b05dd12562c080f3092947262b9820d2386161c8e3c855116b22dc45a51c5842a04428e1c20d07d54706023916d005146fe1ed871d0caa1e328dec6a1025e0c628ddc6910b6e073636986bc8397072c0ee81cca33f166c8cf862aa37313d408b813ca36f170411a51b58bbe015c21051b3846646c603991af900e1f2647d87c8a35b196c33e51ab808e06ec0a451a9843e201411a51a780d210e2380c7150f191bf638087730df9469646a8808a34709d411951a18b36467e46888f91175467610f8037058e08da8cdc2c7233319b48cbc5ff0c4d465630082c10c4d464e06b81a5035e07da8c8c85f11ab23cc46a518f836a041c06b518d8e561aba3dec7bd11da1aba8c5c6e102be0d02439c87311f2216a8c4c87311f220128c3c5c9007a13d420a518589c2046409e51838b9608da8c0c6e102be14128bfc13d22fb202c3f3c8dd0fcd45ee05b887311f21f428bcc6590cf945de32d82fc82971c4c29d4145829600540a251758132035a316c57b0b1d18a631685930c511a068b681408cf719ec3ba8680a2e717fc31551718b6e199c349878ca2df16542fa516d8242047c0fb516b906e23e447444958cca12528acc3df05f51d862c0866509311d7e3af87710ec144d61159134800f001c0019158902f160424a47c58f8a205a437c8ad10dd45a63b78675120a459e48388de90cf23e443947b78f6e219a8b2c86711f2231240dc8f91035458e4348874a2c31cac31548938f7a224a8afc007000245762eb841e918f17dc3ddc7bb118d456e2fb85970d5521a63dd8868a2b317fc224515788921f0440f487b90e623e446842f787be0bda3e0c7c110f5204647c8810a2ab17642fb5153824a05228a8c8b3229f238c3ef514d82b20574014514b82b6055c01443f787b20fda8a4c713030a14ea8a3c0dd02014516034825ea28715f422684948d830ecc10883f687d3210c48388fc81030f441f4407b80f6020401446bb8d82168435d51419e160b1c81d513f9dea3f141608fa8a27b089c17882aaa2770b1c79451398a32145c2858b12a26f133c27190d0a26b048c34b83188b57077c0f381c8803f089c00f85ab04c144ce0f081e9039144c6197836a8467087c119512f844e16a41878260a25b1de43b88183072944ae83d866d20f144a682b866d20a9449e030806503ed3ade02381489d6713442718f929d633acc758802d00623b8a758ceb31d6e00dc7584eb3805e00d401d8eb2a24b0b2415f8f0aa24716d42d9807f010a00a2890c2bf058a3ea288fc20d07cd) (ReplayFast.packedGroup 6 0x4b6e0739158a5b3209c42952d78f3a02028f1d20923c6068a96ac49d09423284969cc790c7645e2968c587116a20ca967c0e725714b363ce8081238f471c2c352cb81be121294dc0e9253523be2a88c848d6323bc35851c995aa47249418c9ca593215c47352c78a821622952c2170b1947268e48ad5176e4b1410c8c6b06e24a92962c5690b194b0e0ea837ca58305dc38292bf895a14b295ec587257722d447252b98cb6456295bcc3f256b19948ac52b38ca60bba958c8b111da1fc4457884307360ec462e81750e0e0df40d187350512029c30c82da8fe7453c3f952af8e6a23b445852ada412454408052ab84de3f0a1fcc3d907f14aa606781c4a54f084c31648219042200a952c3551f654a8e0c28c96a543017c219529f8422474a94ec05900b607da3dfc7bf10014a560ed88c0a52703fc33987e311cd4a0e28c8c84a4d30064044525f8b924a0a2cdc8dd0b35493e2a78c84a49b108c28348fb8e0a23ea925c62d193948f606f8100a46b196433f51c9a3921aec6428fc709ca13b47e081bf1e8948367db920b8b923f1a900c4dd1ecd47c601e9282a3d7196c17c51cf825e1a8418d51c9969a2b540a292931e8946e639985c30e69054e1ed8152a36f07b49275193808e464a8c7c3dd23d5456e2de915a85f7089c17d51838442492a8aec3df2479455e1139268a28f08949004cb1844e32c288fc79324192b961e891c89543084494a490d806648d2485c09322ad2426162925e920f0f5c926490595422b92409c57b102524061e8920a882b0fec20a48ff87f647c241bc603106d23ee2ba91ce91f30ff48ae48f38076460a471c21f236d22de020918e915b00f48dc4305844a0c12117c21f045d0fae1e883ea85db0f5c176429984460a6214bc223052d228e10491468b0f15cc2c3441d87fa1072210c3fd08410cb61ea832c8493088412442478442091a177c3d705dd0ba61eb82e888930ffc22442eb87ae0baa11ac21f046908c610f8230846f087c11b430b844a0c2a183c225060d21661e8911e87cf0f441f343e587a20f921f1c3d107c510461fd8410881b0fec20644b9880212e220fc3fd083d12d620084b4896f100425b452b8aea14aa297c5750a5d12162bc84848a5315d429447fd90b21ff242bc85910ad20fe42c883e906b216441a47e390b21f8a0edc8b703b51fd645b87f4910322dc440484b916e228a3f0c8b70fc1003e425800e901f212c40747d990961f623e7c84b0f9d20ee425883a8f7f22b43df488b915a222a3ebc8ad0fad2256456889491c3238c470483191c620c2413c8e3104d23b648088fe908b240442248259202209245fc907117d1f0e48387c2913f241c44f487f920e21fa421c9071085237646e88ec91572374455489d91ba2272454c8f31151221e479888690ef23cc43b47d591e61f5244cc8fb1131221647d8884917723e445d47b591f21ed2447c8f9111d1dbe484876e918724343b748c192161dba45fc9050edd166e45f859a917722ec2cd48039186166a400c8c10b35076e40081da8fff1ffc0ed47fd9006076a3fcc7fd03b51f0e3fc81da801f1f0c00747bf8f7e003a3dcc7b9001d1ed63da800e86f70f4c1bd437d87a60df2296c5750a59121e2bc8486888f0ffc223444b87fe112a222c3ff088912ee20084ba9d6713ac7594fe587b63f920a5c57d0295163e2bd858e87f308641fc5265844e499292dc3db24b549ae204926aa3db17a48f65209841648228e1c79d2385488e3019222a427085490951f58d4247d28c3c3fb230d46762e3919ca36b0ff48da517787be45da8a4c56722910be61ef82f885ff0f7c17f44998b021262155c22905550abe11482ae855b08a415645378afa14da22ec40708b9124e2c084928923160424844978b02125a19fc3dd067d0d0e1ee8342868b0f741a244c5881213121ccc3db07310e4e1ed839287230f6c1c8425f844e097a12dc22704b509861138260856308a4158513d813a44f218ac22b06290c661158318899b102426644c78812131a12cc22704b114262bf85088a0f15fc28345058afe141219ec3dd06790d061ee83408d830f6c360431d84560c7218bc22b062d0c6e115831a856708a4159442f880a10ba265c409099514062bf85008a0715fc28143f387b20fca1fac3d907e90fc61ec83f0a53719648a1453f8afa14fa29dc57d0a7514e62be85388a7b15f429e458b8af6162a2c4c57b0b1116362bd858ca4f7101493d52638812498a922c229248948461089210a30315fc8c051bd845646f28c5c3dd23154a667e384f51f6d4a5e32d867ea52b033c90951ff822e0c248ff813ca52704d464248f58222018412e47ed91ea1fb217dc25904be178c17d529185ee03bc07380888ff71fec0ed528f807a104a946d21f08254a2e2d486b8903323d440c483d91ea20f2944c06103ed4a1e8b58308a50b060c0e152838d5a104c477c86311dd4a0610883f6a4ff1fa4477527d8c5e18dc2db51a780ba469a93dc0690bd210ba93cc0ef01d600a2209c3fb082549de7b89077032e3c8a93acad90ced132620484c89eb713b42748f5aa4b30f7c07391769fcf138488547f790b21fda7f2c71507253d2692c8fe51e92136c7f34bbb8a36145c2868b0e95b3195c32a85b695432b645dd8aa3069a2a825ddc35906a62eea56cc35b06a20d5c56c527380ba)) (q (ReplayFast.packedGroup 6 0x31ac1da8c5d15aa0f4c0ba87c302ca067a366cb4d0736036c60288ef0d994c4e2e69301807e4bd6206823525cf203c432523581ba0a2c07f92151163479c3ed40db8152036c31e867a908322c45a648298f4620a2081d14b0685036e42080db0205314e0708486908302a442089af8f464c4a458cad5190a05149804841873632845a680a9077e31ac52a81ff193a23bc32540a9994a2d3497a8c9d01520f3c1e68c05108232843d78103116229543d78215136226b4043867b0cfe04448ee810d0c7218c432b80e301ca032c2db82af266e00a24d5c71f0a7d22c62a987951162127491a48b1815a08041cd8587116222cc3f8914f23a121062a9810307361b3452a82151082126c63c88b9810e4c92420c39b0aa6188c3ca820125ce161a366c201094202b490491b7116607548a780fe8193032405e8028815302a49958ca086bb1c1c0ba83d30aa61e541008573115e22c442187f111da0df41bd81a103461cd439991b9011a180434481170c4e234440d811311760a5c18486cd0ca222fa054cb4d194a4bd464e85530402040c1cd80a918d60d74325c4a1259902a608180a906bb295406dc0d1264d02a61d88c5d0e0e05d41e983e10aa61e5410085730206098c1cd89af135612848db9209015202ac45788b11172210c3f888ed06fa0dec0d08735245646e43008689022e192c06d884111d21ab409a835d20c1192e08988bb06121b3432588be81b708042b989af13560d7c56a8c53026a053c35687fd11d2036c3da52cb8c9a4b2a99dc0dd2673020496e80fea66f1c640c3831307314cbe327932ea66b039c999c29b22b14cbe97492c90ce54bd697a8ca10cf618fc8fc83cea5eb4bd452a932f19494cc6226818f0a794cbe3c98b4d03fa0e6c8fc8c6b25d22154427884b0fea23b45db932d95aa051464281350aaa3dc297ac21725ea163c650532b8c7e19ea994c45d08ed4bd610b8ca5169a040c1cd8793264e034460283cf0c46204c2a0855d15aa325c0fd870525ea1cd4481c7f712054c9e043810ca46b48d463c532581d20442788c2c71e214c8e0be870d06f94c860be852ea63f0acc16d531d81ce490a647c423191e142c64248fb887e113447d8c96a637017412e410382064bf298cc65901d245e40878469102d4c5e15d8ff8a62b4abc2c351d1a3a2068a414c2172589040e08187ad10524c4e2b48588a623084c2b6858c905347e44144bb78a82157464b8c8502ee1c1429681a109c21cca414cca518d61e5c08187ad176e0e6c9858b4d03fe20a4040530f830a14f2081d2fd02064c2e2b582eb8426162a081cca102061ec43d18ca50eea0e6c175930998d64c2c5db42eb969a31ac0ff92e910aa212c3fa884f11da0bac9878a55093e31e42c581e12612205a987cb4d18d607fc974885510961fd442788ed05d64c3610b858aa61310fc2268c9725ef05dc2a692e18e0a14ba175c5410aba325c64281770e0a14b40d084e12455040e1cd8ca102060bac1e083bb078615bc63592df0f363274106808110aa213445a91e725c229542509209190a142c27184e5099e150c64790832152428464b8417097a1af2970cca1180a3174067820f25c14b1e051847485d70bac97e52b7889a14f28f1d1a50c550bae5db8ca105d631ac5a681ff07364ba4414c8550fea2b541b88355258e4bda175cb4d02060e6c1df83b52612327441482eb194231740ba8a55180a02b447791b6a3930a2c81951b78402478a175c39b176e47246508103077e30141da8c5d2612327447782010f3205d42c388b1116a1fc40d182c705720baa414c103169a4c2464e88ef02060efc60283b518ba0e6c5db91c919422d349848c9d0942295424d8c79256e03a410a82010f3205d48db82eb0fea068c053810e85d720a4419884911ca0b341be80a70ed2484c3388c3f04d20baa95bc0e905120a2c95b51b781d22d3462e8175180a26b430c82bb058e068c3f7884306fa1c0c3868c970ac6113424984790a7a109c0658189236d4c262b492b184321632081c39b194a040c9538c9d256231ac1069309249e4b32985cad506e20d5483053099942128424d8a5518f24c1e067820f25c54c1622880a4a56332846528103254e32741cd83bd0766301462e862325624b0c61f8aa114aa493c3c992e724114b0e383911f0c9e0a2c46f91e710864b0c17652b18422128424d8a5518f203a4925c0cf021d040e6508ca50f260e6c5a6924b020632742a982010b0e4b349738c6b0c464ac46024103a4962d34650839b23f231ac974885110aa1fb43f087f518d607fc5db92ef15aa0dc452a835500e24bdc0818101033207640b8530391ca19d2980c1351ed9492e92583cf25ff47e497ecc9d25074a0c56a52fb831e1c7c29e52ed8846124a925cb4d176e3284652839b249631ac0ff92e910aa1fd49768a550942327456a837106aa4bdc97cc55519094bde1cd906525eb157464b8c8502ee4bce09a81a0a5db4bbc64e849b18f203a497681df15aa144c64792f18846125c3c18506a5db03a497652ef842e18b2925d24b14aa12848fc8c9ca4970854068810f01d231e424d924aa5db034408752eb8402161a974c1ff25c94b9e45888b311da238439a87690ce54b963cd80808207040c0388ad4a5c703a408752e1821e03640738c3f0c9e0a2c17652df8426163296ec7e110a9) (q (ReplayFast.packedGroup 6 0x4e8624a924514a94e7e22a818d0a794e662269398a5271e4c0fe8623015a4a4a9ccc7710eea4d3e29e81e9102d2d363b9877516994cb648181a2a613211441652ff8b7e104297ec25d06854ad60239174a507240c39951f7808e035a650c29d22b132760bb852c98f307a429e47c1890e12142eb87c108952d3612582fd03de0d0a52ac0f3256926c63ec8864935b219420848fb8f762172054c8fb169a02a497e867d84264d3a054cca12506295433e8c7911f6083c5a680a9136226b406791f703960724021807d02fd19f647d820f169a19f424d858b19394a0e5a688fb0cfa12841758c9c994b108c24b4c6b80864a740144bb7884612425a6c8fb0ad64bf2550d29d011123ee5a692ff18d64a0c64e8aa111f6085c2c687a3176e329297cc1e902214b4e1d4939295432a842b492fca56f185440b4aa1969a4bfc63581ff194a0eb49cc92fc91f723ec5508a5501524adc65092cd8f4218ec3ae877d0ced4ade33e84a1193a325e3d18588991f1c4c95b4aa191f6295433e8569193a128465087a1154123ee6528a5511f64cb45a64bb7875a4be4054907691f723ec64e8b4d25fe31ac0ff9361109e23b442a87f510961e5c1d68bb691f72d3497f8c6b03fe4d8442a884b0cfa128424e8553194231e432c88fb191d31762138492980b1fc40d14aa18cfa12749694841841a4b3233ec67d1082083c05489b1135a389c7119073261230145508c6b07560e746528c5d03061c541ca9249273e02ec0638c97055e039c08881f7253a049c014539f8e2a060c1ca820f021a070c021939d8246051a550d309180a02a4839867d1082083c907920707ee32946508771074a188c62e90a703060e5c30580cf15420abc071810ea61319f442080cd021a4bfc0439308a737167c2d786bca7130a849c45399a6c21e5c42a884f10961fd44768bb6a72f4914239539580e204029c9c0810346493e3fa885491df037c07f467d81524bfc635867d180a41cc1d483ab073a2d346528c5d030649244778099192e0abc92793918cb64e3e3d0867ea49f19f497f8c6b14aa493c6505377a5ce104a927c0a9180a41cc1d48b4d073a31740c183ab194a49244778099192e0abc0539311193a1e7492792d10c3211a424a8c7926bf19349acc0df25254b4661f9072992f182c61fd0a7058a3ef2477cc050152239e8398f1f05863ef233ed2ff14aa23bc06a8c6b0cfa32749888213015241cc65283a118ba15ac923467d815241cc635867d187e4ddc62e83a1271e329233ecc6b0f3a3c7c92780a901ba239c6508c970f4218f433e82dd0c921df4144875d05da15049684c979e3e493c4738ca1015241cc652863f214e1cac35d90a891df2d3415a92ff18d6295492780a920e60eb41cf8ca518ba4e3c05388ef187e0a6c819924903d2063c0c59159192e192432d865f0cca328422e8c790f36426406f8441244603fc949881b0fc22344472862b0b7619d2477ca55169a4bfc63580a920e60eb4652839f18ba4e3c0538715249e4d748a788b311de32743d1935f194218f49ac48ef8f3a23bc2c3538f81521914170538d8cb24d229c5c25527130c3401452078f5e481a9a8c17526a105fe0bf818100514e1e0c381f6a6a30e9c9a8520f842a483a9c2c18503911ffe8a787fea707237c3395381830649229bfc5d30d794da632780dd110621fc3f1883511be4da29bec64f01ba22bc45991e7229e23849b4d21526d203fa9bdc7730ef61d729bcc7d911b54dde14d82d6a6eb0a2c81553738db21e329b8c65309091a6e34d878ca6df08449b6c7af07ed4dae32982eca6d30b0433953678bee4d5e3dd8806a547060c9ab47c18f822002927c0a90412082c63592171939447e30982b295ab1c741cb48e7a23e31ac3cc864f014e2b54602924f0ce6237c47391e710ae485415e92d6a49f0b2416092d723d2485256ad11f18d61e6406e80a926ce48249278ca515aa4854144864505b92b5641991e70fc2213408091c302de2b5288fc7992422329488f80a726c6188c06a8c04a23f484465282110f3202a4951920911664d9c470911f18094a8e05485410a8a4a8c0e453678c9e22bc45991e711c2485433982890c320b729b2c7b5100a08da9b1c0dd0c9e4a4a9b0c3ad0f2e02029afc0a9242e31ac3cd81fd01ba193c99d935d25260ea43ed8619180a479c90a828905b10d760fe935b074e0d729aec0dd01fd4d6e2a987950b0d473645988e1229e22bc8f380dd0c9e4734483826f02014d662b4875ca6af0a6c99993558efa0e5a9a9c17526a31c1c1be534f8f5a16329a6c60b05594d2e3cb9344991f323c24853498f5e19fa9a3c7ad254d4d1604093438e6a4d06476884ea67f092c1a181ef22ed4cf6145837c81534bf498580a8a6231e8c98853318ad6084c40947d3816e17dc3dd87d2a5ab1c4c958c185256d4abe3cc92af241148d621f848481b702b491a40a98152036c94188291939321617b82fd0cbe0ac206dc0a901b632840b2c63b0cf5036e42080a902ca32745a680db180a295405681fd0736127c63c8569256231ac1e28ad525d21c546428855266204d43fa8c9702ee067a958c0a902ca3274366c5690f464ac20b2ca5501521b3465087a125aa295405486cd19421e8431d917918f2037c0548573169a036c60280ad03fa0e6c07f87db0fba453c3f8885325ae) (ReplayFast.packedGroup 6 0x355c7098de5056a52246e78e310b82523c208885b10ce362c6b38d5d057635e42348d6b1ae2024c6cac603090211226c5c865101e355c6e78e3104ea238a6abcdcf007e00dc6ab8d911b16384a6c8cde5056a52246e78d81057646ba6c5cdcf007e37946b2c46f08c6529c8d74d579b9e00c401b803f1c6217046f28d571b2221c4407823104c609cca198d8b08de35926c8cde51c62373c01894a9006e00fc000948f1b22395c6c684691cba538c7304d919bca38c46e78031295200dc000948f08de11846c88d9b29c636526abcde51c62373c01894a9006e00fc2e08d572866098c11888070f763614a6b94dc9aaf373c0188037007e38c46f2948f1aca355c6b38d7908c635c48af8d6a9b17355ca598d8aa9c7120420f54e19b9e00c420854df88c610da8afc481000e458c8af54dd9c26536e2378e36a9b33794a478e18a9af16ec2fa866d1c4553562eb85f4a9a702dc9bc9172a9a3458c224481f903e1f5ca3051af9bca0ad4a448e131c6e37f423782b91b0908be8d7822ea99f1a5492b54cd87b60f7ca6354cb8d2a16daa64c033082647cc03954c785c20b5ca62c60b0565530ea2a8232900321bc40048218c0620849114c0986a60d64604548987b60f741ef82ad29120aaaa60c7cd29751fe641e87f8a97f50bc4158906a97b218434488dd0d5950d6a1a8ba8a977015403a540f8dd602a20b4c03b02d209c4a0754b98b5e1ae2a5bc69524b952d6008801b028d52ce13e9432a9631d4435f54af87b60f741ef8e6d862e0c542d4801b04c1390e1ed83dd1cda519472154ad81320acaa55c08d016552a6a4783dd07be17542eb826100ba359aa53c78107b61e2c1ee83df056a529c2d3861704c2006415554a787b60f7c15a82bb055a37f2a52c61501460acaa51c03111c552869ab85f4a9371704139949aa93f180c22451a98f6a46a274cc4811d32148c74a4db79d3206646db549181f6388a449c5bd292121b6449886ca93b1704a4dd36711c552662e58234a92f46bc11954958af203840ed549390d21ee2509ca13069a2852a23c117288d52463449474a91f0f741ef948d8bd201a4130548b807605a4a2354898b4e00641305487900a203440488670fae235422480b3093e189aa42c5cd007e51caa41c16f00e951c60479470a9034ddc11b547f8bae1072a3ec66d0c4d51ee0498603089551e63aa81c1079551de4318412a8eb1ba427686aca8e7515411b5471901a1f5c05b546f8d2a1ada18ec3db07ba04bc350831c99df51740594caf99de0d4c657546d906a230aa35c3db07be5122606cc1906963032a34c3db07be4d32a33c13b24fe1ab2a32c697062d518e1cf8c5ea8c3023405b545f8e461afaa2ec7d51011516e3a886baa8b3515411a545791c6515640688630821514e0de8eb6a8a31d3c35d544f8d2a1d3c35f544d967e2cf41d08b4ea8971ba4054544981320aaaa23c13b22fa238aa22c5d700aa1082a21c03b027645f411a54418dda02a2a1fc68f023a12e2a1ec125028d50ee11b86ad11ba202aa1cc6890d5950de34a926aa86b50d41a4834f158d50d654f834b175950ce1ee83df2863017412c542f8c9e19ca1e9c3d30e0e22fa9d5c1e103d24eaaa16c79b2857082499c5429807e1034a13d2e704655096114822705f1508e2608508a8431e9c33c469b8d3e1a6aa0fc7070e6932860149279194108be01d822ea83b1eb4952541ba2b20bf414f824f0b6d50663b98506a82f085c2c7541583c2205a9b8c0e126e1504e3b987830cf15046067820f0391503e03a91af046950360c7871f0a75502e07180e500514b163d192c4a5bb4b741f554078ad2501aa04c2191025501e3d1864507721d72a02c6df0689500e3ca85450b0d50061de83f691df082c24e88eea7ff08549fbc36527ed4d4e1d7828b26a54ff62a981a297c7154c5f153fb84e23f0a9fcc5cd08254fde3d591d2a7eb3b3483382751f65470604c822923814fce2a6854b1a614fc61a9814f0d8e0cb29f7cf25058e3f0a88ecf15058e3eca875d3ef21d61bb488e53ef8dd21bbc87653ed8a2a146c68e53eb82be14229f4c54515354c563829314a7cf04b409481f6a7cb1c142a4922aa7c70f6c0c181f6a7c3060c1cb53df830a114c29e52b799fa127453a4d1794ca127466b4a85855e197495b4a81819e0432534ca691aa22a1424e8d1694d329a4250849f1a2529a6540849b14d14f7633280f3092d4f6e15c8dcea7b30604982c0ed26094f5e7da8f17057240aa9eac43105054f4e1ce932385164c8a9e8c431050d4f3e0d8916ca79b0df49e58080a5af0a2c1ce870d02fa4b5c1be93cb908a213a9e4c099278f182c15748278c9e0e7414582cd1046209c8f3885305da074497253c5a3d20bb29c0c3bb27014f0e10692d6a6431c3499052d58ac64b523b2c28b073a0b34411882723ce214c176876501014f062b7875ca77f060c92d53bd8d2e4dfa9ddc6970d794ee610492150f36479c42683eaa70702b477a53098e1a4c229afc8bf270547460fe87e10fea47428a8d15101fd09563cc820b26bd03be077825505f91ffe3ff80fea76f010406b53b58b9e1ae29d9c05304914e8e33293a2a7630bdc0f78344a75f184c15853ad8e0a1cd29d5c0d503854ea60918314a74f057c28353158f2a4c529d2d27905f94e8e07982fca6130a2c90a930906f9)))) (q (q (ReplayFast.packedGroup 6 0x51542bd857f29c63482a2ac57b0afe5152a79c57b0afe160468094f18a3233d2a77c0fb14e153b627c848119e953ae02b85df083d53a62bd8c80a9cf15fc63e54e58d0e2c848c254e38a2634baa70c57f0afa131c931801b0b5247eaa6ec8771cc1536e0df8144a2f745ec22547bd8f7a2182a6cc49b1a4d1f9e3f3813aa9af029c23a54c58af615f45c08d2b0a8e34c2a59c373079152be2be8581295b028c30a845ca953048ca53c69706351f9e3f38861081d525e3918570a923006406b548f8af615f458b850b16051cc69a08730a90f15fc2be91f4a9030dfc1e253398096051a93fc3f706d52c8693f86ae9637127410580df26712a5654a8b21162e154c58d4b218a8e153459054798d2e1afa9b5c0e126d551de2bd857f0b022bec587849b162151d644c885c94db15fc2c08cf5093a29b29e2c0e10ca64f12a39c7890eee19e295dc7990942482495d8674a8bf4d043995457a92e01e26b8c8650f9e35c4a5d54558a3a4fb2a27c57f0afa4fe2a13c69524c54fe609284c6a3eb10248fa53598eaa06fc2b84d7190ba1eec43287cf10b61edc2eb8d711d0a01542fa80730c9a080c9ac4d7f9b2649ec6bf4b79970215145bc53eb8e3e063c1cb4ae7875a0e9c57353458f2e1c149a253e9844e0a0254aca9527d22a5a9d9c7a70dfd1c063d08700a75323ec2fa53938dde09b42fb53778b7a51d244ac7e9112a04ec28a84b8848f015c12352f5858e23ca8d7c599097546a604785ff290d4636305918ca3434684a3e518d86fe0ac28c3c6e90a3d458615785a704b93a9e2dd8d791d334d5c1194e9587860b82747c08f016539860478e609d0b175c02a841e9cc317fc2244d578bae355a725c601058248e26e1c32f04bd36de2ec93b29b4b175c2fb4ca7865e0c62621c6e127d53106217805f0879302e150818b07210a4608e830b052208da562c52108951efe01f93f886030b541ed83d928f108fe11f8e128527172c344823506120a460898804847f2b146e78301047e3612121d3610f86213211fc23f1b5a13c427a8242848b07fc9c942439c7a3694716423f847e37f4120c2cf28d508fe7048dad047e090c71e423f822e173401f83fb003e08841ed83df0d124ddc4798235056a302c11f82410476310c14882930f7d090e2e6803f07b60f647428243082621944078e75056a0aec1e387511b85090e049801f07be39846db8117048a302c61d85cd007e0fec110823b048646a2605c3db07ba0f7c6538c410516302a6dbc3db07b236dc7254e859d2a173401f8e991d0a3a3a74cc3db07b236da74ace6108d238da122c5cd007e0fec15a82449d0b0aeca404d8d823a363273ac5cd007e08da730c2bb1cb9091611b8245100939762e6803f290136961ed83d903821d4c1e44d8d8d1e12ea562cac51c1936063a783038b9e1afa122c01f04420f6c1ee83df189a315c61d830304892b166e78ac51b1a00fc2e69473056a0adc1628d8128d23692562cdcf06022b147094e4382d601d26e3c8631b63173401f8410958b2b141ed83d918ae318c1ce839f17f603545a14ac5958a13ac6d84d958c0218aa562cac509d636526d5c3a117ed366e2e7944e9b2b173401f8dab28d636546cd82b51b8617f42cf85af046e202446a91610c56517c6e34ac5856e36b41ba83db17ea2b1409a80d5167923de42b88f690770c2c401c83b1005304e1d68c129c07186416c4de58b3e52e26dbc75105aa0f1a65dc30928ee20e2180c3011b9d0c761d38cba86030c0418e85cd0b96390a18ece131bca36b46db86e3063a380c27a918710c2237435686871c51380e7018e3c9caf18043134db7863a36dc26f84f51c063a9a6dbce57260236dc00f4e5787ba0f641b4803f04c64bd2701c3db07ba5192700c4e10d0e46326f2c3db07ba4ea2122c245052a22ea6dbc2651c15366e1ed83df295936561ed83df0c1652b26c8c2c70465362e0478523089535c62eb80550bea01cc24f841e803f007c70494af1bc9359e1188d65a34a189a6abc05529c5007e6e78e310b82087c6f2948f03e21e040f587871aae359c6b2801f08c611b429e94d907fa175c6b88233100a201c3dd8d8b1af23a142ff88bb0d061a3c74a85070989362e6b394db003f3794a478d71003e38626b8ce311b9e379413182751ae1007e718801f1aca355c6e785c10466201c3dd8e231af3175c6aec66d0be9007e71b8d8503e6359c230846b1aca355c6e78e310b823794a4783dd07be007c11381eb1aba50cc02e804504c6098411985a7100a203443387d71af202940148dfd011a51846c58e751d0a36dc301812508963a642244d8b811a3794a478e191b2a38726bccd6708d635946ab8de507b60f7ca4482d10566022c05b8e2d033a38326aecd651aae373c71885c107b60f7c6b08275292208cc40687d7295602cc6ae808b298935766b28d571b9e38c42e08de5291e36047008d5d1c06015413a80fb236535966b28d669ad701cc92885f49acb102c6e78de51af235946c84d679ace35ac6c28d799bca0ad4a448dcf057237f26b5cd571b9e38c42e082371aae373c71885c1101a218c2088e129acf384c6b38d571b9e38c42e08d6b04ea509ca704d6b9ace355c6e78e310b8237946b5823304c635c6a198d609ad7373c71885c128a9359e6ab8de51c26359ca1982631b9e38c42e094569acf) (ReplayFast.packedGroup 6 0x509c27384ed1d592c4e27384d51d4105a613a85c12916002c0b44a6d9c3616042bf927b1bcd28ae27086ac8bdb06ec0a2404d8bae17640268e5114d901362eb85d9009a509c6f9404d9bd215ec2bf804d1902144c63e404d8bda37a45158d290bb2175c6ad85910baa00c413a8235101a1f34026843a94572c4c2eb85d90b2e17542188ded1cbe09f402e8dc3063e3914694811d061220e43f48a2b021636bc6bf9273178b033c0a24a2b807604ea2f6cdfb1bd2175c2ec85910b2e16542bd857d23f628ac5e284bb1a5236fc01f9301190231fca2c85ed0a8a525e42f945591aa18925e2c5910b2e15ec5e251fb8af647ec5e2c119007a2f14209885b111e12e42898c80a3f7042c6d78d7f1cf306f40a24de98bae176473c8a6d284e37a46f984d11bf539e62eb85d909a613b473c8df29bd3175c2ec94271be61354267810b145611b46bf4b138bae1764589810b1afe47ec6f98de9099e1344515846d1bf537a62ec85d71bd21bbc3c287770dfe2c26a2a8b08a3f72c4c73cd44f1b5d2c4e2eb85d91bd205b43c287770dfe1bbc2bd8b1f0afe2c4c2858b089be715fc2c08df324f639e26b4c58118dd01368fd804d00e9356e2bf85811ad249ec6ad54598b221042728c6a50eee1e1437b944a9bd315fc2c08e5124f637a291fc275294535fe2bf85811afd39ae023939c9cbf09f49324e5b84d209d46ad4d298afe160469444bb897637426f7c099055d37ae2e794b0897736bc0858e3527da37bc6c486e3289e11a423784711cbe399c7358523247e11a472f85231bf617042bf85811cc6120472d927b1bd609a42fb88c5119e219c447880f046a000c002844b0b32133c25d523f8afa16046394df199ee153c6874def9b5e042c71a840b1b1211a491f826908e238bc6f785810afe49ec2194defa89e15ec2be8df31bde37c4291858519254fb6054857b0afe4d669ac93ed15a14d66288851d159948fe2e09239807e51628d0c32f062d3a4662084329c7723142f84e11918a38163db91b49b8b3a442918ea490770474347883a8217042c6e84d7b8aa634923fbc7f7118512be47d923e8217042c71a8e111c7612bc6e28dbf1af6513c7524dbf8afe16042ec85d71b7d35ee2be8581043e1704a578e051af646842fe845d1bf3008400981469af752bc70280370b821f4440282331ce6098c1348d7b1bf249cc07b94aaa343100440d88bb24721a3c34383731c9a52a475744af895e36ba619c32f04b112be71d810b295e38447028e35014e1e243bb867905b612bca278e2a895f087c2e086010afe16046198e1b24f6379c2ec84ae986718042eb84af9c4e10042bf857d0cda468461684af186538ee0858dffa95e37fa702c2c705723812708c10b295e384415c8dfe9c2300dc71a85c11c7621942088e109c7715f408585810c121174010808b002600dc3ec80b7032605046d74e178c760f3a708c10b08c2385a085c10b1b5e374470880371c6a170470f8e3b058e46742ff808f292d384601b8e350b8211ac70b841110ca203c9ac95011c214d662bd857d26b1540616194f8a9ff048c0a05367a6ce08caa7ec48129d553dea7b885ca9df16ec74f8a6d233253b624094d791a2219c73054978af615f440688090fae235405b862b2347064ca4b4e7d8086499c0a34e738b82468a6e5c5c1046536fe740927b1bf135de30582b09a5317642eb8dcb24f6375a53cc7d9016d12c63a986be8217029c0f281ed021612c46df81c51b9238d43bb857b0f0a1bdc37484e51aee34bc2a38b7e8963042c25894d71cfa29e4a2787770f0a15f437b8e730a46133c6944e738af63aa42728d2f0b0a3a5a6b9cd73086239e253cc4b10216535c73e944f0af615fc2be8e731d52133c53c4e738dd238d26b7cd6f086239ca73ed44f29f937ee2bf85810bb2175c6f5927b1cb537d6a278e669aef15f46944d018a4e149494a4a798a4634942888d1a94db15fc2c08dfb24f63a0a258c10b1d5a38d4a278ea11d1a29b473584d3096129b6053840b08e928ae2bf85810bb2175c6fa927b1cf9042e08594d6935b00e405b87d58fb226b23e5c60b0c8d042ea1380a71c6a15ec2bf858108f253f43e58ea11d3612c43ea810b086239f427c84811a01042e74d80a703ea15ec2bf81e50afa042c6bb80fb14fa12b453c47d59d36029c0fa857f03ca146428587d51cfa10c40858d7701f628623eac57f0b02120457d44b19d36023c1ff857f0b021f5425894ed1cf912c674d80a703ea15fc0f2857d0b0249ec2188df5021635dc110805304de29b401680fb00e629bc3e384b10f691f5674d80a703ea15ec2bf81e51a3a13e473e8431021653bc6bb47cba84e029c71a81f50af607942c094ff1d2e16143e58cf9090239e4218810b29de35ca3e5ce97011e029c0fa857f03ca1604a8084811cf249ec2188df3021635cc029826f005a03ec0398a2b0f96152c3ea80b0aa0315ec0f281ed0afa1604684854b0a922dc468a8751039153fe26794fe945715ec2be8a2b0aa229f2a7fc523291f15ec2be8d250afe346c289948ea9fb029c0fa857b0afe07947448e8d1d0e133c2c28d1d09f239cc218810b29de35baa7dc54f193128ae2bd81e503da15f45158a7d0392153c3a88a7ea9f3170401b82369b1b148c6c654f78f7617c2a7ac123063553ce1979134a9c713e424094f2a8ab)) (q (ReplayFast.packedGroup 6 0x320aac6c7750f061bdaa94d529166d562e1258280ab13017c249524b841e492aac3c55d0b1132e61ac834b197156160ac84caa35f00840c091ae8f93079c1a2432b829e0caa3dcc0730f921ee2ac1c53d0a6e062492b558187522d2a8e3c79d238e2162abfc24b06d50cb641e832caafb175ca4e4d1f8a26347aabdc03f082554b602a952d29a955e68b68160aaef032c8a54c298a32147461454578062515aabac4230ccd55ce09581f6a1d31cbc39590e8aae3063c0c384ca848f23144088246aadf057c1a1556d8efa1dd4ab5c3bb0eb9530e01f94c2848f177c123556983be141aab3c1c11ca154e6a9c8c2eaacb04acaa0556383fe0eb44805561a7ce132aaafc49b17394ff601b94ab28ba08ca9d6c177265a4eb28c4d18908951fde2b987f727f9557627a8e5caab749ec8f782f698ef14fc2b84a5398ee294caacc49d193528ee0c3807a946b28ec51a9557893628e2aaac06504bd54de04b9536aaa707042395551891a11caaa7d1cf0689553602d850897cf2ab45f9851517cd552e5568bdf0a322fb2aa4caf519d6146466f5547831e0e62a9ac06904b954be032953499d303aca974cd599aa12746744d519aa2551664d851d15a535466a88b230a3234caaa1c18f030a0f32aa0c381063554fe363814f252954f602e805b068952460089490aa772aec2888ab8aa73147428a8c2a985f2afc61b8513185d54de0d580d6aa4b011ca924815902a21bc8da5535866a097aa99c51523692ace1a68ab299771a2408b8cbaaa630e14158552f81320bda084c1ef021154b69288072aa5708548e95529826a2feaa93cc0701521aa45fd552583760504a91c02101ad47ce06783ce81731f5474740b5973a2a742898b9a800702e400180b491ff00cc47f4c1f893a307a47fc07323e623faa90c0e705ed547e1798666aa3b049c18c551b8d12497aa8cc1130615545e01c9515a7521042969c12525a5544e2ec85f4aa232f4c1d78b2caa1f045c67d4b2997462ca41d68b94aa1b027c157541b85e60ab241dc4011075359e2e38d6685231a3c148482187fe2082650d42519414e2e91d941aa31f08ac9c545b38b66463aa6bc6d929ad379e01b8de6aa1716fc9804d5d8b763572a84c039082151f62dd947ca62b151498a54298b9a50a2a23c03b288d52fe32794bea7df4fbc85c4255893e09529fec20127f94cbe3cd932ea5870e94961533b84124cea8abd43322ad350627494e297772eec6a04ea184163a826dfc5471b7d364601b8d90aa0f00ec11a528f8b7e4a3a380c3db0e014bd610f92f49af316ec6bc51998b764662a4ac3d729294fce2a393f2a5470edc951464b8416192a960c54b2581472e1eb91caa8471ebc8e9528782b64a1a739c0311ce536de1378db6a80f1b64a1153df8e2a501a9b0c56527bd4d6e0ff9360a56308049ad4c8f8ac6323a913c56525610fee1fd9226921b0fec4864813842a204a42cc79d10b14f2616993c8a29315f48a4550583ba07a40875503aa0654144e9839f12bd54161d083ad12a1540e4e389e3074e254aa80c22b045253be1e383cf29cf060c1cc54e58b7e23fa6bfc4e11afd538e2e48412990b321415554d78b6a16cc8a680290856141aa58c45101da124a9d3c6e1274d4abe2a992aea8030844a00432b8d8e0caaa51c099012a4562a45c67b08de0432a3bc1850a7551660f381df03894fee306845ca5a7159426552bb8f161e0c2bf815d0a0e018e03181f6a50f09441a151fb84ee4fea8d7c1470389466e08b8de89ac3007c1338d60a2ff1a6c18d51398b0203a40fb4a0d83fe08241028a0c9a8344e458f91390a1e35028a8c3bf241d3ab632e85b69d57157422693990b1a07740f0853d0efa205a750c0dd094245449044e9b84021e749694ae58f3a2b92746c0df093e19342434e8581320ac2728c7750efa1d5a722c79f0ded386e10b810e9c0f193495d4df389aa13b42758df31cdd36fe0bb8dbe9bf7082c24e94029b7f08040d14da3869a0d2c58f4d7f80765392688ce93295e381a67dc689061112ee6888dbf284e29b43c487770b0235fc25d8d9f1d42042c22f846b16263a2475286771d2e12043368cfa897735fc5368d111b7e13e46fd8133021612ec6d1947308be36646ce94e328ed37ee53684f91b5e2c4ca734d7f94da34446bf84cf09f215042bd857f03ca07b46fd8b77038a04cc0858d1d0b0a36726fdc4cf09f215ec2bf8dfb0a8e34726bfc5411a22509c2bd81e503da367c085819902662c4c0e28d7f1d2d34466df942714da11b423187890eee15fc2c0846f0cee344474d8ea11d1a3aac6e2c66d090213e46814d118f121ddc33b857b0b02386c6e28e451d12344474b4e458afe13e426785231a3e19b47434e1b9bf61e243bb86770af615f47528e970cda16146a44dfb8afe15f427c84cf1a3537cea138e669bdb1a5c35c4de9807645fc11a4de7858e3a9a5bccb7916f5370e90f813c94e733ec696849d14e5362e29191af1b1536fe536841b086534462c2866d090234426bfc58516f523ce08b8689250e224a41bc21f11e6480c41b4b1389d635fca138b1309aa399a6bfcb1309d613b47374b1394da2c4c235846d08be35fc27684d51b7e509c7498da91d5e0b1ca774dbf8b82367c7448e971d4a1204a6b919a9aff13546ee84ed284e378a6adce851a5321bc4064b139626) (q (ReplayFast.packedGroup 6 0x42dc82988f31ee1524e02e963aa473155c454c8a910bd480602b94929edf173491c4edfa4022e7a358c5c9007a13d43584bd19dbe3dbc5e8564f9e4a09a47835025a04a41e2b26d64d1eee13bc7b3564d89e613c484650499f7a4294134900aa04b3ed41349002963f0d5c58f4fa59e224122760cec11f4a09d41339024ac97178c12d46718ce2586a68fcd1f160e142c5884d1f8a32347a95ec799257a19ca7c9cf932c352f962878be4ac932eec5538be10a3a2f72a8fc5e32a3d3c46b2482bb1e21592677f82c11f592e865ca8a9d06b22e82b23d13f05764502aafd2c92171527e16082c91f554b2676d82751f894806aaf8b968ce34b24338511ba5ca3e4e96492009dc3024ca4f4ec789aa139c88d4c1189da13942698f929673305459c839f18213b067638ec104d23b82598c54316611ac635884109f4b3fc41378fa4ac8b309c612849b1839590e11482d8ac8324cc4b6851312e109c61388ec2ac7f11b43ab563d8b9642f27fac5c50b7e3fd288ac5c10b8e173488a563b8bc60972b1cd0bd09ea3dd2a8dc03f2a3558de2ec963584d25272906d20d0b96173484644ff89fe14fab14c2672c5158ce15d8f5ea55742342768f66a03b011c8a94ec5a03a3b647628ebca03b40749558fa0a03b09d413390109fc33b641398ebc9dbf2f4427084f521093b1613a82691d851abe34386ae9d7f3f8476f8ebf04d23b127f0d01d1fc209bc7d1501d84ce09d480e487390e61122b18cedb1d7a0aec764562fa14e0aec819562d84ea46c2b15d03920f20adc7e14ca9873e32a24fbcbbb13ed2b6e1a68adaac53014c8d8562785e657d28d8c031236208d2b12c48923ad27de4fb89f50a2227c2b02c22b2c09588e01e84f524bd478e16391e294cb1a84532561f9f7a0b1c78f4cf199e2587ab10cfc320720aec85c5121a05a0aec7db502f9f720aec8174cf1a24240ec15b8fc4952f2a5c678561fa05641ec15d8fb49813302455a560390864f4aaf4d1e726d532a60ba824495670d4c6544a9998122acc55f4a8b95162a62aa4c84710624daa576d5492bd22bb2678ccf12c05368e79b904305723f8a545c35915152e466d18b9106b22b82ab0c78b0f125582b0ecf9309ba3e1ab0dc79b07d52bb65768af0ac333c943758f288527045c14952018f3619ca7b7d2011edd19c63cd8670ab87113424955778f3619c496492e4a7fb02fcabb4ccd85724ff2664cfe52b86496a05ec29d017a0b6a54bccf1040a07fc54b4b5999920e841d68b58999333241cf8b8c96a70a6c0c183b7072d2a665a9834b153132de09286a29723368c65b4b5d97220e841d68b5c97232e441cf8cccaaeb1784aba4cbd8f161e2430782b3197a02740fb56178c7e5802b0ac22905ad092602b8248ac270cbc14352f38aaa4bca1f4c3e926a158460ef858cac1749b42db50e3850e0cd41414a25840a07ec51250e1a1c21ba48715569877e55a2b02d60b00514a263c587892c0a4a2413055698c8a1f7aa61c1b50435299609784ca94b702a4523835914212966ab4862c943f1734a614a13943e284c1ac835314b1287e5328a1f0696296ab07ca57075a288ab06c33107312a2e547834d151555063c587890f060d140fb95412c171e2c3c481272ae5582615080a49477062c51d52e3842e4b8a676c34104fa0d1265ec09f197d2d8e5b18cbd074e33b2b03c5e1085d46ce34b8318997303a42494af3806246ca571cae3069a2bca657ccb9195d581603295f099e308341008207151d32fe30782b282b7008418d410983be0422035c0e502b601aa5b2ccf116ca0e9c65f5287a50e16caad5cc0d2b5557060ef95c0ac072bc40fd8b62ac0308a416d55ff81a2043216ec2dd072a0acaafec5c511fd57c63c5877d0f121dd4af855fb812e02540fb55f98092035aafbc12b07020c52afac60f055d57ce04f81f6abe3498413052f983ba4be2013c027004a4cdc56c55ef82be56c41a255ed8042050aaf5c1e9073157a628e851b19b9579e114822b13b6551c4e3456d8ada5072adfc1df2b7d0fa61f4941eabcb05341a255e38c1e0ab2af0cb2b026a2ec2aefc77d0eea1d64238875a95db145c57655dd86da474a9d8c229044e08ac9d855db880a100c21955d9821a575e237843c843308642c755d591022152ae9c0bf021d57462d485af0ccd573e2ae853aab9b077c28255cb8d2e496aae4c56f0c763942ae3cb37073e2fd2ae2c341067e056c12e550d872654341ca55c383160abaae0c1ef022156fe0f7810eab5f1df43c1830f2b5356fc1a24c3783ba0fda614d5a9157e30a461b55a9ab5256bc612483b844a20ea9e0c77d0eea4f02adfc1e7073156f62118500ab77181432355b9844e08ac19f55b78c1e37baadac8fd0e653e5e04382869d5b19847564f8b9f2e13447c555b384324fda606c409080a1402604cc09181956c611584090d4216daad7d5a918522ada49bc935126e16da4c6c98b131a16da386c70d02fa14b2a90c229044e5482a94d529156156b628c8ab0ab57453428355a98a36145c55d55a78d2a1af2ad2c1850995568e1d087070d521ccaad0c0f503ed567e2b1853cab3b174421e55858a0e5614280559b813a0abaaccc6a91595240e38281770e66240c0d0559797ee0d6455848f5a63623d22b3c567261d56561bf82acab2718e433d559182be0d12ac7cb4b026a) (ReplayFast.packedGroup 6 0x11342484d3d89a63a8a0c4c189005132d622985b688b712fc25e85310b6e116c014804b09ca36f2624c4e909ca134c73485311cc911667568491092e11640f7969b0b6d111e0f4848b0a7d04a62bc85750aee15cc09484471a6e3424b5c8b838a0614040f78783092d111e2ba8577135e111c5c18d3c97d3595c36a95cc87cf4d0c1f341298aea15dc0948be9189226bc69e4c49825215dc2ba8be9170738fc5c187a91a761aa468d4b83a3f215dc2ba8ce3254e2e0c1d68c490fe2213c9ad4c498aea15dc58681d703a64bcc68d4be98252111e71f85790aea111c2118c72888f15e42ba844703be0784283966f0f06125c67b8d0d0a362bf2223d6570c5a1dcc3ba87a30a0e59fc2bc8575088e33da094c5730aea34942dc8e3f0ae615d42bc8d092d724f7462485771a6e4e9c65a8a01081252c46cb81ef025245340ae849709961064af884352246010c5f4823b1eb5365eb4d924d0f061b642488d87889e16da6bac49109261e0c284c1ef0a1131e624884930efa31e26b6d1a9233926ae0c789aa913b15cc2bc8c7491373aac68344478af215d4223471b8e2e1c6c2db48978cb2205a446c5750ae6324a444c0e9092d221e1a9918b1969050e00b80250285155e00995ec888f34343548d0e888b38fc22388970cda15e42b9888d088a155c44d888928fe221c43548899cb2117c73845578cda15e42b984a3111222ac2728556913716f471d8e7a910f221c251488d9c7e111c44b866d0b7a15e42b986e909462224442888b113a234c46691870be213942ca86250e56226c2188d6d1aea22346ef4d6d9c7e16f4223866d0af215cc251888511a61ba444588cd0be2165444b844511122274312872b113611b422f8dd91c66365a44dd18709da13947348db329b6395244bc5bd28e9111e2238e3f0b7a51d470a44479c7211bc23584611c7e15e42b9889709ca3684745844710ea21a4442947f094a39ec07d84311ae9225e71f85790ae6461c44b889b0f6e219c443947f094a361c22380fb1ce210c46b64dbd89da36f2b5ec6090b6d5aee443886aad7315e42ba85770ae634dc2118d08911b19b42bc857309462234407923e888b15e42b9844509465ade4428874ad6b1e9c36a86f69197227446551878aee15cc8c34e3b8bae51fc37487b71c7538ce2bc85730cda38cc25145b9882e16e2719c88d101e46722dcce151c7e38cc2dc94758aee15cc27486e9081a51d428f44478af215d422356b3837a47da183c689060d155e2ba85730aad12d62ba85770d0e12d204dc09b0051155e3948556888b15e42ba85ff088951fe2bc857728fd5ac61399506888f023c22356af824a00a2b05c403082e582a14cc7ad0b11024640d8091053205e43da56ad8f4a0fcab55c5ff08955aa62a983ad0c955a9e250849f18e9471e10691c6ad4b578ca5288169173085445c56a38d661ad475656a187ba1b5c3c6569f8cb604fa893d12704c15a769018236ad371b7428353af870e4ebab4cc69b062d50ee2e5943aad2f1a7434c878cad2b13bc27a8f50ad2712a4b48c88710bd5a3e34986910f195a360fe83af015a068ab45c71507314ace1d5808081c3038495956898ca608ec48356878da61b442db527d8f4e49f436886b30df15a16326849f0ce55a0e36a968188464934b3fc1ef092d4b76104807125ba0402b3ec6592cf71eb433f56798f5654aab3bc7130e1e1dec72286b52b0a10a48ef56758f3e1d5ab39c42327b959c63598e44acdf1b542834079875a091203bc079000201da454c8a90ab559b63d48588a5cf42dc271908c9b5736ac973827304da3e82b35c60908b959a62f2878caccf5094014927900ba0bf217fc22705fd51b6104911aa2fb082404042358af20f5c329946d05dd04de01d823522fa04daa5cc5cf2972191ab32c6950989598e6318bfb073a315ab26d64d210e42dc27a8f70acc316742d38646a557127ca164daba0ce4aac7d94bf597ea36ac603565fa15a422426f8f72acbb07f41d780ad27594f36303864685db057c9d391812a6a553a0eac0d5039507468959072839f0e74145879b0c9e073c17681d103aa4f320e7c82d23ce2114426837d039e4b92b2dd36b26e2220441953c5a78a4f0ab2cc4bb1c69595e3d4862c827f1e9c33f4139827e001409c5191833206747b24b8f880a4642570c35506922b825b1c3a1171d2d665ac8b62aca70bcca494b3397d22fc42a68b3296631544598556f9e4a0ae481c4d7f8b9635faa8fc5bf2a1138062e18e00a5af083496b541b8c1e547a7fac5cd1fe940760de901c944b080c512432b86a60caa629c65318a53506307941a806700cc6a04d918b8e3642aa6c7a925dd159e3898566aa771b84ab755358bd254d2a03c159280d4d8638d9360a77f0eec9df4d018aea340244ac119112954e602f954ca5cf40441328fc2a55709a48004c2f985e54e4a9d51918bc216da77cd06920b63c547d985c51df24b9c8ce4ef9882236c401c8ef8a2834644206513fa0ce3eccb299000a24b1bb437790ba9b473bec6d14fa5a27e591c8a082b91e4d3c4613490129e1f3c447d28f4105723fb2611cab7184a144c6114ab9a55613a42758f76931b142c28c8ab8930f16dc49b898d0a26261a77dd125293e3bec15d8f0ea93f0b1ca4f55efabde4602b2ac423274d347e68f8d2caca709a4a855651a166))))) (q (q (q (ReplayFast.packedGroup 6 0x7226b2c6950d7d34fe29894369a7b2154440849f0c9a037c91a80df093e215442987e111c203fcb4280a70c3211e269dd6592d1d34e62bf93729a6f039c9254d0f828a5932686c49f2235342e3d08678880708442014d0782be1b848c5834504960dc2682c6870232519a21ad3bf072a1c6435f410981d24bc42118109086a118c65c4ce3995e2c8a668c0432d5d333e1ea814f0ff9331e27384e51eed32d63cb81770a9a0912652c0df2555327636d8c7986e20d0a63ac4532b0531263d783f28fbf1c543ef4c43842a4c62606c7af2a553026b25867e976f16742d486be970b0aac04e95f296eb08ec06e864f120e22c40804b6d84ca099c766427184e2400258bc361162b1b5c37f40db83fa036a4fdc5c713f52c3e5328c42846317041184b0daaf207da4d8c9b101612bf623a966b08f92a66b01884c90e721cc60440af806e08dca2e80ae952300e43ea800293f700dc1638d6c91ef23dc286851b162923de691851516150bfe11482fe913b46048a2489b87ba055cab9888d8dae0d02443c5c71aca3642439c3e115311ec67c584eb09aa44323b5c2050412286a3b3c349047640023a3d1911dce066c78b466390e636c22d1d3bf0306491c73581c68ac3152c64e44ff8daa1402223c3df0cc61e32204c20f019a0722094cad90cfd01e622381290ac201e42ae81d3910e174c2c5858903ba1ea4a37874680f304a422380790ed615e42ba81d703a61d9c27f8cf723f2334435285690ad610246874561888e47e403c81290d4a1dac2bc857503ae074c3b3856119a213fc2d18d0f19ee15ac204cb6f08122bf22d1c569088d13fe2bc80790aea111c8fc8cd102521a943b581d30ece0bac2c48afd16de1ea43d687a31a1a342c6878359075a13fc1f54561888e04a43d885a30b4a173c2b0889b03ba077c44e85890e8e1dcc3b8853d111a12fc283847d087a10ac04d489d8aba111a44dc89b088d15862238561113715742c5456180f215e422385610aee2db40ee8a9111362fa45ba851b16d5226e2bb84470ac201e42bc8b6d097e157409487b1088e10cc21e805f0b9e16942d185890ee214f404d847c911b111c44391f900f204a4352876b0af2075c0e987670aee333c6838afb081233d227fc4ff0e611ec62238561110e47e403c81290ed615e40eb81d30ece15dc3d8888d199e226c5b645618ac20baa44dcd0719ea1a942048afa911b04a434886950d26111c28281e72b9d1ec622387b1110f1e8c2af85888f6304a422386b70edb1ea4ac347478a761dc42c444478ae615e403c8c74831306340c4409b8082026a201c3bd26d9050e996873280f3050c25a876d0806111c0a1877102521a943b581d703a61d9c2bb857300f24e649138747170a1adc6a18d1d0f5633942048b0e80f31db4201814302521dac0eb81d30ece15dc2b985d30b9e1dc43529399089a489c2a0874708ee2e146a180a7111a34fc3d7807919c91db675584038286100c3d8876d11ee12d444e43f1842a0fc2201c14311ee1db42ba85730aee34dc1a387750ee6108c2018b1714ca221a3b6c5750ae6324c47b857702861eb42ba889b1a721ec467184ff02521db42e78e388edb050c3d188f70dc6111c35b812889ff04a4352876d03a61d9c33684fe91ef050c44d85750aee15cc69b87a91a75226e25a8142888f111c44d85770aea322244dc14302521a543ba87730846100a223c1290d2a050c3ba8771089a111a284d3410101111e2488447102d100e28484968287050c44d8402913b15d42bb8ce306b22c3244dc5750aee3aac64448998d261a54a3b488d8a8211342b28477170a029c44c839b074e331c0c789ab0992223244cd32d245522460c7888d8e3e0e52201c14308051bc638f922688130eb4204445b8daa49320a1c45b111a050c2dcc1e10c5913fe1f588f70de1116e22d844d176d116e0a181ef0f06123c28344598b4a16d435b44098aaa4a0c97941438252050c65284090d2a11162118b8288131e0c2119584880f101c6c34149880e173cb5e4143a2861df40a181e7089a13fc24941438f064932094c1290292561c2048149025211142dc8e3f0af21dcc3b88c0d08b22244175858b03ba077c29e853b24da141c25e842b1132312422d814313f522664f28cb4912304a42ae8148896b1dd43b996808813052409485790aee102425a87a91d56341225ac1492b0e04a2204c149025238fc2bc8577081212d435488910b1218b42af81e12286341a448ce3f096a1aa40a481290af215dc3d1889a896b15e42bb8cf508b3052475581288813052409487752b0d100e2bb8573191505262bb8573113a05242118c8a8293227471f81290292100c62485770ae61244249878303de49346454403913a15dc2b98891080622742bb857318f1100e44e81290b7215dc2b9840908b222742bb85731121052644e81290b7215dc2b98149096a224420185770ae6116668e84bd13ea116225ac89d088a052471f84b5113131e65c18d1c913315dc2b9843b1123108c68e44b58af215dc2b9843127ba39fc75184b5112221a444c841d236a147c2ea8df70dda4c6c13e8e52829334f471f85b9025222746cb8445029227ee2768dc08293113420185770ae6012c092814918f2108c21389fb00521c6c9cf4149824a012c2b281489a7b38fc2228d3c9b2f227409484250cc2) (ReplayFast.packedGroup 6 0x186412a42bf84525d1c12a82bf058a3eb2ba3c229057a0b0c7d65295ae8e269a1bcc3d50456089c114879b04124144819900b06ee0c8e1bc8323064a4a52948c227045247aa4ecc993044e08a48f589d8940f5a2c1e249d993265d24a908a0713b25d64495849d13d527664c98229044e098c00b89d8940f264ca9082632e8e089c1148017140e5d644ecd29123b124f64ee893d0a262762bacd74713265d24bac9751aea224a2bacd74713265d24babc4a1093e27a2baac921123e0e7c48a57538c962104ba8c49b1245539e115822929cd5d3e106849b25795d361d0897eab47568c4a5839f12fd568e1ce83a912a14d062da85a52be527e64c089e3074a271a4c7c98f13be0e744e849f39256248448a892f124a24b448f92e90aaa4d04ad1498593e6255c4c289d713f202b465a42ff845608a41c8839303d21df417f4d0d84123432ba5c3a122f94b761aa92dcae9303cc33282feae8f264ca12822704520bdc0f087750c595d160b59446ae8708a49eb574184520b6416b8619014e3702b9fc6192c015cf60669616ae7708ac11483b91fc95ce62da85a50d7d5cde1158229076e5ae2b9ac0a72c013e2e1df82291f155cce11497318c8a0b62b69c2292da55c56101807102e1507e3c9941ead970e440ee96cb0725063e0c797148e735c2c37e86d706cd1cde39c87630e6d5cbe1868398ae5b0e541c886131bdd525e2fa840d0b2a525ab95c4d51f7d5ca62ec85c104d217dab93c5cd0b7e3f0ab92cc810942292ab91ccc71ee15c861349446ae3f1b4c2f5545f8f2e517c1f2571d929a269c2a389a4ae37139427184cf221d49de2a585550aa235323a3c74724ed5c661d38c6c9f033cd487f81991f015c5e10081ff03fa2982b8ac22b04521c7c1cc57138cb204fab88c5530e695c3e64383ad16855c362509362ae171e9c37b5709859e4ebab83c63f05b12db6056828b1e1509c65b68270ae0b219c77057038efa1d6ab80c7a90dfd090e1e8817704855bfe36b8342adfb42dc85584dd210d5bee3bd875aadf3128433956f78f4a54aab7ac3b32d715bce8148fb3057641a2885d0291f660ae478a4f879d663e1c26a910a9a1b193468656f1899e3e12b77c3ad19695bb67d98a1f20b55bae17082db07620acab74c79b0ce95b9e3d59280834307fc0bb81a0adcb1c143cb8732adc702b412256e183da1e32356d16b0d595b7e36b833eadbb1bf405447bd8f7a1032b5cc18307214d9610f8037011e4d92a31d6b928c55b6e0a984a123991f562e287d4adb31eac1f942498bbe0922b6bc77b0eb15b5605396478c32591ab69c0d105ad5b0e1d996c2ada3035c7d2539584064e52b67c33704bd5b363d792968fe71fcc6df541f8c46507a75fcec10e5e3afab65c77107ed30de3d283b5186e496ab64c1e703be071ab63c65909215b1647788b126d51d860798760ad8744b494056c1a94e473c095814aab6b16742d49274a5831c1496087910d52227cada56bf8d3a1312b5ed14527455ae61d6944ca8c7518ca264b338e26132a598cb3116655abe3c685352a851d063a587410f195a962328816ad2f0b441e75685842a4752b40d691094d550eb4b84ca8713550c1c4921a8387070c0c194c6ac13062cb04567f81421172b01c613070e0acaa65c395298d1016202842929963962af9c6bf0ded57be30286070f195686afd95a0a33b46741fb55ed8852574e37095eeab1f563c8c055cf8b9e3592ae6c6430c6a16da9c3c2f1270e35daad8c3c905ad564691d85b70c164562ac7d5b11a0d2d9628b8b64aaf3563c569557382fe083c0fb810f0176452aa72c79f0dfd332e2988570986b181430592da96cb2a9c28e8be096c7125444e4b5b96ca2d8c5ad83ad19952d8e1cf8b62983f06f41754a439486307c61a54c1a75e0fbc3c654b1a74222725f6cbd7093a2fb2a41c6e306d951fe71c9475825e4602a33cda108b951763d492a698a33144569834b18d14eb62759312a733056472c51158dfe1e7c35f4ff58d2a132a7f5c7830eea1bfa7f4d1151fea3fac2dd8fe8a7271acc35a85b6962f1eac58b53738a362f7a87bcc8d1936144c5694f83a1ee3dfc2748f82a1ef13ac27690f6a6db1b54370836ca68715c423e532d9f1a13947c3531f855e0aac3098394a633179436a842ea5570854ae9528d885e169c22e5283824a450602181468c53450431452478dae0d1291ac7a702513d6e3058f5aa4570b449e34e338b5e38ca8cec1e105f94646202842902b24642185c6890615464628284c10b6d461e01c91438b7e1764a8a4fd79fa61ba47eb51238d2a0522886c7730f0619fa7c5c63d05b1225626a88949eb735dc156809d05f93a8ea5196669d17182c16986469cff473c8c54e7ba37a4142738c6592c0d39ae85484e9210539a607382fc9ccb03a444b4e598daa141272ac2010a8e161a729ce53015255346338ac70a32318a729cac70a36318a71fc60b05a63a1271dd28d027124264848fc505863c9a71cc6e12b2112be25794e4903f207c7254e33853e457270ac5d927251ed60298e148967015420087b70f6a12cca22489d913a49ea70ac26b290537de2e986be9bbf53044064dd98d2a14c426547f984960bf20a7c14f0ff20caa6e0c54d275936f606b8f0e9b670aac07696a49b43167c2d786be9b2f004c020931e9b0f1c8c1e34d6d81aa)) (q (ReplayFast.packedGroup 6 0x2524122893112cf18646784931a6960814498496585ca08ac11483910306252415a8023002e25123fbc9590a8a256a192c54d140109564ab825503af075c1724255845608a41c88183014e054c4a989b3031e276c2a68255136e07740b983930ee21c0c4a480df07ae089c238858d217e410480d89dd064a0b9c3ca87f692af2524ba182e4929326cc17282b502a608ac11483ab075e27e4b5c8952926f1c0c38287072bcd245e42691e710aa0f5c06e8209120e1dbe19481da86f71e5c8be935b12290c9e1bd89eb06f90b964bd82e5064e4fa44d9961501aa1e5c1a3822905b21864b0a80a70ede25340ff95632e82213c47689a5031e265c3839711134e034431f8eab123626a4652899a8edf0eb44a6432782a62662172c1531332245cb6983270ede054c2da85a50b62089c2d6899112fe25a43cb90031c1e3ed413283e510aa21341728205126d245e193876f02a6245c4c8897f123225a43cb820922fa383c4ab491782a6585448b80d52a05245e1139024864f1dbc06f83d70456089c114897912c2259c4a487972da6245c8018e0f2056413406e82092e960b9c1bb8855109a076c1e9814d064e1b0c1a2896492df21dc7704969ae9a26024abc855109a0b9606f83d70456089c11490032056413411d82e705ca0ddc4be83d303b6253e36195e4929325e41d08966928f03544a8491d8aaa272a3b7c9b3045608a41c881830ede25323e4c03928c11dbe06f8153045608a41c881830ede1f2412a891d0476063c1d6898113b615344a382d7044e2524238900e92930dcc11382291f4e3ff481384672046488c40d880508da39d4810494782a60eb44c082291c0524764db83ad129d1f264b483ad12911dbe0a980df0f921dbc11d894712c11f2611582290722060c1c9870304aa063c4db897d137e253c0ff854d12391dbe1138fa3045608a47fd839103060e4c381818f06e6054c3b787c9128f08ac11483910306063c4b4896f12921e5c0ff9740923b32d4680934a8f93054c1b9818f045608a41c88183044e3fec0b980df0f92254c4ac879706920f9442a884d1096479c070883f12164b8241fc54912ad1f261138fa304523fec1b987c9203e20fc80d846508d6406480b9223240639d241fc22b04520e440ee83930ee2063c2a085530a9a163450047c9844e054c1b9818f045608a41c987030722060c7fd8fa31c061dbe4c089611312252c1a4854d03fe32d4a2f9345006e172cb4e8e4a890f08ac11389fc84ab08ac113822907260e443bd87c882a716942d88153240e5b4c323897b03af08a4678415381be08ac2d285b10452054c4dc89b303ae09544e184872dea26d43b7864712fa188c1d2828b20851dbe1158229090e5bd406f82e3004627fa243c9b303ae054c4dc825513861e4c48e80df0452253c0fe84872c2a485c16c80a713821b1e30c970c890f253c2d280230b6208a400b864701ae25f41d78da284ab26e49b78993129e263c4be41d783ae20744d383f30f560952195c51d1271075e4d9815301be0f5c1b289c50c9e1e4c48d80a9127203743638203090e251c4cb87071416075c3b788c3106220fc90a83770655282e06f864f01ba080c1eb8e0f2a7d251e06f83d7045608a40c783930722251c4d24487923626cc06f8487129a0ebc1d3897b132e063cb0a92172e3a029c75089a6890f037c171822b004608a4b7a848713ff0354a6349c593524dbc4c9894d12f6263e1d7898e937308ac113835f067e0cf43b981df07e9251e38181730aea54fa4a1c3652db1054e06f822b044e485c4d389b91326054c4a1892f1416082c250894700e2144c5ba89ff1c7227124a1c9b9132626a490b89a7137227640a9891b01be1e54113820b0942473490492b1280615044a180a71d7e4d8a4a1c0df01ba193c11482df0c3219cc47287e1272a250c49882112709054e4dc8993056a485c4d380df0452245c4b989790416193c250815312ce3eb44a482111ada3a8468092bc9adb15042a2896f030a35b27d6c70704520e9c2a98175255e46dc680c619014e0b7a0a9c4a1121e037c115821d04525bd40a992b1129127f61b096de9373258c4bd89b913660ebc4a6822b04525bd424349eb852a460a4ecc01d002e02224dcc01d044e005c7da90030112099c767499384525c1a4c7c2b50046005c9b7894581ae5d0a495c0a72e7d21664bd899707462532243c97b132e0e944d94485844e3b121bcc2b5004608a400b96d085ff0354b0040df93264a5406f95212eb20bfc24e92911255037e4c980df2a42246a1bac54f12490afe2a8892481bf27644b18993252a037c4cc8229044e0bdc0f093f704ab24e428e80a881bf4a5410580f70ae6264cba4822704521e7412a80df06ea5d4c9e182bf284a0bdc3c1864901b24ec41bc89b886eb0954115822920a20dd481940df86e60f8411482ff2522037c1cd83a1131e5cc450540df81be082c1138229284a0bdc3c186490efa07a40f793b1138612141a58944890b1e741e88859238e21542a08881090e121420d843f0a0e14f44fe8a030d9e0554680425593264a5412a822b044e08a4a1291eb05ee1df4af589d085ff5d24113822923d627aa12ac79d04165d24115825510824f0c15f89c9031e279c2a3854512aa4efc4f742bf8a8234f212ad74904520e6c17f89c9057e25fcb0a82d9014e) (q (ReplayFast.packedGroup 6 0x576c9c44a3babb628ea756d5db1d593286aed8ca09f5b576ca054fa7abb64e2a7d1d5db23813beeaed923a9d8f576c8c74c6babb631aa064d5db01912b66aed8ad89d7f576c8ae4ea3abb647f273ad5db23753896aed91de9c1f576c8b84e03abb6452a6d1d5db229901eeaed807a8053576c01445b7abb616da6b6d359015127d6a8280a491d3576c0418ea3021d21be356894102a63f1c27684e51e8a536c7e046ad804a005c3568839028e3d1241cc941044e3b141318153004a007400b89f510de35b413490bb011205042e580f7032606ec41c8f2490df27d41138ec504c6054c012801d002e40447ac85c10112050407b819303763c1c41cc08d057202ba356c941044e3b1406f822b11d208ec6d1803b04d21ab482a90bb2a1e172c41c886f10c646d42099093086242226d1c22b1f863ec44798fc68d5b00ec134905521761a248a3950f0b96145435648e981be08ac11382291f4240447ff8ff9202a00ec344811711261ba468088e9051654624fac227045227c681c82691ff125062da85a50d7a098c00b801d044e3b1404481532e721d4c06f822b004a55340a38e03047635b46d18fc109ce26ec4fa89411c72144c4f84da384d2368c8594e03844e403c7ac8da389ce267a6b6cf4504d23dca6b0c1532e760f0c4a84d3b80763406344943a902715744094c438f4e45e24fbc0df05c608ac11385ad045227da4e0c349127724ec4de8513138127de19e95c503ce1dec1cc4859844e08ac42c8e3918864d1c4fb4859819e310c107885904c634043d795dc9a0308a465ac36f120a442a621c2e50f4e310c9a4878326812bf629d8afc9953269c2a289a49887098c17285b50b4a1afc39c4b758efa19fa545c1eb2dc1282e1158227248d27f63cb974a93f3193cb7449eb87c2518a4e2c0e92d49270e01c840e937f007c69d49b98f5e310a410c5b5104126d6a8081528b6716d42d94993830e5cba4c7cd611b9d1fe632d87f8930f1c4cacf49798b9a482a4b4c5c12d611dae106876a92cf0824b0d49658da259c24aec0992e11255e03c8e24929f576c17180df24f10f561ea953e92071534481494987c22a2a4a3c1fb25e5208636d92868447088c41045b38db616ca4a2c4ed1d8d24c62f1928884e32954aad426b84e23e847d9826b1d79247611488fdac5e3ef242cd73d12f5211eaed822b044e38e42da85a50b6216b44c342e582a60f0c11593bf0fee0b92415c63b1f491fde06f89970adb0a2c4bd42e584c600741138229002e0b947d48ff907d3099c0448ec885cb054c1e0856d260e054c1cd80df134e26649e2899a82a7037c114815307d24dd4172425582fa4c220e7d07509ae41b20a9c1cf04aa033c12a81cf02a615bc363d50528210b7e074881684ab095416f86c7073a264c4bd46c78d8e266216fc22b0452054c7f2825505be25fc31d8cf08ecb3c2c15b8ef485bf073c0c9822b0452054c7f2863d128e0b7a12ac1cf02a6484412a46c782a648440e74255839e054c988825487d308ac11481531fca265a12ac22b0452054c7f289971332037c114839d134e246c4bd89a907d20834b0a82d9014e1b1a122c2092aed073e4a68255039e08ac11481531fca008c00b87f7048a2464baa8944848b09144148152839f091490b882b01ee08ac11481531fca008c00b825501ae211c12a81cf12f603dc0118017056a035c0fe80df01ba08a40568efb0ec9211eba1897e839f03dc12a822b0452054c7f289c70046005c06b81cf130120ae3fb882b073e0e8c12a8980905708ac11481531fca1fdc4e382552b451fde90b82448a5f4f0c8f482ee87d31e644d44245848a054c3229643048b09144bd428d8ae6037c1eb822b044e1e749e18855109a076c4a788be848b0914115822902a63f9406f828b139e08ac11481531fca037c145828d051e21641148cf10456054c7f297431f6a11a4237863b20e241b44e890730936198a122c24505cb25ec12ad73302a5091615a822b0452054c7f2885907d1075e3278799242a20acb7c41cf87465d0a0a9c023002e0b9415a894903ae25140eb81cf0a8209544d982e501be0914a0e8153051624744a841538b4a16c417282b50c8e075c12a89491366054c11490430c4627444ae89df26a24f2c9ad424583ae073c12a89b305ca037c12289510aa6273a1f4c2292055075e06f82e503ae09161458229129240aa0ebc2e504aa26cc0e782b50b4a16c40eb8647268e273c2a789ca839f0b94114896702a6095412289c7039e25244d990770ad615944e789cd041a4d12122c94905ca037c114852e839f09544a482e501be08a40e7937512a1073e0e78255129226cc172815301be09144e3828b02ea4d4c424884710861fd441888fd2d1a507c49089df25364dac4ea424585ca037c4d9935b109a210c9a98255132d073e12a894913660b940a980df0452073c1f4815305ca26cc4a48255039e037c1148245138e14be145904112ae11c40eb41cf81be254c4ac89510e0a0a2c9e9817d039e2124423884312ba212c418884d0a5e4dac1bd843f1cca25521f4c9db139a1e5c14583e919520b1c7d5424582ee25244d982e504521e5c0ff8245293e4d1212ac965045608a41c987710722060c0c789b304aa150495283258fee154c1924255845608a41c8818305ca255c053825513661e5c0b983930e06) (ReplayFast.packedGroup 6 0x45f41e591fd1306262c2b48d3c8447054c0d183bf02ce26640bdc0df01ba193c0a9839b02f5068e0b381790346266c4d9857903fa037c06e864f0f26088c4cb89a7051b1c1c0ba83f92b660d7c49c80a907aa2652111c963003a005c0448484834705e40c983c902a505eea36892b285905e60c9816702f6068c111973b02f1088e0bd822b0452088c4c58991046b5a2c0ee92c48447059c0bd81a301be03740a9839b015a50b44d98153076a26620d1c19302a60e6c06f80230452005c49783b9076a035c48c89212c8e4cba0bdc91b0e46064c06f81670c9e0374949897b02f3054c1d882231335059e0b3817902f6246c0d189a702a6080411a828d0762265a146c9d5138e5cec111423582a60e6c42085530a8e15444e5818f2e762812100c153073625446b0818f0762257c4a983251081068e48d817b02f226a40b381530736008c1148017046a068c100894b12a62544420818f064a257c31d8dbc8403082c0a9839b01be080414680ad26ba453c459885325624f0c4f189c70e2a579a100c1530736151c10088411301068e06f81530736262c4e7895b015a063c0fe935d14021f740bb87f12e3a068a11ac91b02f605e40b3815301be08d44c589cf12b602b40c783b503fa4d745008a090fba05dc19287f12d1908d60118179002e035c48d817b02a60e6c114820b046a252c4a8818f076a25644af9647262908d610580df046a0a34056935d229e22cc95882bf13921fdcb6242bf82a6063c1da8a04851b25fc0c78988846b25ec100c20b02a60e6c06f80ad0fe64d720bdc91b02f60ad40bc89a9046a0a347c5820112990a360bc828d2966054a146c23502f626a431e899901be054c1cd879d2e6a4cea11ac167134d080610e89b312220d720bdc17b02f2059c0a9839b01be24544918929123208040ba828b26d620cc41688b5108a4cf43b182bf0b0d05ee0bc816701be05ec4f4898b12b60a2c0fe80ad26d622c49ae417b804605e400b80d706e6037c0bd894d0fee25ec05696c482f7037c114895516da260a0bcc15301be08a40bd83bd07660f040bc89912392274a0bcc17b02ce246c4d3815307660ef40c9899701be08a40bc91c9130505e606f8179106615b49b5417981be194c3838795041615cc06e83d7116a1f844408dfb11de48f49b88c53005a01540bc823509f6230c41a828c846b46d421085db046905e61ff808f02a60e6c06f821d10e221ac3ec800f10ee02dc0bc947b2a924cf20bdc9a902ce054c1cd80df02f6248c49489212786210442a888126e210fc17f8375125d0bfe0a980df07760f0c2b3891f12324b5c493417b82a6037c17f873302f628244f483bb0786273c4c5828b2cb64dac21f882d0ace21149e98a0082f7037c0a9839b04521e7499d80a702f627bc1e1882b130505ee06f815307361e7499d93c310aa1f84451802d109a479c44088410ca64dc4629936b01c2023c0bd8525051b0f8c342417b80aa0ffc0a9839b2786215c3ce820b0ae6037c06e83d7043a230c27d91b510e221ac007887728f605ec2a1828d122e26ea399c1530736037c4ea89e307760f0c4e389810516596c9b5843f105a159c422932313b50bfe17f89a70e6626dc3e2c227045638e449e473382a60e6c06f93c310822154426854f0a8a1f8444091e711462794342c06d01be089c9b88c5326d60384a3d887d0f8a476412442ff82a60e6c06f82ff13ba27a43cb917d10aa21343f091e711465a240368971044e0a0a17fc0df02a60e6c3ca82ff2786210499d8855109a153c2a287e11102479c451802d13ca0f8e9b88c5326d60384b44947b10fa21d43e788692976144c8da42ff8416054c1cd80df13aa0bfc4e383b7031e26044ed9403262a22bc45991e7229e4dac16088ee85ff0dcc3918153078e18fc17f41679352477c11486850e66098c0b382b50c7a40cc7de90a70c02359a0b3c1530736037c1eb822b004608a400b80d70c763c3c48c894b130603740fe85790d9a15a4962898108f2077449a843f2d164dc44bf888302ea215c3f187fd07c6059c451473393b2258c11391d88d0b477c4cf422381be194c2bc894d03fa26cc0a9839b07ae0f3c1e48999056a0dcc0c7879726b6269442a884d109e1c142a69345109622048f388bf11da1ccc2e192f718a64dac2ed86850445267e4a689b3004a005c0a089392e72488c054899f0d5204d47c852238f5a563433f4961850625828efd347135130aebab975098474b0c4e74abb82a60e6c06f892113b609544e344c38e2e130ca3b498d8aca06148ef40679846263455d850f1855018e0338062a4171534b2e52038f324baa8fec0ad285531ae63581c4a3e305fc0e251e98146185415751df841e4aa28e3c0f100514706250820b255946ee24f9556a36f14049d386d9063104ee000800b0275463e400841ea2e3503423389aa8b9317248f848158f061dd437c45fb809650f22fcc815049116462fd85910bf1390e0178e42a2bb1784b34514dabb648d28a5d5db2b21451eaed9572a17f576c9c95043abb65732820d5db2b69409eaed93a49c67576c7194cd1abb6334204dd5db01351c6eaed871aa047576c93a4189abb60622094d5db02514086aed966682ff576c0bf501fabb659da80dd5db24f94066aed96868207576c0815017abb65a8a7fed5db2c093feeaed93fc9fcb)))) (q (q (ReplayFast.packedGroup 6 0x26a425089a684034e3400041a38f5e1dc43d089b4832b398443d919682f31dbc461416786ca4fa207fc0ff1f79053e55d898081ff50a484140918f3219d2016c7a90b72205a000c91b005a00040a9822b045202444d4899b093a269c9a3932b079e08d41e240db8a9a054c1cd96ef12564d12048c91b005a00044d4899b093a08644d3402d800230ac0168091135e24ba048c153073647e44908925012224b43d4945d0b12244c48a837b0a82157409a8855124e1fd40d040918dc647e4354809126162452048c9210cd21e4c39181530736064c9ad89f3109e063c47693e5124d00b624f89af13de1e4c01691f913a900b60a9839b22fa21543fa893f005a146c4f2402d93da1ea4953858913ca25542a0855d026a06844f3400182a60e6c06f83d702ce193c0bc85730f32068c48d80dd04160244000946d285a4f0c2978855109a214c3f091e711c2228c90a89f9005a014c30082c10b761764137862b11a22364469881b10221f343eb87bb1c9636dc03a94610bee05d4191814e8123082c06e87990ae6193c441887f26d220d43f188df242a0bbc08080ff285e19d4029802d0c0216ec137862b11a2236440d88110f9a1f5c7258db700ea51840ba8cce8003059c0d1891b01b605e410580df0f3215cc32792cb1d1a06541928001257a149429382fe8003037c193844108860ffc06e821d000248248e08ea11c0e22bc01680550b76175c44f862b233e23443848091096614b2000c0df064e151c29285430a4e080410580df01ba106c3cc857301be193c1eb822b044e000433a916911ca237c36184fb292a479c0a682bf05dd00062dd85d70d5a45cc46888d911a61edc3eb87bb28c217dc000851108410c9e221820b01ba1e6432792152d8a20cc8f388b50fc2237c72a8101285e19d401685bb29a50c9629081791236082c0b387990ae6037c2da802504524df42c385250a86149c291820105fe0b1c16084cb1f5d0bfe20d80df0c9e0f5c1158227297e19cc9af88e50d8613eca4a814d057f0ca41a285071379080610580df01ba1e642b9864f07ae23bc3ff87db09fa479c45f86ad05de0ca42fc41959236059c0d180db259605e410580df01ba1e6432781951066239490a82ef285e19d42ec85bb040251ec111887910ea4df415d88ab0f76161c437855b0a2e17da100c0df01ba193c41982ef1d1a015c90a92cb01261e64472942f0cea16ec1ff82010447365443d947a8403064c06f864f0f32239433a85bb0c0220cc177857307ae08ac011821d002e0ad416082bb01ae1f0477b886f0d1a460c46040db82a6037c4f789d5077e0f041da898312aa036c4e441958416037c06e81530fc203fc0ca89ef13aa0efc1e08983015a25520cac20b01ba1f8407f81010f3222d42c3857307ae4b2c746808f040213f428581db032a156c45388672d5651ec0eb420181ba193c10088df23ce4854177947b22c646d2100c64f285e19d4b5591632889068e48d816702f21e6406f864f02a60e6c06e820b03460afc33992bd2e1a4c5447288df0a9e1f8444091e7020200b411186ad0401088e2c180df13aa1f141f189b6840305e410581670f32037c0d182bf2e1a0374327867311ca1f84080802d11be479c44080a7257a154c0a9839b262a1c8c33485a50b6208a410086471f4a160c06f8223108e0f8c4be420184161e6406f82bf2e1a0374327867311ca1f84080802d11be479c44092bd0aa6054c1cd9315297e160c2b982b5077a080411183d31d1a0f8c27d85f8857f0afc311861901be154c75080a701ba4704036820b0f324ac48e682272c02258215fc62301be193c06e879904460afc98180df01ba193c10582bf10660bbc90a861b0c3e188c3cc8573044e0c9444187e3020203fc036826f00a60bfc141890e864b037c06e864f057e20cc17792150c36187c31187990ae60f5c10e92cb1d1a0ffc0498057064a09bc17f88ef1d421f6c2a28727117e1f0436586c90bf10c9606f8833242a4b2c04983ff01ba193c17785d90c36187c3cc857307ae08748e0854f0a8a1c9c356947b0f82230443a86c5118d0bfe42481530736037c1eb821d005a09bc40f94610e0e1f444608091064d0afe30d8623041622d43f088812806040407f802d2596023c8bd422382a625544ea83bd1305068e06f81670c9e05e406e87990ae6054c1cd83d72d5251b4a169753278614bc311861f0e4e21544268853117e1f848f388e10bba228c90a89f9005a09bc04686e70fa505e606f81670c9e054c1cd891b01ba068c111817913ba2824a36942d0c32188c0539601131505e611181a301be246c06e816702f2193c0a9839b2616254c4af946d285a186431180a72c02252a111c1a302f2059c111815301be28244ad83bd0766308c4c5422382f24cc44a641a381be246c0b3817902a60e6c0d183c1077e0ed44ad894b12a209544ac855f2811068e06f891b01ba059c0bc864f02a60e6c1148223034625544ea83c328da50b4b6a89828447037c06e864f02a60e6c11489dd12b651b4a1683c30c32029c7d2898a8347037c48d80dd02ce05e4327815307364c444a9879b28da50b48be8619014e215444092cb087e15a423c41799236068c0b3817904460afc0fe80df01ba0bfc07f87db23ce1fdc90a42ff815a262c3668980857f07f406f80dd0326054c1cd83e10f36) (q (ReplayFast.packedGroup 6 0x3aa2116c6830d0e1a249318e48843b087414a820103760914146421d846a08040dd828d045a0874122c1f503ca043c1228e26845b15047d294af08f1087610083c1046a0a34a2781bb073615f42c086190c760afc67b8cdb045a087469342bf9c5637446c48523057237fc70f428d8af632041468295899e513c10081bb046a367c2728ea90ea23a941638ddc851b15ec1468c9e851f13bc733428d8af615f4145c549192508d614582010af608d41e18c00846b08d41468549051615ec64f428d851e0a2e11a82010afa153c2a18c9907862ffa11ac57d18fe08d4643820107862fea11ac57b0a8a3202100c201046a0a2c2a785430afa3262145c201046a523c2a28c86846b080411a828b0af60a3c2a48c80846b08d42a081e503da071ca278e96846b08042a081e503da071ca2781c9282215ec122828d051e08d4640428f8af615f464942358af616042a48d151506127c6a9947308de08d2146c20103da1504a088245099e53a2145c57b0afe15f46a18d4d095a34c2122c581048a150c2a28cff093a29da122c57d0b0208f424e8df0847b29bc2a78a7e840315040f281ed038e513c0e4941103261dfc3bb87230eba11a431d846f040108b62be858129b233da100c541045a161410084cf046b138c73342018eee15ec2c08d2d0402127c67c422d9d0e398c74b8ddb0b9a00fc27185231152104a10ec64d041a446a100ca7125be28a20ebcae7151a0e8454741a38c6218e42db419f8a26126ca784195832a126c5838d510a163964588419595f2142c28b8afb1cb22c020c7c01324d105f624e849f1a5905ee0208aa082f305e45b28be10a322aba0bccaab17de146c5ee4173868e30344824167aba6058ea9a93a6829f146c28c8d12829b0b3c0da91748287048c8d5411b8232137c25c40fda36e056428140db8dd2103403cc86110ba23743dd915a803b127caac4001802e08a411385b10046169406f80fd00f226cc000897b003a265411d8ff91f421fdc15d82b9031e404c78389a50c8e11c406b9347201e15144d3401d8456089c71c800112f603f406f891b04c616d41158025003a089c1148017011224e40388ecb1d7a3b24761822d0fee0a2c147823d1076063c2668ed4800308ac113800101b6265471c8487134602a428a893881b703f406f891b04c6007411380170476022449c80711d85000603c89b301fa037c48d80dd04c600040a9839b044e2664104879722fa215442691e701b6265c08d831f0ece472c1b497131351046e03c89b301fa037c48d80dd04c60f5c115801d044e005c4ca8e39134615dc08d814305ce0f4c3618345029a076c044893906ee01c4765414381fa098c00e8229002e0fa47d4411b844e08ac4ca8e39134615dc8f389b31222037c06e83d70b6a169410e82291ff23ffc483829506ee19443e1814d0236282c05486b9202a1a2467d86a71005036e0c79737134a036c4a6407980f2053c0a1891a829f054c1e1894c828703f403c800102a625341e082e5133226a43cd816280f3000448d814300f2053c4d4414381fa037c48d89110326054c1158023043a089c114801701ae25ec1bc9383015a2db43a8822d1e163c1c7898f29051e08ec11e868910060c1a07ec91b028600040a980230452005c07e897b1366059c4cc83b507821fdc4a680d7015a3c2a0b3c1630f3626a432c938e82c70f844bd8153073608ac114917d10aa21343fa884302c625341e280ad031e5a2c4d2817303ba36fcb7189a70a821e8c2c6416392f6037c0a983bb132e4f4c96a89a481fb050c4d98167135201e60a983bf13320f0c4a6864507364ba442a87e10fea0ee44cb81750412037c06e83d702f6580403c80a703b6067c07e81631271059e000814f8f4218f48bc41439236050c995814f0286000415a80df01ba11fc0a9839b13522664327879304124b9442a884d10ae212c8f39215120e059c1db80d5132e1c1c0bc89a50aca11347558479134e1864250946c82f3037c1eb822b044e15d40be88bf03b605e4361814d068a26520b3c72302a60f244a68373031e242c97b89a4829f050c4b180df01ba054c1de83b10402255c0b389a9129a265c054864f0f2607f4146832b134d050e00081530736037c0a18201029e0ecc4d4897b132e1fdc311825503ae269475589a6829f08043918153135225ec1e6894d0f26188c0c7920b1349050e0a78143032a068c0c78ca88347361c0a94195829e00040ca81a30aca11340c292270a7216d401288bd24ad068e4cc89a50412054c1cd93450c32068c8bc419582a61c8c1e741438cd2000423f81530736008c00b93471d56035c0a1898112962624104879701025bbc2a6870510aa213c9a5884b11da4bdc8dc819482873aac9a3865902a60e6c11a893712a6276c0fe80ad02ee1534b4687ef113e4bdc21f802d13c21e440a186a913ad08d60a9872307960e6c115822904121e5c040884f11da08d44ac82452dc60afc0b9870307310afeb238734848b1c8c0a9839b0aaa261211ac2090f2e054c1cd8235268a482c41f42358452591a0a7c7230002054c1cd80df045616942d882290c8e25ec7d28379123a029c0dd81c1032608d475592a7243a1e3ca7382bf0c9e188c0a78fc520ae3dd485a8827048a045c4e685c10a9237a215fc1530736037c4ef8a0313a2082454c8080846b) (ReplayFast.packedGroup 6 0x13bc7c244d789ae13647c6469bac3a3e7a34cc715076a1d6a342d535291a0d8c8c546818cb2205c24a959a8ceb027c0fb46639f8e42ec13a8edc8ca70b44aca46518daa1bfa30dc6e102be0bb4a3f80291f5a062c0fb406398ce0ed462d400f801e018a2fcc00f154105ee007817a8bbb003c8ae45db801e31aa2e4c00f2d31170e00793868b37003cad04599801e57ba2c3c00f2d5d160600795428aff003c3a0457d801e53022bdc00f228d15e60078b0c8aef003c5c24447801e111a2b9c00f113515b6007917e8abf003cafd455b801e5a3a297c00f224d14b600796a08a4f003c3404525801e1c02291c00f0d3513f600793ce89f7003c9f144dd801e3e8a266c00f27cd12ee007929c8973003c8c944b3801e4982243c00f22ad107e0078ea287d3003c8df43e3801e383a1aec00f22d90a3e007878c83ef003c0fb428da3f63f8211acaf10a162bba116c22d046a2f742898bda846b14645f2422d954e2aa42858aaa843b406437d400d892a2a12002c00d000a02ca0f2c00f044e1cec3a2863324c216da085c5a90d320d14676931a809b161491c840c801f003c0858d89001e36bc0f28e791c5d003e11a800f007a07947178e3525fe217c46a821d295e11941f1804d04d2003c2df8e271b9a35f41168de0809b08741f181e51c5e119421f8e27001e00f471a92ff10be23542df9659009a3abc6d48d11045b19b48ca404d9c6a2c4c11686e903ca38bc10e84651c4e003c01e8e3525fe21743dd85bf009a17c42e4866d0d120a3a10ece1f06ba38d411a821d001e00f471a92ff10c22374b2c8de3051a4dda1aece27001e00f471a92ff10b61edc026823504d229b4b2c8481083e00243318599001e00f471a92ff10c223749bb8e40846b08d46e8422d801e13742df928f10ca21843f588dd045908d67b7800e845b003c27a803d03ca38bc2bd857d230a468c35742258072497a0f6c5191915003e0f28e2f06ba11ac00781ed09a60fa43bb87851c6a1bdc3748b0883db003c116835d03ca38bc22f81ed08620fa43c487770afe16047418eaf1d2613e42408e350cee19b4681400f845a0d740f28e2f08be11b40f6843107d2121c7418eaf1b523a4c75483fd0902023ca2794871cc235a46e48e4f046a21f401a82251c6a003c02b8b12890f0fa43bb8785090e513c71a8daf0dee1ba42768b08890f08b41ae81e51c5e117c2368ea51d12367c4fd8ddc845b0d740f28e2f08be0fa474f8e9d1d0e170c2ff8487045a3a5a243c3e906ba3a7c0f684311cee13e42698e3507d23a7c3bb857f0f0a1ba437b8d20845b07b42188e7707fa513ca438db9045a391c1128e35009a166c9bb40af832e0b0c057444389422f52210d70510090f4e01b8cee86bb0fa41e9835c87d315fc2bd83e91baa079471784211b1e39e46da8e352cb201342214485a2ca53f2221d35904891086085857b0afe35b41f48e35009a596437182451ba90fa60f28e2f284e07b4218846d08d6117c71a965928e60fa421081ed00da35cc7448e971d4a1106a7e848129ba21aa210c1ed03ca38bca13843108da11ac22f8e3528e60fa403684211ade39dc74089fb1bad10860f681e51c5e509c218846d08d6117c71a947307d2042c26a857f09f231f21f4c57f0b02369c6cc8d9d1b3e37146c943e383ca119c71741ed9ac607b49f643d39be60f4c7378dc909a2513c75443d39be613a42698df51b690d762bd857f190231f428983e283db1b8c3bb87851c6a1bdc02684bb284e07b41f48ddd06ba05ac1e943e9806252721f1c57b0afe2b2c1ebcad107ab142c56643d389aa2b2a1bdc5a90d790de61de837086ef0b1c50f42ef8b9e0bba1bac03100a6099c03a435d83ca38bc6d7810b1cf235f2195c4d506490ca6433888f1b150c9e0b6803d0fcd0c9627c82ff10da50fa191c04302810bfe27c91b485df182c3a882d10c8d0b9e01b943a85cb172c98042bf97fe30042a28c06851b1a1c344828d1bb90a3e2bf857d1c9a47d4752428da90e374a10ec2691ba107d63368d1e82fb05f467c41ed8472396c1378d5883cb087426781e5284e07b427381451b75079615f85410efe1ddc2bf857d0b021d5c172966b08c2008426381e503ea3aa426b8e6e83eb136414741e58eee1dfc2a082bf0eae0b942c08469087e186431d81f50af607942be82e71a4a33dc693828d021e29ba173c1ed0eee1dfc2a082bf0eae18ec32282e5087e160423482e703ea15ec0f2854719f2309417f817d05dd0bfe0fa857b03ca367405682ef821e29c2173c61903ea15ec0f2858116f62dac5be828d021e28a215fc1ed05ce0afca6242e78af615f493b82e70a8615245c642e78afa15ec93b8b890a9e2e1a172c1ed043a0b9417382ff05dd0c1e2a185490a962e3431d8b8a85df0bbc2a5830685cf3a4c26c82e6860f15ec2be858116de154468442ff8902133c17f42e79d12513c17342ff89ca3aa4a708e8285df15ec2be858116e2150c5b742e585ca3a5ca278e9f05cf13cc6d742e589b23a7a146c64d09361e6496591e12df108760f6857b0afa320463f8547168508062e68dc32af507b614684e7057e15040f681e5043a071406780a7040215ec2c08c8105ca318c1e08c8685cb0e6c3ce8c6f1636292a15fc57b190215f414ac54518fd0a3610e8dae848b00ecb1a42358afe15f408a8119098e))) (q (ReplayFast.packedGroup 6 0x34dc4fc4b898a862e22635d3171f41314eb499508914f00fc2ec88a697ff2ffc79f48a784d2229a5f2c5c100622f9243fc26f10fd30ae7a08fed0586440a611ceff058a3cd2606c59d25152ffe78484a51e752f9613a952c97b75a049024bd58902129cb5b8ee0894b53f424084a496d3085447a4b658c06024c24094d129f92d7e30982ac96ab2d945af8b55074a2da21f4c6e102ce0fa41764b1f963e2bc25e5d0591f660b148344b859b0a38dc1638dce96eb4484845489f9f6a41e47678275113d2dbe7da907904ea3b3a5b6cdfd1c6e0aec6e74b5f873a0eac5af4a9b83ae2a6a5b2c3a9075e0e8c661491d923a3212590c0872916021c21e48f3a0fa23cc7b2489f9f6a41e4767906f0b8200c4a9642458bb2091242fcfb5113e41b22e1c5c310bd2c6e7da8f6f20d90ade6fe82b71b9d2c4e7d982b720512c467de82b720651d969eb876505860af47d44b0d9f6a4c048364ae3856a51a45714b09a0b23c541618fb2960f24247da8f17058e41ea573cfb31ede416a571cdfd27b6361255dc03d1e892aa62e3963c80f7041c03d4aa392aa0d0245bc04124d222da4f1c09f2a6122de45b89e2954315749944a998aba52b2546c0a90a3a3202153c2a706fe2a164aa834494ff0844a114a6da74e35b2533d4d72322501a51dcaa30a262f2a2bec3d9013256dc2be407b820a0d7403d471d87321c6438e4a1b8ab61ae2504ccd1047e1332189c31300512816a3a918a94070f6c14788e587d22392500c7190731279e3bd89e6861745ac18549f9a78e249ca3480e303ed27ce80c86f6804f009c7d649ef93263eb24f6c7510b9e27a62cc864693cf185c4aa471f8e3e551a4f2c18f278d278e020953702f527863d5865093ab190431989548b6308541ec81051ff602fc06789d503ed16962d885a50c8d27269e480bf1391277e228881693bb0f3410a9593017e032c97c89d9269204441cc802701ca08ac01449db856a385a4ecc77116e9275e73f918093ab1ccc1e649d386be0a1a4e8c6cb04b1273e10781c4939b1dec1c18344939712cc29749c9932600a24ded48903c226f24e3d583098926f6acd85a70a5d18de2e081368c5f18bc3d086370e8626ee4aa828e936f0f7c17c915900c2267a008c019002126ce1b38fea934f1e7c29649a5856a0f3a4d1c65b05c6037c1ef87a720320a3a4cfc4b304bd266e19b828e93333f3c7e584811f9903f68de80fc89eb13c427a8ff2932f13c426b499589ae13d493848e58e3216da008c01111c9264669c86dd0b6d262e1a98c4e9313291c508834b148926162d782b0846b08d45658cd90a26337211ac2350a32143c6724921995a2484675423d847a150c2a28a76840f081c50a49838d2e53ba4c0d33707321c7638e85b691974cdc1cc871f0989147e28f88cb0b2125fe533849b14e125f629894ac92c3133492b495f838245d24adcccb08ed256627584ed09ce444a4aac6df0db616da4a9c71b12a3062429e494b8f3e0b8c06f86f3088e42fa49fc611051d24de37986f5051d24d67ad82f8925f182c2db492d85c6037c1ef860b05e6244a492c2e301be0f7c1588da3124924ae27e81b1034e0582494c6410b6d249e1c2809f1aed24961c281f692471d0c3a6828e92430d4c578491992321bbc3769108827b2c8409e491f82a628ec1cb491d8306245a48dd4551191246686786e92195245e04c972d0555025e04b80d6922b179cb6749139166191a488c239003e07dc701852e921f1e7c3ac48ef830e07da472c01b2041237eac08c6880cb026403291f691b35c9464145c38cb6528c020902107be38fc2e18187024e0e543b8867e9183026430a924522e2117226ec6d71c8912e6a8883a907562cd2252d6bb094d103e2c284e3094a5a442074065813212e40d7806509b905860b081f6917f1c9c42e48bd862616da45ac0cb08de3b1c8a284369167406420f48b18e8a156a03cc6e909d201e401948af8ab616da456c27d263522a67ed84811fb1229e2df9514914716fca8b489f8b8217d46e388cc913708540874883865e523243fc0530bb235aa42fc04100ba37bc04c85a710be0aaa43dc4b304c121e62ab91f690db4ecc37e85cf2031217e0a9802904c2061c186972c908f048c01448458c724532421c7290e5e41f2420c0592b1120fe2e98d649077292c5088135144520b691994aa905738943ab48279f8e44ec85e481fac3e429a401c1890a751ff60f181f3021d1fde38d85368fe732bc5718ce28fe3335c1a58cb28fdf40bc84a47e79f8240dc15d90b48fcb172ca8347e3a23a41a23eed1a91b211e1615a8fa50f0a49123edcda30a051f4e30586528f8b00dc74745938892164c11947c3817e00a23e0c7870ef21bea3cec3fd080242423c8c5ff23111e3678f87899f7a0ae48194785a81a52b23bfc52306311dde308845c8edf1c6c29e47678e260642194c119033200d419487e502791d8e2ff883a8e83473c97d91f48317062c014445588aa14e239ac10f2a0a04c47d64733830e00a2393c7bb0b211c262c5858903be5062383c15702611c0e1f089eb07924162380c20f09f51b9e152818b26aa4562366c6a90aaa1cda365c06500c207da364c49b14351b1609786a1194d1b0e2de91548d5f016c03e805909711a9e27a88ad243e538a34dc50502b2051a26cc0430a4d135e34d84d71f32) (q (ReplayFast.packedGroup 6 0x27e632d964a90b3089c3bd8955090d130e80c8e44870740644f9873b051d0c1e1c1831682cf1b2c12e40c7818e20a455f40c79642196c32b81670986098c06395c110b20c1c55f821711e9216632d865704c62da476243078f06098c63c40c780fa2c8432d826329261df43ba87830986031c903952b042a0c1c08295b710b20f34ad7954103ce583242cc85913f10c1e0638b210986020c03e865b04c6524c32b86550f0656fc44d834501c608ac01483112b2616da063c1670986031c0af8306818f2c8432d826329261e0c0b384c3193a0d14115959315b102ee05d80c70051303e6078fb4982f522c21b4c13870615b2607ce5d20d92c86b3d8abf804e059c6144ab586e236aa380c3cf0e020f1a4d2c941217d059e33d969f2a9a130c01387a70cfe195c36b83dd0b32098cb8585cf02ce019a261c263156a130c4d24ab589862afc0138ab51832009c28e9417182d130e1318b21282e1e9c013867b221a19fc6d586f70caa195c2e7894106ce42fc56c80672b9e3b14261850098131c546bb4abf957e009ca0b8c2896431e9c94b8c08957f1e9c1f082632d3e30241b38daa940f0e9c60749c9873e304a45ac3ad166d227e3be875c8e631a5c1a240818e62020230dc3dd0c35217e50383ce86af0d5c60c8355157d0d5e1ab835b1569211611c825b0b87007c259416382c638e2183c027282e30ba013c67b0c76009a0b2d02b20e6400c8378b6520e1009e1838165004e19ec59082b513b24be42e1860b27923a1404c9259116a0e522e1c30725f227640b28027240e2c8433480f7259e58ac1cb85c3019e2d522e1cfb51d9e227c2e080312a6a21fc8014307860e059408380270cf60ad49e485c324b10c1e03e816513b204140208027240e054c33d8b21259e0c1c15b884505f627242bd8b54908b0c1c967807d02ca27640208027240e19ec59080cf02a612e45aa8dab13920d9a183c0272c564b3c0b2867b164219a407b902b20e60c1ca9a846920de2f548384307804e3ed42e0816520e619ec3349003204a17642fa88c50f6e0c1c837846929fa41c2183c0270cd210c442f4165821a0594a8295bf060e19ec01387650c16481c59082b513b2443466584b916aa0e5442296530cfe1e9c66b836f120a2c2266bc32f0f7a2c22422c027240e054c33d8b211b56333c4228c7906dd333e1878366860f19ec31d830698a712048384307856a009c3b2867b0c16332ca8290731e2e19a483c89d918a610cc230846b283a41dc29e8585060d332e69b959b2495314e0138fb50b8241cc33d8639006e054c590866901ee10c483694171b62314c2c2886520ee1f642328e6520e2023c05881931996229c8014ccb8bd249ec44e85b7097a15c2661c259061a00a24a9c4290856254a194c4db06512f8e5f18b2e988f079c0528e02936300e44d889c2967b2cfc1d58b4e87470e8c59f49f98176031c0b949dd89922f424dcc39d07522cf24dac397030e1dfc1c9417387ba380c01481f702560d12013c67b056a009c114822b0c7627640b983cd073254142378471164225ac4a0896292d7343c252c6ad12d505ce590885912c5009e33d863b02e61e9c01382150cf60ad43189297094a0444086959b13b912960138173094a1e9c33d8845221a4d2431c8631042a020c0a284c308661bdc23795cf0d2e56fc39a44c3810601f47388cc32556299a252cb21004e19ec0b988450b521e9c94b8b69269218c415a89b9042a19a4925934701c60164acd80cf01ee020c01484c3136a10c4a0384a5045926d604195bf08ea536cac68d9b0d2e1cd2261c465098659aa252c78d195a12947d48fb917aa3eea013c0270cf618ec15a89f881c3311c0708cf4804f05cc01387a7252e19ec318863b056a566c92583ce804f05cc33d863b010618e43d382b5079e0f1c4ec867f249626d40134bff8f4e443437f4b059eb24014b11901496072c0c582854516152f263d3910d229a173c37c4bc195562f3c1a58bc0977f2f241a58bbe947728ec5e744a584d2129415c8bff1e71129682384a52089058625d816082e719ec15a81730c76332c9a491dd021a56dc4ee4ccb8cf618ec15a91f3199532ce2a8854f16690c1e659830724ee2e1a659cd3119663492665c17302190a3614693f4996715142a6830716f5277606789dc93f347cc08649a58f5e0db4a95440d8b7e53dc20647bd8f7a02a24bccda32b565a6c36c81a28f7b0d6c1ab8ac68ca725e43de417382e62c8432989a52692276e32d94928ca719ec0b980bf019e04140838041221a276431d8b21056a49649e4865326921ebca95807d1ffa0db4ad483cc8ca719ec0b980cf13b505ceadf910d0cf605cc235941d0862141c6b64173ab7e4434ac98b21010605cc329865b292631e41a2889b04563eb41888ad88ca705cc04195bf221a2764590934918f20dc432949ef9e523f1c15c903c91473dbc77a88a31f85194e113867b0c6218ec15a83411966095c32983cf078e27bc9254173964219a40b989f90cb6524c1b68cb4998746447d64cb59e2a419c82d8dab230e40024fccb212b7e19ec31d9349196a27e4b4b4cb38cf618ec59082b5263634dc1e74cafac9e3bd2132cfbd201609948304cada012401c5ea8ff899530f6c0fb49a5819e2692653c6e11ad926960b289a499333c647db82b9205927e633d82b5041e) (ReplayFast.packedGroup 6 0x1adca378b909adf3ab424b4d6b9df60bf26b4cf19006a3d9a6b3cfbd290a420a6b0c5ef1aa10b0e7928fc3058641e26acc0391de9229e161964e8c0710cc02f80890056010c55c86031ab235844534d65948617bc8dd8b969ac705e46a885ef14d1358637485ef211a542c7e34d599e4a0b0c7e14d4d9f6a52148364d37a00a09a47db4cbba11252147e14c9dab7e50c465880e71c3635b217dd43300ba50c407382fa993311ac2c44b05a0b652147d94afda30229940b148a786521ba44534a6da126404453690a491e723cc8264a6da0722d9484d4575822e15d24bcc01524cd228ea9a85e904e1180e8128b0c897b42ec8448f7319764152206c43114d90fa67e386891f610ca619481ad200a27c47db43298b2e176458241ad8b7e53dc209411ba74e019a02bc67b00ae1184232910d13b218c431c8027031e000408d87a7229a19fc32c966b086619643d380270002017c73886f7097a10140f38afc8237228c33d805708c211943188639193a2a4414c8d6c80af228c88689d90cf64cac3188639004e063c3348057278e196c4d1917700224d240f7808918f201140d640579146443433d932b0c76009c0c7800100ae10c4022846b1a2202244bc829900ce35b411687a70dee593ca5a95cf057234b481b9031065240d202bc8a30cf618e401380010c0645343418057221a228c30187a707d219fc32c8027000219ec31c914d0d0616a4371847513b218c431d866900be310404486f723f213dc01580432b9e10140f3853f0ae2064c08d8c991f423d147db8fc30bb213ac2064c99816e422480289f1848a3d9a05bd7270822287c432964f0fb2518405b808f2061046e64c8d2d2e4e104442d888f02363efc79082b920690fa630187a70cfe19ec31c932b114618ec4d98027000245343d3867f23d656bc1e383e90eca2fd40b2460393e2327202bcd1100ae06de0db948480af087c844907f2102401481690830b820ff42eb848100ae180c8c74c9d8cd2228c0d691f916670db455acdab02f106b61b781ac93e3228c8f5867b0c7227c43d7934908660fa632c865700be0fa4b0349f1914619ec31c8027000227c4b3d8ad9193a077c2c749f1914619ec318863915222ad4b2448a3a21a276433d932b004e063ca1989db11460a3cb3d93c70f4e27c4b398d6c93e319ec4f8802700ba0224022818f2cd634dc21949f1804e0174044804513b250cc88689db051e1e9c0c7932b0cf6228c9e382f1269218c431c881713e210ca2bec2cf0af90196a4480648d5f006435741e58c8207924fac0e313e9090e0ff82428e1f1c3c59949bd9a86452a4dcc9b92b8d21663b9885892bf0b3c4af46a785e226f2350c03d0d4d042e350810a93a7509481346e78b3e38ca34fcd431f4d11566a18ebe860f1a7c183418d831a1152075c0eb0dcd1a663d286988347274c0d1486f893e4b2a41cc83910dd249e168892693a7274c0004d43aa420002682c08500fe021c00080288b8708e42e14405880a59ba2bac3ff26c9090e2ba824289c313846824435830610d22d1c3bb0b4534f6326974e9a73152c9604a91abda4e9a443c5bf15211b86163888685db1b841764d1784563f92451c02700ba022420c88a314aa32d6a9a8432914719ec65a8465004e017404484190056276c33f87a7269259ec939863b2656063cac989d91146345c69c92b903d251bc57e4d39a516097268bc35706e22a8e7b1905b1f66557483548a38eca1e3469c92b904ba16a42ea83cf03261adc6968c992c9a5c9c013866906e2442c55188a31c760d541ad8d169a7307a40f081c5079d34de01380010bd249ec44e84bd034532d64ed8cb5092234c624a95349a5b3d147af82b91dcd32d6013805d011210644ed867f0f4e4d2433d86312b2610cca9a89f18bd249ecac79144836f32647b7964f057227c20d6c905196905ee0db81ad02f5349e56c85ea9a4b03d40fb4d139f6e422c1638f1897433d147ba82c71dcd0d5e1ab8ba0917b061c45e495992b24cb267fccff1ef613548684d119f723eec7d08fbd16ca3ea2681d013212a0bfc8574cff89a213ac7be4b6987620fb46cb8b690bf133ee846904f1f6e34ec7b34abf8d2e2afa013d32b004d314e64f8c67075a2d2258fd06f18a641ca555c3412b72380a551cb1f15550cf65518227067933de0148fad13e933d616d8bef0565265e26d8997221d33ae72e8fb297df0b6c1bf82e0963f2c7c1aa835b19d52aae5e78bef06b22aaa677cad90a5933b61e48fad2485040eadc810299cb5294ad84b918db21402490cb911241338e6338cdd95a20d2c62748bd82a622f41cb4bbf825607da553cbbf154d2b761aa834915b91be63d386f899b7038c15948a7a1763f1c80a88a721190f9e3cb83e6917b0a8c45e839499af5c6462a4ccba91a0a0a60ccda30a09305e3d090410cf2195485f958c96d3027c1594b21804a46424cad271132a3f9c26b49d3804e0344b0b49918daa539240ad5970151031e3d0867f0cf6195c40a901b0ea2054a013c0c71f2e009a259c991051d031e0638239003e2c843d78215096609f44e9929725f227644e544b3842a1ebc06392970472007c47a89d909652c860638b2104fa522c21e4b21818e0dc43d3969f0cfe54d4a498c16916b301c45a8bf6818f031c1418026818f021c013c0c7004e2e4a55fc6950261)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17402c8841146a37542e8846b1a6239f411680671b5641243228635203235cca6786bf0dea16a434b953d06ce0f64a0083e305ee0b443a38d9f169214640ca4d738002015c0c78979005a10c4022808900b6017402c8841146a375411690491cfa11ac6b1ccc711b134c62e880450112016402e818f0002015c15a8d310c8e40644b28e451bd635ac9e387649a630114044805d0862182c6c34a35800234c46148a351ad934c62e88001056a34c49e38d6b29ae35b2698c2b514da358c6b9402d805a11da622c7ed2e292fa6309860f126d2f865f794a6836f581c32e8b8e805b10cc0db91f900ae017c0448043005a0ad45518be12cae1ea40ef85891b361d3c5f48db90de60d9c18185a90d2e3104698834497c3514423a4aa39b922ae41b88d7d15461ef45f0402d988a173c30187a90b12366c3a78be92cc256ec0168c408c07180c64b94b8988b47e46228dc9ab1a1ea437e8dd31b4f14b41b34c45a3f20dc45decd7d015106de0db843296a737d47b347c59ed23daca7e8f5886a30d4456147899b9229020dbc18f00ae017c044802b008606dc37187c5214a3c7c8418fbd1ace3db42e0878908220ad447384eb0c160ac443082ef06fe2374854943920a11f160db805f0112010c015897900ae2ef43e28495084654d411682b51a6e26ae6d388d88f8b000432186352032191423a84430f8a366c44e8e270dea0c0c2d486931d22574c282836703ce500463b47c5856a1b8c23a920d15721bf46e987c513e60d1c8f687ab1a6e32bc1b384111522219462087d90b52347c2648235063626ac2b8819316a6518400193b90942127c6224bbd88ea015c5de85cf0e9e38ae6d086469c4f110c44e8daa9ac35c9468f4bbd80be022402180570979290e52196a7147d12f655c88d8836f06dc32286bb056a359c31a8643241a387c02f808900862ae402b8a69088635f41b684bd152235b225ec31f00be0224021802b23da12f20dbc47500ae180c0db90a9289642920dbc057036e30bc2118bbd197506de02b84750c0635840db8e1f884635b20dbc05714d2110c6be81b706d9358602b95351ac2125470ecd7d14d1180e3a794b8836f34dcb93818f1c3a35b40db8603231a38e270ecfc30dd23f1a6b0c36d063e017c0448043005611d402b953523da12545348443113a366c9068ab9097b358425e4e1787ba1b5c2cc47c5a41a1f12707cfa500cd381e2d38c35263537fe3b4934a8eb71e7c3ad49bb87ba26ea6fed0ff1e7a065c7c74dfb960e0b841ab4d299a5246d26fac4d5210937ceb5e93dc922b2454b29828e9be3295492287609ab300fc6ac4da9960e30b6170806695bf41a48309067185a4162553cadf154d35966d78d651b513276022805d193a02226f1d06920c2419c3368d509b2f117c9864d659b2e35926f0d0691e2a4184833905d1bce3eca6eecd1309d62e826edc47d1c36038c5504cfba0d24184570c66d20cd2b7e11a822d15c20d541a4850b15bd2d6e2278e9096b34a840444afb99f634ec5ac8b5b0a32142c24d8afa9a7741f42768f6499f73db427690a8985b19b45ad47c599f639742098fc7297a3ec21f4c8931bae359433683e8846f08dc40688070fae1eec2f8866d1e4e1f1484e4237a9f208dc78d8f2722be3c7246bc18f12f20224810805d294a0acc6eb85fd1aca0fa433688939eda3ef4854905109da34ea1f4c5bb0c4e235c46988dd0f76224c2ec85f0844b3db427990a8835b2ae46c481ad19f639741f48224835b2ae45d088271a26588c2cb81ac957b2af4616850f184d375e85c8f751f8a09148094dd58daa59bcad595bf031d374e3bd87710ded37463368f111f891ac65d084ed104d0c2e68f881f104e4fbc2de9129061650e20d6cba11a2600f45d088271a2606b492f86b10d12188c82b4dcd903e359a6e4cc250942309a6e3cfad113537160c7808900b232126e1c7830efa1a8c7564b9f973a28c42508b9e9b7f19b47e29485211535967e190a51e4a27ec84d4caba3d23e924bec47712fa11f25decd6514d12b769f78cba954b2a945de834b178d2a9e5538add19560d3c5654a9584e62a526dec7471b3d36ee7ac900509be403254acfb71f7e137c7a249c1845a08d41aa8a95216609cc7e0493d927a282c4e096409b731ea402f8feb0dfe162498c8465005936de21485e912b336ac11642e785ce4b9a27ac959290a5a5427a8f5687071e7c1c14db5854200a2173c4e909ca421a112c2e71dea3f1c1128fb685cf521478c82e7211936beb958f449b533d6426a900c965f2cbc5be8d9d2091369ea4284eb1e892d5e5ab8b8107422d826cfcb7b16ee144c5494cc7998e5c8c27690b69b3b2dec0cf8a929b3337f470c8b651c39365e2ec8269048a527401b8ee69b271d940334d8f8b42191a6c5c817263134f673491e92b360b7c23a810f0a82083c25c8b95173a2e5c69e8b9e91273d6480a88931ffd34de69b90889b133f0c84490bb2a3641526c3c04508c202245368d1100b659bc0338a799b0e08b2046d727036e104477a8fa91e8a2194046819714f11a8635090789b0f593c13482b91ff135f689290670dd241aa6b9c78d18512fb60f4876e9717052423a4b738f1a359a350cf251ee6065c3504a35a9ae49b482146a1a112415485d86a11ee528be5b98a2f093a2e2a221ca3517da28d48dd84429723) (ReplayFast.packedGroup 6 0xb405b930d08d6015c05b802d2a9a4bbc15482b523f20dc43b995bf061636ac1a189052dd90c2e01680b71c36039c65a42a9a3f20dc43018bbc84f3269c1b34171a4860edc66d40b981ce30d47348d6b20320aa205bc8d70dc600b40b89213162e50c43fe82152cf2226c07187ab07ee02e405b82b505b60ec4b758cbf0bfa2fa42e4847929b60fa205bc8d70dc602dc218802d02e2484c02287fd042a226c07187ab07ee59e405c95bf2cde015c0338fa504520abc2bb8dc717d20dcc1bf811508f2536c358830a82e302e446b81710f3e09e4170831108f21d4c37e958d1b4d0c4639f8dd284f302dc21888d702e225943cf80b9005a56fcb3787fd08f209e413d8067045a2c1c6d5875309ba0d9a13dc22700ba105c2e182372636197c2db42798e7a374a11bc52d133d05c605c802d2b7e235c05b84312cde102411b831105b60b842bf9601056a011421895bf01ee1b5c1a2817117de473ca7a831b079200840c982b3082e1afc11685fd209232bc00187d10fb21f5c3db88db101a340c3e2947d1f864bd485d4237817211e40168409016e0b6c170857f2c0256fc46b84312cde1b8c07b806d047250c498d84170b4e16a42ea94db0d7e1bf44f98347065e1e3c170839b056a08d4116889307ca214440c827904f6170411b457fa63a0a6c1e44409817200b4adf88d7016e10c4b37804508f2102430380671f4a2c1c38083cf078e06fc0f080e72b3626341bf85af098a1cd2204c02d11ae02dc21895bf2cde02e402e840901c6039c8b08e0e881356fc38080e1960e019a05cc02d2b7e235c05b84312cde02e49098b1728621eac10a83f72426226c071922b197203dc070940108d63444536822d028a09a465790491eb2403c65684e703323672070c0671a2229e453640b98afe19142bf80b9016e174401688d7086232e4022805701c211ac204958d2ba21afa204d5bf2cde5c7c31a95bf2a0a1ff430390432032176c20486a10d2624dc4ac46a180ae1bf41b3834529fe1d1c6638b2e8c0f037c505893d2c8224ec11d83672001176e31a9043203205c4188c36712b105c61a2830f062233b2070c57f017202dc2e8802d2b7e235c218966f19720114371950500ae01b4113823900ba381c42c931b286211ac2d483031ba61bf437b853d068e0cbc3c784c501c210241ca814515f636f2070c2b52b7e54141cd82d101c233dc099813081c308b411a83e510a221343f6881923ce09e42ed80e109ca133c85840e181c22c0c0a8820502e1176e79190b720a642ac01b84d31a0115fe05c80b70ba200b4adf88d7086259bc65c95050ffa015c2bf86070bb65634ae895bb08d61d444c384c50d8e05143a38b2f1b5e019c11688a72049181e0a98a0b0b4a1d441b386fc8bb702dc21888d700ae00b43fe85d1017215fcb8f95bf2cde541448986070c1627d4319846b0b5a0f3c6c945ad841e273c2ed9411024653ba2bfc2271c0e524c1c18646817302dc2e888d7005a56fc6a180e7186a406405c8e691ad60aa6ac68731136502e605b85d100ae00b461a87fd11ae10c46a180b90c8e11ac073810f041e56fcb3780452a0a01740a282a92ca656344d98efb19ee20fc34b87068553051496d933505a21d1ca268f6520ee139c6cf40b992ca3bec1c140b7886611dc23a88d7005a541405b89c5260e1df4ac6874f1b3631da05bc475005a235c02f88f30d421ff402b808301723104b03859d0b5215fc05b87ab2be502de47980b91882169c3fe84752c0e15fc2ce86471cd202dc1b38db682b73144552849b178102de2d685a92b7e0d140a08cf705ae0c3409183c9131a486c05b414185a2345c0ad94c6816f0ad407b8cf705ae264c1e4822d032634dc65788871ab202dc7e140b988ea1864adf80f71cb2366c37e958d0dee391473487ab06ce282c1a2861b28fe0bb45b4820f19ee00a40a082a906fe022c55c8b0d1a6e32bc8128c9d1ab226c40cb80b8961b483469e8b0c993b34dc6579025136232661d783a918d92da6a3f82ed1b6a33da479c78305be4c62350c6a1086502e67b38ee71ed65c9c05c46a180ba089c46b802d2b7e1ff48a295350bd2020c36b80e7092a3a44282857b16d2089c3fe805d01064514a9a80e70af656fc24a85e91d221b5c2829685063e541423b84751b36374c37e958d1c8a0cbc96d96970d420e5447989eb1ca52da6092832296674e9c65848d791ae28d446b8a05881a327246bc02d11ae10cc502921300be020c6b68a17842a2ccc30dc61b045638e2502c3711569235e219805d044e00b48a295350bd2020c909849518820dc444e8a051a0e00a467b82a5239d1b263d594008bf328743648a16803b2b2400e8a1083db143c0f641b9892612449ee81e103de32f2016c001005a011404481b923f20e14b2b87a903c637242e989af1b421afc80c86970ab654f44d943e38f5232621c2d1f906e226bc35d8bbc837300b4022808900ba10c44bc800100ae0f8c51a86e31baa105c23c8e7d045a36ac82481b9070a533c6eb8d6511b10e16044805d1b5600043718979031e5634810838513e61de45b4438585b60ad473e89790b5e0a8c18d88d683730114044805d00ce3e945838b851b8a0e142fc83ed0372086a5b4c2e105b6063c000901916d233d4a9e8366946b103459943e3805a10c4022800100ae063c4bc808900b6)) (q (ReplayFast.packedGroup 6 0x8d40a2813100ce2fbc381404d816e0014aa6807d2b7e03dc046802d00ae013421986fd263253940a0927b029336acb7f815a8283573c72c404d809a416a002c0b701ee023401682a920b63c5401c804d20d2481442d8865111e1f6488e905b1e2a00e407b94ab000a40a430a94ad12fa376c29090631ada134427b84b6809b3c5401c8fb30b9a36c443288610fb222ac0269029221652aa026d4ad08ca1484832858509c601342ac872303260674b4b9058816f02dc02b814912f20234016843300be12242118089008605040fa922d2cae1ea40f182370a5a36aca1a8ef883eb0aa477c414188fa05040fa822d11b20c2c6ee8cba83eb419c8348cff03e911762758f62816f00b4046814908ca113402b89790866017c21284230112010c26380b70c1200046b686fd0b9e42fc32382b519762c14185840c8293063c046802d00ae10cc02f8089008605242ed847d135e2a8454c8da11f4a2a8a0a4c465029202de2c4930b135e1ea415486bb016d052600084431c4e36ac2f491230dfa387205ec2db0c2a5baa046c02d011a052490980bd0f5608541fb83b111360f648fc80e300fa56fc016805708ba10c4230966f09790ec68f483b1294912f67d2873088bb56fca82913908664c6437b84bd08ba181c6f5847d0d8e14c472c4607aba2156a25ec60d127d052604691f9029111465be8a2909422dea0a4c08d017a0d843038df3031e00040168149086201140448dd500b2125c30684612dd611420a4ce7d011a02f41b0860712f200043d583d9005a015c2198489084a1dfc227844d097a184449b855b134a1c840a496c326851a8602b91f90bb5186e074889a881b28cc5da84a1176502f604691f906da02f4206808d0a6747e470f440d811a47e41b680bd23f20db402f86070106484c10a95350c3635b205ec40d0865023605e95bf06e214cc22d808d2a9a08b2299c371017a5534046805707d102f61b88367011a00b402b818f0a66113422789790dae0f7435096571b921ea42c489af03be0784232845f08b610cc2448425126e156c39080bd17c2304c5838b928d4300b41b88367011a015c0c785330c224e9c1164611884608b22d6cbdd17be128451b453388861ea42c4855d01610ca615a8caa81631ddc9fd852c811b0dc401680b10f52162422f837101620d9c6e487a90b1200b4aa689791bb24604b2b81e103be063c0008e7d0dae0f7402b843301c2017c3638489084a24dc2ad86110e7a14cc0a48721017a0cbc609838d1a6e2c1c0469024817b0d14a9a827126660e1c5838cbb1b7e2af2058c37106ce1b5c1ee802d0162011405e8133107239f4adf807d0652174c37a8145228215ec98380210246039c1a2931b0b4e16a42e1845d0e261afa194c02d06e239f4a8285fb06ce10c436b83dd1ba65634722888908c2117c0a291410a760084a5682db0b5902f6058836708624e9c1b8802d06525414adf807d14161a842e986f508c2117c05e84c90d2e1afc0a587070f0a52b4398c2db00cd02f6a82802d2b7e282c21893a70dae0f741a280bd27ba524c444427b8cda55e205ec45f08c202f44b2827b0e7e36a205ec5d3008a1afc41f85a90f0a04c498d8067017a00a2383cead11111a861b8836701620ca4218802d00ae5634444845f198e0f92194c431274e011436b802d00ae00044bc808900ba0164a9e83290ba61a5c6b5846117c2114665580668653563424b85da828314c426340e19ad202e601e80391dcd02c607080832b7e10cc02f837106ce1b5c0168057016245040918125028a0d14983889c81630d9c1b895bf1416541407b84330dae02c437a80b91fd211f40a08caf1a6e0d1401c841110ca1f6435086970dea10cc1ee8029061a51fc363844d091210942278937134a48642db414188fa56fc505950507ba47b4a9a80e70af6050401084511bb222720a0ca0b005204c429896650846256c3bb93fb134d02e650586d707ba182423285cf080a273c0d6834501721a5c0a48b8f0bba0e0c9e6814119ca273416b41ad8bd249ec0a484890ab502c61b886e306ce2ae405881ad065e32bc69b803915ba374419440b195720dc41b386d71c8a563450580f7063e11944e78707195e34dc1a28039138621943ec873100523eb404580b101661d1c15a87008e630c34a3f83c91b791c1e55c91ed2a6a594407391590b0a5a5c3a38b7a8d43022c0518fa501650386219805f005a015c4bc808900861a840708d3711b237744d546c788664a3474885330bb9038623e843306e20d9c1ee86e30bd247b4a9a85db089a122c2448a552d06113c0d686f5126e26942ad85710e424a8c1c380e08d4310cc1b8836707ba11943508d370bb611342449683098e3acc46c46b18ab60522350c465000217a42ed84890d42052437a855a8d43593446c460780ae176a301cfbd21060f645b98d671ede0ad4473904907de4ebc02e89148bb7294cb538a49093629422bbca4b18de127c6414409ae52170474c43e997662ebc24d8bb487cb31bc640849b19050c2e54a88d885531ef454f8bad06b202a205bd05b1f663d8c835955d056a0f3c584402d855200b405b954d23f20dc497787a30ee6386c07380e32a0a1ff410b84bb261656fc02b830b086201141f283e91b560d0c4828de087d3089ca188cc306810f961b883c91bf62b7a185c4770553) (q (ReplayFast.packedGroup 6 0x5ec1b682a900063ecc25b905b00fa02fc06783cf078a1c542538dab1edd129e0018fb320b636c442e88851c16418483380f7044e131c27884bd094d15b618d95d10ad905ee0bd800301a212da2bfc9631272253441c81350d5909ee83082d504f641a22acca871aa6127468c44b7800601045ac43f1a8523eca0bdc57f000601040bd807d096e54acb7b83f10ee656e42d844b7800604141ee80410ab2089c0a989f71b5612dc1e2455980060aa48338105004e0f74020857b0ab241642f7c0a91f66416c7b78b050bde237a2acc3dd0006041408380410af60f1405f8ffb11de00a2278c72320b61d343aa87511a1e41ac329913f0d06381c2e1892882f715fc00183dd0082063c04493b70ab20174357817b05523d8c832905b09e244fa2d2c35d09b206ec0a980ba8aff0dc42ac80270afe169411480a912f6258c4d485ef2c4116960a985a50eaa1d44908896a8aff000c1b88559020a041c03e80a70afe485c29980211412180e8c08d6c8aff0dc42ac807d000601040828107014e15fc0108a090b6246044148d6c8aff0dc42ac807d0a65156600183dd008200040c78089116e4edc7018059242e4a0410884fb0ee654f48e795391ad914ce00180410f85049e0938bbe8a63374482444d7ac4232ea263c47f20c204140838041044e451417d802920ba133424088c120bd12f63369068896f54ec2bd8977126614544b6440fa12e405481e8b65213d0ec61ee89051c150d6e33d910d0346195c2f543518f0e1de437f4323932a135c279899686171ea43d186ba84931ea458a41ad97f656b4600417186b60d420adc5cf0b321cec323414994a228442898a4c821f17049b340bd9afa5b7205bc35d028d02be39f86be811b2fdc55883551725022e8d98697010704ac0938ca9062d015e5fd8bfd0a1e2ac2016cfa506fe2c1a011c5cf1c5500167da942920d9000e002800300ae207c022802d1e3e3ef485290a7006e170404180f7011a022c010802301c6028c6e3810f20660b6c107860106463db40579073078a0dcc416408d8006001478f8057214e020cadf881f086200b422f930d011a484c05e80672cde30a2046c005005a117c0018f1f00ae429c0418fbd086242942e0908f0bae4c340468d9102f2201c37188c6811b000c0028f1f00ae429c041802d08be4c34adf8431214a3ef4711881f209209cc5998a0520c2105c03386e306ce12f4170832f0c2a594c04681712c06051449b8892811b089c12b88b30afd020e7de8431214a170484785d7008a022402e900b20923644402880710221eec1248e150bee0c7ca41906080af0014230802c800b052400190a52106001402b861b1136038c0168fbd08ca428c27187bf10ba1eecb3588132a0a0f6410a84bb2426020c219953520164124b9486e3016d015e0018fbd00ae418484190a5086609cc02f93ad0112010c7b640578006063c3018005811a001407b80031f7a429413990831e3e015c1bb90a680af000c8418fbd0b9a42941398f1f199a40cc0168057035a056c85441ada62613bc23290a282b70bbc4738a1e811b000c8308dcd000642947de80052b7e0dc41b38a0b0dc6388c841802d1b62218442e88dd0f765ca4805832f20a2023437a85cf0c1210cc20281ac811b420c2e690a91cd650e2002c0050552000c046414980063732046c6e31f7a420c6d88865101e21743dd90a52e5225a480592731ed90016001906106e20d9c00190a50dc6000c8418f1f007216fc208885d0f76216c089831f00ae3ef4b94900b065e49cc5b98d671b9a41447b688e705de543c8544003800610c4046814902b60c2c002861b11123fac154430b87f25534154400582b60524adf87fd000602340168005242659e41f883b108c23e9416d8c28800b015c154800500ba105c7f586fd245a08dc3cf86bf0b521a5c446926482b705240ad8003086202349ee92e311121e0c3ba94930dfe2ad20adc1492b7e54143fe800308620234016805708c237846d5805d1666365c6f08dab0fc6378c0338feb0dfa48b416d8237295a1e7c22f883f0a75052600180450862023401680570112017402c8dab08c237840a483f9146a110c7f584968293000c0468045011201746d5805b05525bfca1a41418ea25ab2002c1490551000e002800323f20f64046802d0866017c24484230916226c0c7815b02821eac58b922d07e608dc6f983b11b5602f47d280b482b7000c01680050866122c44d8001084a12241ec808d02821eac35886fc828310cc0018533000b000c002808d2a0a0f6410a84bb242659e48fc8083086654d46d580b7942e5922002c6a10007001405b800301d256fc97887fd2a0a44e410792e301ee023401681410dfa113c226847d08fe10cc0ad8425127a07d685f857082b7416c78a906920ce00e43368bda828302dc00180e92b7e4bc49718d6c800b00b430480b7000656fc3fe95052272083c971847f01ee023400286fd009a1194226814101d24bc44e04141a0b641946ac840e809b173c3a886b302a63ab41c140058552416c6ac8465081e4192001c0b72b7e541407b808d005a015c03e8083000a5534026800308fa10cc37e931929ca050444e814882833764298802128cd000e82d9069000635643ea4003a0b63c5401c87e3000602cca558193011640a411494ad12fa11f401485632732) (ReplayFast.packedGroup 6 0x175627d881d051a12e483c8ecf20b21bbc0b78aae8b6350a486045a59f7a287c841457f81961f0a2bed23120c115ee33685908ae725541a140ef81de00a22accedb1d7a0b1c75a45458c6616da0bdc17b087514ce4a9926a8a63118c24844af8bb212ba295cdf7087913ee1468bb3153e14645d8434989f62b1c1a48ac289f70d541a78c4a89e31d4c41f43e78c4619c43b483e689b346048a285010a06179caaa44d781ce566a263c127063512f67568490854b0e4c1ca82a50e6512de93b854f1711129e62d83a1193d08061008cc1074e33ca252d70f18c5121e7598f8709ce5bc213dc6f50ab609ea05dcb030a2602ea203c5af1b1d0e168888e5d1fe10c761c28b57063a33821d8cf49290a43cc7bf84db21e10e165ab83ad073e33121c0c55907022a0c24f8d148703126c2508a6a86e7143c6a2419f833e0dcc286851515950dce57a850f19bd067e6738aef0a3633620cad0f7033e06521adcad109362b22164cc2b18460b1c1648fdc86a330545728c2485f71ba4122427b8e4224da100cb5d16cd06463a2873b1375063e3329606830f05dc29540cd884a101a05dcd230a8a346a044c4951d2101f625e906680b71dd42c44059831214fa008cc6b2025000e008800301a2016421880110176016c001810700fa0f640c3954d020a009c066804108de02fc231846d011206441168351128242e40c78028832359bc27f815929ae079c41f870f0a7a132a044c463092611b43d586f7198e1b5411683e520910166008800301a2000c008843300fa02ec083805b07b2061caa68105019a010405f80590052129455c8941126614644b84059acf21eac1fb83d9004e049c266939901121bcc0c8857d13da01620c8ce692746581a044c7ab004e1b8cac68ab90dee39a468f88f317f62ec46c4846923d2374447e405b81760044aa680cd011210c402d8dab045a1bf436a84ff29ca20fa0c7c127099a4e643ce806706a243dc310861d1f86404484990ad20aa087c17f85df0d1e20020c3c105020e16920b9c1871301022602d80bb0022000c082810700fa03340208dab017e02244b18028811315cc17d405b8022000c06880bb0022000c082810700fa033402083670dae033c05f8173045208ac0a98a0b078a0f3c0f3968a80b30d4426b40118022000c020808900b202ec99591f9019a017c02d966f096e118c420827b0459016606680030082022402d80bb00b25bfc02f966f00224cac25b846d08de59b4100405986ce000c020808900be10cc05d805b2cde004402c8979031e03341ee86d7068a0354231846f08da1d04b36821b03ee0d6c16c838b294e06446e9853686b70e04ab2896507910d46116853121ed046e0da81ab03ed004605d811b00210beea1a8ae684f7176c824411b831e000c9db83d90f56084445b83f68023000c020808900be02ec02d966f031e4edca2e805912f2033417d94c302361bf47f596ff0022517413d91b31239046e1b38003031e4edc17d80bb00825174a61808900b2033402f805b2cde1b5c1a2811b199e10cc13d835b08de118c00680670bb64b4217dc0030082022402c80cd00be02ec02d966f031e4edca2e84fb190a0bec1a888b704f50bee00180410112016c02c818f276e13ec08d836684f710cc237823799e2019a08dc0030082022402c80cd031e32149db80bb28ba016c02f897900020f7436b8345116e0c6ca5385a90b5e168439c958d122633c408d40cd8176000c020805d0112041c06687ab23aa0fdc243895d05f50336001804100ba022406880cc82f72d8ca9a41719d16248c92d40cd8176000c020805d011255340828107004e50cc066843302e21bf47f5922d0ba608dc3cf817b28620bec47487cb099a4e64100caa719f643da0bdc0bb00ba05c400180410112041408382270ae61f0a0b8c0030082017404480bb019a0414083943306ce10ccaa68027044e4e9c2bd83350abe07dc014818708de0f1411a806721ee26e489592d0819b0414083805d286601048a29535019a0cd40ab8feb11d10336a9a82270abe07dc0148187025a52c205dc0bb019a05ec8fc8a34819b089c0bd83d900060334083807d02e2474cb7b8773040249942ce85a90d722ef2100c003020a041c02080bf0052049c55541718006033405d843102e20db20bdc003019a02ec218837102f6009c6d58171120a419c830905d200208042379068840319b46bc8be7118a13dc702417b80060334068822706e20ec400180cd020a041c03e80bb008205ec48282fb24ca419c7d980990b4e17542e0802908de0ac423184cd024e41a41b9905f20c61d8c825417b8006033405d843102e34e9c236930d1ad9033605d80cd23f2000c020808900ba28d2066c0030082022402e83711b560e140bc40c98f06279a05dc4b702f601f405d800301a20324054817101522ea41a98a9e81930db4a95877500065bdc1ec8105020e416c06784d90afe032429984cd19fe44fa064d05b1f6600fc8308105004e03dc8a2943124ca125ca519661098e41a45ed8b050c4631ea05dc2a9000612dc082810700fa009c0bd836d1c16419c82d80bb056a033426c8f6304f6054c06484cd19fe33aa05dc2a9000612dc0bd836d20ce0414083807d004e01047d984a720b217bc0a9905b007e382c0c9817f017607dc08a811f099a3d8c67f8200894f)))) (q (q (ReplayFast.packedGroup 6 0x9f413180010c8a18641a386430c6a25dc4bd8905056a4e8c17c82fd05360b449d588b31f06176c416497b8c8615dc000863512ee374c21e8003010a0d9413e805f12f6263430c834703ad26360a2943d1bf245040bf8811024624e24bdc643000218d44bb82b5139924e6a6d81bd299515de32286bb0aed21064e98b2112f515de37391f90aee210455c898c908310f40a28df922820ef4a008123225a27fa373c36b087a000c042827d0dce190c31a8a9115722102373c36b0002230436f89388aef10f4001827d05f20b4400086e7010a274c322857723f246743b98643164235b22bbc43d000609f417e81ef05f20b4404289d32746000415a836b28fe25ec2f2940511824eac4ee857693ef27ac4b849a99aa226a45764087810e000a3f6cb310fd925b64b681ca93eb5b2c1cb8719063127ae6d78a1f16a5279e4dd836a8c37186c54943738a360dca4e7c249131927369d1896a8bf3145c28d85f8938b52940dc48b7916e29824e1c2e729b62ae24e0ce13143e373a4d8c4890ccd26ae0cd819d1dd526964d28e1293531dac7c949a5a852373a4cbc69d118d26565a48a2309422d2a3feccb30fd91a7634e87fc85ef253c17b4981930229c24c6ca8d15951ce639c8d550a92352a4c0ca830a9229f24bec35f199525ee8f782fc92f30b4416a836b0316094410991f0895f3b3c83c900304de12ba4bbc7a913e525c618e800492db051c09081c892d325a4141496b8bb6359a4b4c3632919258e5da8bad14664ee45d2495f86ce2a44116495d9f6a41e4767906f1ab639ca4adc33706d52566249849101e258ea3b7d25d27f216a43b7494d9d8a10324a4cfc7143e42321c9c6cb066a3492191c4a511660e4c191494186ce228c1a2493f9dea50a478c44afa0f23b3c83684af200524f61258282927709841b1825c92731b6c8214933a34e0982494cec50459247614183630a5d235e46b891589c6133c84249059572075e46c81d68e3b0a0c1b8418b8c860f241b5913104a2094c821871d266e062a479d57f050523be17c845505ee1e0c3be894f024632da474cfbd214a09d476948df929e456246bcfc1143e421a463cfc1216609d476b48c19bf2051c701812306890e3e1988333071e2a2c0fb4421884208ca45bc49b0942297224cd53504b2592c0308498916727ac66b944c885b10b49d348ab893e334a2fcc5f915fe127c58e48a781da471a44dc7752e05224e3b996fa9113126c5134887894e142c6328c590742324242cc7bd0a090f5628c83d4836706cc0d481f68fa338e43e89180908302a4565851518f920e60528da28fb31ba4b1b41d79496318c61d8c8304121f6206bc1d70a36035a416d0ef28523f721c7c1f7071e131a40ecb7d16c228a46868b6a9033380c1a248138e265afa408d71b2df920067ef948521e50a5614a8c868ffb32045a185530c8a321a2a1c54329f51fb65f18bdc89671dcc25944a7894e319a1c9d3eb14ca0e4a34ec69d0aa2153c3228b4e8d3b2d242aa8645193d0e4e1c983910d3a55c23ecc64f1f2514e60c285388fab2e342a48b8689671dec3c184b28fa329949f591ce8eef318c5a18c8718fe07fcb8793448bbf177c18b95d10b91177e1cb89b503d257442ef45778aee318cb8787768c37186c5bf47c59fb63b847d547c3945e28b424f8b708f7b1dec3c187870965020e04183188f3b17742db478f8942142c28c8a188293236487b814903da1284568477f8926176a3bbcf8321de39747ee476784b6170c38a8239003e096c12c89d10b86006400d87668ed32dec0568a708a7f1c6c29f4763837e49ba2b8c0530bb215c2142c28501191d0630085ff207d1ce62a785431a9d0d360548c63069a31321bbd06920b63ecc1bb8f148e6b3c5c83980fb1d9d19d604e8674802b0054a91435788fa0d5c23b47339ce259ea398cbc90cf51c8600d80f5024d17d62fa8b928e1f43a4876872d21cd02063cb80808e0f41f483d872920ed1c0e75e8ec905723ad2363cf6f1de90af678a9029057a416235cd60f148d1ac643088dd1c010d4e056894916a22a3c1a98b668d5b07bc62345ef972617bc5dc45f58bea2ee2341c7150789122e24584728ca702a4633835915a117d61d58bac8bdf0ebc5954571a4a617d227dc57d0ca50fc61f8905a87c72804167839486930d24a1a4357889a15c2124c0a90a2e146c5684201893a32020ebc1d715362bdc1cf8ae881af2d74100408d8d06023427d83e301ae13ec1fc8357049213ec35685ef02191ab6146868301ae28c4830846f2461092627d80d707f20d5c124468381ae0a3427d86830f5219445cd8a9d0a1e2e62341c28d01ae13ec1fc83570d59175686c86e921b9023627d83f901ae0234124cb0501af13ec06b824907c610f2124c4fb01ae0a341fc8249087a1754a1a87e28bab11b4b3640d78baa035caeb84fb07f210f434182a92215035e06b84fb07f20aa43f140d789f60fe406b82a92de5035e27d83f90baa08a404c843d0876012414686ad120a380c06b92ef23b61dcca9a8c7881af026406b46ad8cf6419c83490610cda2fcc9b98aac81af257c17580d68d071a0c350c7a30eaa1622341c5d10f9619c623582988ca728f451b851b141d18762e181668c3714545bb460d962641622f7c2170b16179e236843c8bbf049c18c45d589f64c2c2ea89af09f5) (q (ReplayFast.packedGroup 6 0x7740ef81e1072e26f421d8765102e26e4a9a8cc729fe0d12504c817148527361b8808c8c9b062c00195d70c9920ee51b8a390a32283a326c7770c9a19140c580030392051441d464d8bf210640c580030c9a4c2c19181c913530a340bc464d88d610f22fcc18b0a2f000c21e4295852a3202191c3d90422285a0c5c5f90646118423785d1063a18640a2818b1112273c8fc89af0b16191c3e581dd03c22b543b28817198e26e20c5c9cf23f2062c5de432386460c7413185f90eee2c6c1738b4318c60ea45fd44f59ada595428b43238c9a0c7415a864505a603540a284f50eee0c8c607497fa74647a2326c5f9063a27322fcc31d1411145e28b851d94d217e40be45179aa226a4326851d029e2c0428b8afe82fb29cc0be897e942f44cc05b81ca8d334d3434c87ca94130bac4e749f793ee15da28ecaf919f2147467e4a05a5f61c4c9cf8d76830b06142d0925c863b0c743bbd1f9139d0c7623585410c32273c985855d0ad2051455c877681af035c18e45738d5a15ca4ffc359156527de21382f69073079c0f788389113226cadd47c3945e1f0c2508a2f11121f0a0bec4a102f927ae7de8f6f2105277eb30840713791fce4908a1309421fca4e6c14513990ebe5fd8b43075e321a4eecc07166e154c60049d38ee64a024e6c7472c9a2d0a3b7c76f1bf920ee15486b98afa20ec35c8f7886831ab41a040db8b7a13a406d49cb8c1633249a649b99482307460a8c27167234324d8cb1120e504ae18c8317025649221d1c9b918aa0e8c5fb49ab85ea566a4d2d2d905991b6e2d486db2b8921464a78efb22b1070e42880a8818303040e147bd8ee61ef24bdc0a912f643824c6c003051925ee37686ef223125e61398fde8b6316c47e449398ee65842428cc3906b22b023c5c4290a010fae56b850f192107663cd83eb25ba21440ec8c448eff07cc3c58816881f109433084908303060405241d79afe42820e4c77f12720624230840f05a2072430c846b1ac6075a41bc43112d1075e15a834720663db485490991f7a089441b82e303ad103e3bf840f127324e4b36440f839224e40ea818908de19143a38995081d2566459869d0bb643fa49cc46b031120761b1828305e657c2207c40f20e512668a287610931089611290a2860f0c1cafb89ca8eff062c1b8440f9eda42a4851840f09e62e022bac4952a6a2562247c8a708a33ab440b440fa1521cb485142a18922124c03095f08317062c0c4846b08c2072415082d127aa0bec663840f12f61ba46998a75093e128467e8d2f00b7016c24842a18312062c9ea846b08de07240ea874705f6331c22887090c35062e0c484190c8a11ac23784610392000415a827d0542123c168836b031625e4898825123e215d40f0877e8aeb3b4c8478055214a3db485490991e3e3ef482885bd0ae9123e150827d03121914235846f08c2072415a893903aa1d1c89884a50d7222cc44886e7169e15245a342a183121064322846b0392000430c82a112f20d1c1b5824b198e075a150c18908d617442f4800108c2106403490430c6a191423781c90c32075416b8747091e1dcc3ba87b30b16078440b842f14ce0a844598d3b1039123e1b59131063e123a4c0c16b1d690bee7b690a91f7a429417d900a92f7426c808903916ca424a149c02f052525de4bb803500763bfa4bbcf4d006e3baa477cec91e1603ec819476f93563e02373d0a309bf3b5c07d8f22891f59442c4869c830b4fe40c2876e839306242e881c908c218d4025848f0002406400183670bf605ec460448f86e207260c4804b028e006c0e481450ba217ec168863508c2000498586e711de09f4218848f06d656346e990192e3e137a477c43b050625a4301948c8dcf1254477827d049e10ec2db8971085d07260c4804b0bf64e740e4469fab1a12420e4c635031211bc230846b0ba200040a2804b028e04840e48213226637e4373828308621a7c3ed94c71ada374c1ca46e784fa10ec2f485b712e249ec24a8817298e1df445e469f8d3e1b9c17e423d847a26024b8c6d90d352576650826092732c7c4ae4905803e386417f8e2889bf137c82148b7a1e64c4c7ef48418a2a2d12373c77d0f06137a0c4c1890865137e0219141287a048c351448f92aa230217bc8a7092d0a6e84494291f8507d67a28f6f1ecd03fe07f8f6d2142137c84141b39f8250a48434189887a021c0c4418f916635320c4c29b0c0a1e0c21e800304fa190c0c4957516420bda0c4c001053617848218643087a000c042860500be063cb0389b1091e1b9c34a81890002410c34a843d0006098c302878b0c8a0ad435d836503660b4c16a80d508e2489446b8970836710f4001836504c6191415a8475036607d4a2e81490b4907d623a800120861a5434b8263056a07d4b2b81dd03be04c468293052c120b444fb4189831214fa0d9c1452282047c0d946e7853656346b691f90dcd0bde0428d05053a0bda14dc43d010e0a6a416c35d2281155e2ab9153183115de01488a713bd0a6e41686450aee0a6c15a843d0006098c37a95cf13d622da416c43d000615dc1b1829b226a191441682b504c61bd40428841116f0c0c4d2855a9083573c21e800304c6000402f82b5060605146fc869302fe24e446b482d887a000c31a86f30b9e021413e8bb710810be645b8a62853710f4001857706ca) (ReplayFast.packedGroup 6 0x10864e5876487931e9c0c743bd8392062a1d8c5af0d2a38e442c81df24fd0ade15b8e0c83931a840e443a199322cf21c2cc6317f6321c1d58b1a86f347c41e74341884612f217cc6c71e310b5617c8cd5094222aa168c54d1a350b3641282cc840f082c10342a587564d2a14ec3d906d509ae2cc879c8143259472286d30c820282100cc6f0402292a130c17d05f507268fc930b079d063e738867e818b2d045a4849d1445030636f8446814300042a240598c8a030400080c50142016414393d100fe02149168feb08d604fcb36846112a21244130405981420304062805905a20d9431f846103921bd441f8deb0d26063c235853714aa1624130c5db0516428a0c7c0c1018a0d9402c80a10c7e07246f5883f0dea1184168839b0c3220dc27f846b0b1208d487b876b0f364b9442988e1031e156c32481490ce5063e00f8d991c4506266488513193d028602c86350c86000431f818901420b4452a80c520325c0415a896a8143030402c80c50c7e0624143808500fe0a0416a82d1000209840c786fd086616a434a948d230216cc62080a1260909860608059018a18fc0c48287010a0a0416a82d10002063c37e84330d2e09aca4641f9941a2a3a0eac4eb1ed906e656d8aea818b1aec15a805905aa030413180c503724f440ea846105a207e47949167207a427c7e38ee1006e21f44078dcb217507e6a208f15205241747d9905f0b9600dc240842083ab3ef478f90a920c2423c2e580370dda08cc40387bb1b4a42920dcc0c50182098c15a894928825bb20c7c1f92085031635d863f0eee0722060c0030182016414682d505a200040dc83bd0786063c31a864328ba075421e883f08c211ac20c817b0ae60d24062857d147107560c780c10df906e632280c100b20a3416a8001031e07541e486350c864064b8086fd087a20fc235940d037107560c780c1051a0fe43d58651045906ce3fe8bb2831f030402c828d05aa063c15484fa831f03041fc89a8818318fc0608059031e118400182d505a200040d983bd06f207241b386f3107e460420c843b1bd61ab434b8940836718fc0608059031e11842e8800305aa000423581b30d7620fc37a8bb70fee05ec2c48ec5037320ec3f686e683670164060863f0c6a174400081c907de27cc060863f08d60724a048003132e05e20c7c3bf0ea20722060c63f031101663228058817742fc80c84468113170c130405983aa06e431f864d0b9e0004060958b031e5b640448461107e0ec41438281245a3fac24a807f010a10c402c895d08d613fc45e966d08de02ec08f85430516129c0ca90a28177072c4ac408983aa063c0dc96d900020304ac582630c9a173c15a83b1050e01fc04286352086406434a86930d2e5c04152834105ae0a7460c8089100606cc11a838519ba200446b80ba870b16c489b87f083670a2c44381b2868311c406a814511660e12060c0c103aa06e43268001050e0a04042834104a6410c6fc882086830a1c03f8281176e09820c7c6bb0c990316832858520c103060ea81b90c9a173c00080c108c220fc6d086bb06062edc73a846f08d65b6434986970fee5c0416b828707423414605894c818307540dc864d0b9e0ad46d086bb06062edcb6c8697050e0a040428933067a20840ef80c5181603040c7426b8dae0d02044c4650111075613581b90c7e19342e7800100063684ae786bb06062edc73a96d90d2e145c230846b08de10643fb849505ae0a7455583490afa07540a2814728ba006c11e825f1d82110c86f41d583aa1ae21d0c021117a0aca135c1b90c7e193400186bb06062edcb6c86970db6096c1a4826b20b20e844b1828924490ec6127828083f30a042f48432837318fc32685cf0c3200041a3818908c220fc2378da10d760c0c5db8e7508d6106434987f72cda0ec41b282d712be4f5428084a5028e37e40a2811f117a533450b81b9126e07e432484b70a870a2c83b44b7a1ee08d425381951f2512960ea84a50292150a252d0f7046a129462984b70f1e2b924afc6f5047209f44df843b05e625a24a6c1d50e8e22cc1919076876319342e7863f031211bc23586bb0dea0c0c23082d712f20ec4b368da100063b144af43b18d7659b43648145000625341d84979847215d4a0d89be916f09cc7da464d8c7e19323b7ce7126911a766fc943d18311936326863f0dfa06240e485d108de1eac16b860b000227ca1d8c1cb23b21dbc595437582d60dd21c2c2b50d3a0ec41c288b712f243221d0cbab17720e845d649ff9072140a4dec8e30b8252822a1c69d21fd0a563e6800b00e90a2e14a85430516327a3f8cfd1143e434a38cc9ff0fe10a863b082a087c71c641f144b78b0612da4dccd431ad505ce0128172868b13241a249ab81e231723c5c0c327b11b7636e878a92e71ea4328492f8f2e4aca492cae317091a9e0f486a69223021caff48cb8c1e26aa423c22b108d224e114892e8fab000401389728f331e64b6d46998b7e525a2fcc5a114cd155e49282ae854f08a415344f5844e2442193c4eb064d0d1609688ca86472de425b87d48317062c00195d70c9a00042fc85d108d61064230834523f20c8c61488e70eca35b43e58699112612542ab8cc702f90d1632685f908d61744444818b08c21064001808d068e18641b784f50b124c2c4d7858b0ee61dc4b3084070f96))) (q (ReplayFast.packedGroup 6 0x199e07389b88c0b18143334779a0b222dc83c44758cb21e9c62181c90c7218c4230846f08d64064207877f08ea5c2c501827a8b4b41242d2454f8b9e0164323454982fa0e042a78549047a342424f8d488a2319b42409199083a234a13bce1524a21ed20b7c2770dde05bc92a441d8bae21a43dd8885083a17c428884a28ebf1704336916f0dc11d6607d8af28e0f17644de46ed83961bb22d9c1e903c207122d8d41523e116060e58b3689df18e469381a2867f1df4a3b93fa860349ec19f400f8052003c6d192bb0b010b9638385b30b610ade16a83810756290a120c1bd0ebd07c623690b483d74dec3c7841e83c707ac3bc81e30c5907ae0f881eb1b9e0b9418082411c260adc5b68e3d0eae13a4a1441eb85ca40740de82b70f021de40f5846708e21d6463b42e583e2384c15b87571b9e38f471684ef05c91d5e1318003131d07c64cd81f10ef2078c3c3862d130a1de423782b70f020494a298eb723561d5c06a946b16da38b471b8843180d26a629e926a93370adc3bc87870ded265e23781c8856f0f7489a898d132e054c3bc81e30f0e011c15b8e790b1a37e4a1e8c1900cd0ade4c6946b07ba44d415b8997a8d607ac1ec81bb10bd263606a8144930b14146b6470f8e1e433c8648729219925e67e08f23058e42d24b5c91100b103f607e84c88f3b039c3ce49638f5a4a5a1d2c4eb09c63dc21cec3a518da301c1ce8c5e874b1c8c5fa83a5075631524afc00113ee110a4aec7a70dee1b4c36894130c72224a41bc09d106d256624888cb09252536235867a9293554c23b494185260dc2291c293050d020e2918082829f053c57f49339fa619b47e74917806e09a420448d79fde13547a843378ef61dcc2e18336917b1a1c51544b389661402037ccc70401002e005806f026d1ab635680c9068522d602980f72bf9066e273819b027122ce2e793cd2b7624dca5c46298b8a19b43144359959602a41ac8c628afb15f468548af8ee65b5a455c05905c1227e32280d51d29221e38a956a9057169c2cf939b105521f652a825597f6292c61d8c7f1906095462b460f8502000a1efc2b10556169c30783df083d21ee04789ac8e5b00dca38872c906f4ebc465828e904b098c4c64801a8c24de46ca47fd8f5e46b2376c7650e8e2cda2c0c5070a061dcc3bd853d0b010f367eb86ef0dda3fda1c7c3cd14fe0f1a041c38f01051ee6143808c896b1ee425a47f182ee4afa3f6c65b2b751efe35286fc827b1a2408b813c8b73000c04644b5884612d42dc84968f73108c3ba878314b111d62268475269e103c20b871a804b4c9c012479d80060442012c0030219005e00b8025028d1e3e3ba889e8ed709f40014733851e0ccc2e4472d806e08ca032c2f100c91cae2b781ca8dcf415476582751f611b1e0f48384866f0cdc12d46b99dea3ad413a8f248d5758e484543c9866e0f22350d3a30cca266a34ec56f0ebd0a4e99380cf028a0a4a309c613055d1a0e197885e8ce70a3c19b887a8c9b380c1b54293852604322a1c591119a1f3444580770a3212a2183c91703065122149c0cf05260c1c21e846f08da1d7a183c307052603449ff83c50e2a1e7c21e846f2c7d0c1e1498829139d0a4e149830701a2150c10a835f07ee47748e2828325f21dc473686a7072d150e068830705260e8414195c10d8a44c472c954d087a009c23781d121ed0c1e14980d1079e0a0c197821523ba0c1a149c64d01a219cc1d0829306d655346e9843d25f2118c236853d0a8519ce06883cf0c9b47744be843a85270c7c131904d1d9e3d9483e82931f69053e0a78cf88bcf179c08645e1a5f61784b124643865e020a252c331094a07da183c3ef060d18d65a4813515a116ce3968843217916c685a872b216d0e46a5683908b3b281c60d43fd87fa01543dc457d8eea1df43ac457388da331a2a2c5c723c6364229bd1150df9147e2e986f517d222ba28bce39280a10ba289cb0f231513ee1e78cf089ef16ec336891b1af112de11380690051129e3ab86830ebd0dee2ce837a894b027c1c58985098d10a65fc8c010936300a1e4d41b051d0ef62a38e9a8763272c3e543a1874222d20adc77b0ee2056a130c5bd0dd21aaa103c76b040d080e3b58261040629821c2c1ef0262229a181d1e51d7109863b5820715e1072600080590a2e10f413e81c9060609841c284330852008c31990be870b173ca5c93bb0d7a1d443a283b084c30c0c0e48517087a021413e8001070a1b54ac686f70f525a0c34e8ab904c10e16181851704c6062c4e184a48607072428b843d010a09f41318001221a1a74219842306060ef42e78001139e1b8c3d381290d2a27ac10083852cbe36bc4f88dba877b173c14c858f2cf651440ef865508090c0e88686692e162ae4181438589d607d20eac1d521050c76b938fb70b824222181d20d09ee0f241c2831d0606108c37492b70a3d0c0e1c283bd20fe0c0c80244a581520e14374831c888f55bc7e143c9a14a402c8418fbd0bb25c9c9d487be877b5c9c9898fb906063e821c2cfc32626422218ed08d26263f1a181ce1129a903f69d380fc8393145c1318059063a0d941de83c928ba05140e489af080e0c0c55c8384879305244f543bd863a145c21e807f079210ca18ec059088e35b418e94b907790c763d185890e9e0c72223c43d0866145c03f87331ad9) (q (ReplayFast.packedGroup 6 0x24da2e4c01f13a1167600f88b08b37007c4894599803e1b2a2c3c01f0bb915e600f85c88adb007c2cd455f803e16622adc01f0b0d14be00f85788a4f007c2af4523803e156a28bc01f0a5d13f600f9138899b007c29344bb803e13f2254c01f0999120e00f84ba883f007c20f435d803e0d72147c01f051d07de00f81f6877b05dc1de432386464fcc93b8d7b1a55114600f856d00421c820f2c01f03c910de5aa8b371392167207ac01f296a03d405b44099f860b1485c43ff8ef6239203dc07b00050ff602c82d8827321943f5813887bb3b141edc26300050f6653a8d33094234ba165c1310a7a5992066c0cd08a109ee00f827b0d750aae9ee91e912b10a763af93571b2109b615d8e56849b009402c4221810e10c40e44143809653fa072c01f0499038e56b83ad151103667d290a71e3e3ef481980370b8e2002067c04b008e11f2039d0a50bae423a02ac2b500e6135c2d380e7020a038c0f081e9014e01547de8fc51f8619b42dd80cf263e03643ce96130d4d03660828ebd1f86039407180f71f4221fc065802f108e3d12067c0e301ce039415a8143051203a4013839b04420b2c1418823174e57a45eb40558126087c07180e7020a039415a80730286135c2fe91e905560a244ab80e9004e03dc02a8d5f1db63b647698ed1058a19b41ff8ecf06fe088476582831d862e9c5eb85d92a264dac24188c5119a232441a88bb11162354346868b095218943ca88c28127171c2e090b880ab007c15a807309ae169c08280e701c607840f480cf01b2024c02a8053212a404c3ce8221050e1e1c3809131263d024e04980ce81b30ad408280f7058a036483982212c52402a06cc2c500620ad426b85a701ce038c0f081e901ee19b443f8be501b24c7c83790030f3a220c14340d981c6039c07282b502860aac14480e903de0364013837f04420a0c8038517155a2e9c5e182e9105e20f49f88bf32a9a552a110c01f09ae169c07380e30c2603a40f081e9004e1e7435382870a461e1c11040cf803e038c073810501ca0ad4039814309ae169c30982ab01d2078401390b9058a41e41bf80cf00aa014c8499011085e1e74353918b0d0a148c110c3c90e9237920a1c26322c23b12067c0f72361024e07b962c80e7041407380f7014e23f4b1880932c42033ca9a87ef00aa050c01882750b822f94039866f0cda1f1c6b887b71aae42746d8846316e9050e082809301ce033ca9a87ef11fa588407b8fc51f5219b45ea94df1f75033e082963111fa58840498cf1004e03dc76280110442176402980cf1f8a3ea4afe866d0b7635743008b7512ea1f5443f88c5009222ec7d6802f1e8a050c0928fb10d1e3efa067c0f70b8258a2049c263020a58c447e8cf1056a039c0f480f70196033cb108283044e3eb408a829d0fde01541368b7508c60f6410f80310b820ff4a96866d2076024c84e429d850e0a7414143d991fa039c0f48fc51f523eec67882b501ee588414182870cda2f543f7829d8e02220c42f426dabfa23fc2e68fc484cf4dfc21b421184220d9a11fc03104ce10220dcc71903722c020fcc50d288d078e2878d4682e305c451281f8803f007c371829c803f078c6d68dcf0076007cb1b8e3083c7078c3e08e3c83c7373c3ab81e3124a0f6c6c280371c62372c40287b704da382c11f801f04720f741ec85d32b4e0da49ea89048f83373c0f18e311b0a00dc3ec801e87b7007c71881e31b0a1b8c48b429d84da382c1ee829c84db38c41ed83dd04da3824a3283470f810c8612b88aa84db007c190826d068e08e41ee828117511f0671e87c1281d08fe460823f014e36b47098dcf124a20dc72e48c18eae078c49289c0917b18042a248b7a02642d48579057212a133c192448d891a11e244ac8a709251b0e0298e430dd2494436148859e4e03ec85344d989b2228a361c26f0d8521a687a846d220d214634491fe908705ac76745118b76144241bc4eb1c252076a9a8436865b0cb441744f78bfe13da258c5b71c4a16643ae43158d2e12c214ac03b0fca510c14a880c824f079c0ef81ef024e0cc492483148d0f202c46e880d00761a1c44a88bc80f7078c03d42ef8b5e0bba3f8c0ef13c91e763ce88f483e707cc41b47df8a961fc23dac2b507450b4e32282d28f33021c21e46af83c61aba084c0870211160e1b18002840f0ed43ef42038406160c10340ef804e03ba3c3c91d050d06562c181948417082c3cc4781903a0a1a1c9c3dd07251c064be82868bf3005c460456392d20a1a189c3db13690bbe2da85f885a7158c502427f9a8621420c8c5cf0321095e01382e101de0b5a126c675055d083e9288e4283f7012c8a9417183f607f40ff8a1481df021c17780ef0c16244426b91c50222077c3808641041e0f14126817105e60a9a126c9110c16135c8e282d328d2095c04695d7264d03be3c0920f0f021904177860b1222135c077946905a608a412b808d0222077413f824d049e224c9938e3f0132032c189925a84af0a4c1b340ef8f0204440ee80ef021905c617e8257049624b44e640ef84522754320891128d20b4c9e48e3f0132032caef8171061a03ba3c0c9112b3a1f2a3bfc47100490bbe9e4810c85a7021c2e782d30f960bbc114877f021a4f2471f92f92b963bea3bfc2d30b9e1f2c3a2873b28d222c414788930bca10ea169c2d30219) (ReplayFast.packedGroup 6 0xf543b0425592f21f8c5d084e70ec208d20dac28703ba077c1658d0482bb15bc063889f013a48449df93810776221c2d1802d01321e7c9cd82af0c9a2d349178bca827b15bc063889f013a48446fc813d02ba06d49cd825505620abc32685a284ab3e940dd8cf0836b227c04e87ef00021e7c35a86f30b9a221c1ef873f19e1057609e889f013a031c3f79311185200042e6901f00cd04f609e815d113e15bc0da8b0719e206bc2d19396836b37e444f809d018e48441dd87490e7e06ec0d8828f1f4a0364140913d06ba34120aecdf90ade1fbc00093110bf6012c9e887db1ada1e7c37f937b03761f1c23c413d913e4c44614879f0237194403340d9850e0a0c2e6895a818f031c06c811b0ade1e3c23e9339091a12ea08dc09d0fde0004063813d01b2197480b8665113e046caca872a8237227c988811a827b027406c87ef0002031c80b8665113e4c449df95e302373e9461440d9818e027409e85a10ba6036408d81bb04a9046e06c81b503821fbc000809d202e4844aa8811b2ac212a4342856702be057404d836b050d09568a487ef113e1994adb93810cb203641cd81c1090e095209ec7ef0002027444f86652b6e4e0433090170cb2484475686950d2e452406c839b038206ec0d581b504aa121c02483850186046c27a813d0c1e0a1206cc7ef0002027444f86652b6e405c9888cf11851031e06c87750f06227c04e9311050e0e4c37f80c7067d0e4e1c980d9113e098c90883c3102a5bb21e1c393018f19ec06380d9050e010414087750f061fbc908941b27025bcc678922f036a562c061845115550e4e06c878329c9031e06c889f0efa1dd404e87ef00024844988872303260a0414385c30ade55b46a08fa5067e3fa41c988150d66031c35a8efb23ae11ea1c9cfa520b641a48148f151ab2200219fc7750f06174c37f84312b4e140461740d98ade55b419f889f0fde4c4406c84790cf649147d28a4281b315bcab6833f113e1c8c0c98479248a036219fc56f0efa1e0c04e87ef00024844988956d067e197c4a5836b0eae092c0208ce91032473c301433f8f1e06d40d587ef067e0a0c1c98930867f19ecae8956d0f1e06d43ba87ef08a2227cadb81ab04fa120c2b681ef0fde1e3c0d581b50906010444f80012622030c6d196070d0a0cfc688806721ee22dcb10866d2c5d0e4e14190e30a4e0e4a01fc03f15763eda01fc03f00763d9a112d3811bf24f1a078c421160d027604e80bc8143211c555409d8ade166c2be83bb078603c411280a1013a13749088e510c9a07140f4879522b119360f0957f05f9166e3f7859b0afa0f0c07883bb044a02749888723032615bc6638479248a0ca43c480d881e302843f7921101e200040ebc9d506d503c6112857d0b361fbc1e18625013a1d54a2c83bb0736137413193110e46064c0e484610ace1934078878d03ae578c179954e8c9b176c9d08db3198e21f22cdc63b2b92342a2bec225013a1caa112c59b077608940e0857d013a1fbc98887230326473c3c388d903ad0896458859b038215f404e84dd04c61fbc98881931ac63ef48288f6d044a2aa48cd459b91621a722bec63b0f4215f4ab38678827b030c32640f1844a075c85290a91f7a3db48de85bd007604f482840a181e21fbc05040f19c8a15bc937409d813a03c4722809d0ade090423e921106d64c442fd860281e31d8c457409d917602743f7889f009611ac31d846f08c2166c078818b0eb637e4604459b8096227c26e82630fde4c440c9878d01e2226c3b28a0881e306c405b409d91761744235804b113e13743f7800124224c4431d863308de118489983bb0e9a1d0c04e88c10f1603c420788a7108e04946e1859b13cd230604e82630326176c3c6c78d21523ef478f90990b961cb245dc7ef03911376459921106ce13741b8409d813a35da459c89f0b7116662cc825e835b4c440d648b18fde265a0ebcfbd1eda075c854424183760902455d0df21ce19b4872467788c219da3b8c7710f4253ba43fc87317fd0e0e3d386f30abe173c01380010d662b641c14873804e265a41ec4d120e920de15d8e72906b173c3a286330b0e16da281c5011272140a209c5bf082520be023943c865b0cb4483482d92ce5754746427b9b4209ea411c4eb09a23e52401c46b03911fbe0438a808fd7015408844bf805212fc40147618ec22b2a3eccbfb0756321a3b0c34b189917762cc85dc82b31b54332924d08461d840ac855b09fd1f1e15a8fa505561e123e0d2b71a5d1e7646b84cf09ce3d3a258d37b0bd612c23cad24508f11e1e4a28c111eed0d4e439835314251dee91f80311bbd1d7e5258c8318c63294637475791e60a1a399c1451ec9049e7728ee304d23bc200fc01f024d12c600f84b0801f007c00740b7803e02da390c01f128107ae00f81ea8ceb007c33a4719803e22ca259c01f09650a4e00f82928d97007c39944a5803e1292041c01f01051a8600f86a08793007c1e44673803e19ca28fc01f0a3d09ae00f826a82cf007c0b3462f803e18ba353c01f1059177e00f85de8d1f007c3c3461d803e1872263c01f098d1a3600f89e8809b007c026415b803e056a345c01f17d11a1600f89608237007c08d4607803e181a337c01f13d9189600f89228707007c1c14613803e286a0b0c01f02c1180600f892a8bbb007c4cf45cd803e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec077812b066609ac01281070875007e04d80270d2e08ac07f808b0e8a1cec07780830bbe007c199826b019207dc01281050875032607781e9098e048c088408b8d2e026c064808b098e0cc438a81f70716046c091c91f0005046e08880c981920344064809b04ad032634b809b024604ac197811b0191048e0f7869701fe039434593ba82371a5c04d82b519e2040c26b868b0d79040e252808a81ff199c073864281fb1e7c9dd40c9935e02c63e88066810708ac75680e90105026e3a98751013603fc21e809b81361a5c3a987490ea21cfc2e980c90d7a02c4a8e8319237a396400d80870ba61a5c11587b90b9a06dc21d40b1810e4a9401386970d7a08ac2968efb01fa4604058808d065e24a2058c6bd0dae0d8c29b409b8ea61d4434b822b07720c6c18b96c10042026c2e980c90d7a0344058409b8ea61d4423e80d1013503fe043809b08f903f609791cf01fa178426540c981361d4c34b822b0ba6032418d83172d82008435e80b1816211e2064c69707720dfc2e9809b0e92032409e86bd0de626bc7d2811a81931a5cab28753019204bc0a580210ba6026c1158ead27f61d4c23c40c98d2e174c04d87530e9208ac23c80c915b219da064c75301361a5c18c8479135e03241dc837f0ba6559404e822b02063ab4091814b1f4a07ec07f41038ea61a5c18c85d30e921cfc115852d105626ea064c5d301361a5c3a987490e7e08ac08185c30191040e1dc837f0ba6026c3a4873f0d2e08ac08185870dbe17ac56c8ead07ba3e9439189af14863c7c8538fbd117a40ca081c6970ba6026c3a9822b019316dc22b847881371a5c04e80c90772005418c87490e7e08ac04d81030d6a33ba081c09b0d2e564c35e409b8206027406483b9002a52443a9822b08e6026c21e4103813a03241dc80151d6e1a5c18c9491076a0dfcab287490e7e08ac2e98463135e012435e827f091e14b410d856d02be0ce4b038d1101fe176cb1740ffaa52290c7b640c9813a1a5c18d8015077e0b3c18b81570036559411580ff0ba6118c4d780c9027a3ab405d821b0ad903fe04e8697063600541df82b500421d4cb608317239e52a43a4873f045611cc05880ff027a1b2c19d8281090e36ac15483f081ff027434b831b002a0ad416783bf0ea611ccb60802101fe08ac18b80b102ae006c8e794a90e461e0c9fd848914aa040c1318487007e0a6c0da8fb721163a9c83f41b58c52064650f8fc481ff1a5c18d801b00421d4cb60819101fe4fec3308a5504ba169207fc697062e473ca5487490e7e04f4365833b04ca03fa0c8d1cf2952098c07f40b18e921cfc29690170161048e34b822b08fa4fec2e98eac81bf009c0008ad8818f07b41eb40bb85c6037c77d4013802646ba04ed2110176227c001808d06e20274063871503221732063c1230176484444f8003018e4c440da9073214a3b4c7de8c3f2cc609d454e8519173906d690880bb113e000c04683710f3e031c09187ef013a000435a86f306ce4c440c8828f083e06d49d0842d16be08da0dac001182e110c21d901f24f60f720c8c123018e4f02091c0bb0fde484444f8003011a0dc404e80c70002305c35986b50de60d9c98883bb027a405c77d95e305da048c221843b11460f72091c8fd00cd040e1b8837b25f9031e04e87510e761d143a780bb113e1fbc0009211018e072c2d5810306ce0dc44d38e17129642fca5a82252c7652a4a024103817622ca063c0bb113e000c458808c81833d147ba82c51ec902ee05d809d018e227c98880c118521acc0f282808183030404e80c70ea21d3c899810302461e0c8ac87ef013a031c3a787510396048c908819081130a04143805d0111064634887830b9e1cec3a281910d7a52d4140852d0111064600086f303ad048e04e80bb113e4c4409186b31851048e44f809d018e1cec3a2828f0abe1d443a781cb02064e04a5485ab0176173c3f7800124224c442db85e305020a0ca02836b250639640334103813a031c3a8874f0b56072c2e787ef0002040a05dc09d018e173c3a8874f0fde000405d81cb0b561d94081c60b02061a5c89a8123112606444aa93390bc607241a14103818e182c44f93bf1bf20ac205dc0bb013a031c3f7800108de275406180d30392040c41081e4817706d404e80c70ea202ec3f7800124224c4423789b103b607ac80b85da83d71d443f981c90c19076e2ce81e503920a020dac63b018d030645880c68177027406385cf0e761d143f7800124224f2471f860b01764efc34b8893049e03041b58280835b255c3ff41ab92ae1fea0b0c95703b505764ab88c2827b1d2439f828e818f031c685813d113e06b209ec13d0ade031c44f809d0fde0004908931102ba05840098019004206ac04c9245039647c42b387490e7e3fd4291828f036a1bcc296865104a906d6131939b0d7a0ab42e9864d2b16121c1a683768357030c7d24161827a15bc063809d0fde0004908931102c23e9467887490e7e0a3c0d58e750ba61ad45ba81b52de6329c1b541b5874a0d620d5c28f0b4e4e6c30b86f30ca2118c5ad416182ba04f42b780c704c6227c04e87ef000248449888193056249142d3859f0b5e1c449cd868b0ace107c3cf852d03d60a1c14086d50af244f426281b504aa06ac0b08115046a3d8c83490651f66418c26d8c830c4237a211acce3046a) (ReplayFast.packedGroup 6 0x134485084e31b36428a0fdd099214e3c7c6c8808f0f21005e0fd8ed3002e09ac85084cf214611ac2368431103e0992135c1fb25063b4a0fdd0a51f7a09d413590a909ca134c85190a108be42642358fbd214a170480e81fb1e3e207c0c9872c84d709ac850825f107d09ae8528fbd04ea170426790a308d611b422f8f1f103e4264396819302890996235804b028a37e4a6d930b0fb630b212fc09d03f5097669f9099214e17fca1b85211b62216c433844b011e407478f42578ba6569a129c6eb2af9088604e809e839f11b478f41cd8dc655f20b2c641000205940e781cd0979073e9ee81650ea21d3c35986950d2e073402d8d75132e108461741cd88c207220b2c7512d5a1d4431981cd0d6605920e6c6410c66000475685b7039a04120b2c059013a0aac3208697244a073c24981ef067a0a841d18164839f016415587450e9e19042308469244a1a5404e81c900b208841fa82570f6a41dc82c81cf06b1088604e8697039201640ef833d0442095c91782bc84430724b5641eb8bc61812082c73b03d503d670a88fb0825027e12e80010392012c04f81050ba201640a2943d08c237e420384bd0f96097c02e89ff1b2606c407a84550ed610ea082c25d0392012c02c85d104be027c110843b273a4434000876b09de16a400189d9287a37e44b886a30d765a7c37a8365278e04146c942218cfa08aa0c7c1df03de16ac266409f84ba072402e822100b2174404f87cb080e5984add93cd031e4974138825305061c042b180690f6619ca129c4d91251063e12e81c908c200042e88059013e1f2c025825f1072101c4a9926b0a0a1dcc72c94b9085656ec110814526da064c131828304a61e3204fc25d0392012c2e88631221a027ca5a876f1642051a04fc63104ba0724110825f00b2012c2e88461013e0a0c034826524f6063c44b84950d020784441877112da0512132c001050617a42db910d1bf20bba04fc63104ba072402e822104be016402585d108c2000413285e92a6a15d40bd80690b6e54bc3f6969f0d2a0494014894f11be027c0fb821b02f230a40d888c711d2198c16184e50dd21f02132c25d039218c402e82210ba23b141168a9106d226cc09f425f932e09765e2802483171904319875502a61d2c31d877f0e9e08740c5425b8f86290c1d482d484af0514a9488151ec508be0d381b103ed01d601d822f00e909561638fba846f0f4c6c8412d825a56920d1c8a90f89042e13c837080bb4c2c02e8255021616243d1822a82170954401805d80ba163c12a967b0532077c32b86550efa258cb3e87ad000218e40d1846b087a3a4400188590216022202ec9af04aa4c2c02e86fd07f208da02ec25500b20174142860f00bb26bc12a80590f72017412b840704b61ea49da425b84aa153c30480590b9e56ec2c4862d0d1a11ac0f094b91b1610ca12bc5cf04aa0004886967b0b1e1eb44b1855f15b257c40ef8697067909563bf930c84a7575c113810d049a072420387cb279a1a342358461068219cc36a89df0c2607842c6817d14860e0453486a913dd093e25c8b288457072423594092cda01641158671039108de02c822ba9720f3c0c542259ec23d4415d8f9c82eb4f744e2416182ea0584424837c842f18c443642038b8e0b1c39641ed883a21d20f5c745051d07966ab848112de21aa0e1c1451eed006e1ee82630f56006c0f583ed03ca4a5c8fc82630f56006c0f583ed0386079400191dd03d9070e0f29145038637c20f2c1e5013a1d9a0f5c2630b7103ae379813d0d661ad477d401b84c60f748a2801b0f560fdc10a9217000603ac4fc964b1be207b2075c7ab04c60f748a283f7042a078490b8003092e080a00dc7ab07ee077413183dd01d6096c12c85a70032006c15789f481d7098c1ee87ab07ee08540ee9217000603ac0f5821704be006c4fa96270405085e0f5826307ba1eac1fb8215242e000c2f18203827e07b62ed88e883d7098c6f941c389320ed40e18a5503cb096c2e483891089070e30a89e3070e1772080d32b03ca0d1c53f809d03d604040e141dba31610bc2f2830083870f1c1ce907d281e41e2080c1ed03b60d1c33d89d90502094c11c81e514fe009c52d910d267e070c06e8183268e18c4101865303460c3ca86839907360a248f482e90d0220cc8f387e1109a0a1c9e1806d0202127463041ed83ca0d1c53f922e837312740dc41eb83ca027435d41e5868e009c000867b03ca16bc43641e5804e00041a3873083b719ec1a381db0f4e29fc1a486d71c2e1be42e786d70df2009c00089d90e62268c34b86da83b70d1c53f82a8835730140d541d78c460a920dbd4ed233106d62de82750529057e13786c282af1ba401d87e5293a202c2cb88dd26ed052e93d8069097d00e601c85c5101a20243eb886311aa1f2420a85551b2904e6025869729fe15bc6fb412f89fe1a54ac2412babc22a7a091c3a509ce3d9a08dc81906cd04464fc934906dd041e01380010aed04160138001078e0ffca7740ff87424f841ce40fd82720fea077c4530fed0326438886b101e21dc2c940b181324eda041c6b50d663bec4d3401f8136483c00f86b501dd007e04d808301921a5c38a91a10cce0c6c010911f19e20c5c00f821705b202c2077c0870115032607e808301361d7404385e6811744c438e4083803e026c34b822b0e8a)) (q (ReplayFast.packedGroup 6 0xbf419a81f683f332e400088948173051401ac09d1b4100ae05c8d691d6225dc01a84610ba200ac043843100ba00042ed81e90d3d049e1d083cf002d00d605c8d69004e00040fc813f0caa00d4ac690bf107d00d609f87830f4e02e46b480350dee174c34b80de806b3ac405c8d690862160c0fc8e5f0cd21b8c01a803b006e3b940938eed1de23ba42ec85c10be623143db82fe806b3ac405c8d690862084c11380b91ad23ac410b858303f2397c33486e30bae00d47a38f43064a0bfc3ce87b708d6231411885bb0be100d6758858303f2397c01a8ef706563bca118cf05006a3d52113cf4f006a3c0210bcf53006a3c0a109cefd006a3d2a0fcc657027d07b6104819a838f3b144af800a838754a40e141a38d1642fa0cdc7970a125b920cbca430aea0f745cf418f842615ac0e34161aa6a592c24b4075881241e2039c1330a8206642c0401780ea01cc235846f022610c4022816105863c5c4128fb520de005c82c416180ba021c02c8161031e59bc033416180ba021c02c8c2880e701cc78b819b032e41e40228075022610c4043815308c61abc0e8867b02c24ad404c930b19a21f6c87b416183a216ec67887410346058431382730dde075639388d2834716ec7ec8fdd1152068c33681ec833701cc83c81130862102c7f190cd21f6440c79b88690b8209cc3778da508c6161446690fd111612040e884a2832f01d44c682e080e741e4089843103aa065c0538fdd21f201cc0cd82c9006e175c08741d59fc6433487d8273002f00dc00b4197a0f2044c2188fb520de1de46f34161a18e433486590c30a22431203ac0750862044c022819702c2174c35d89af02a607540f4846126f6095cade8d6c83d312f424986950d2e1b1a0eac11302c2065c0f484311eca07e435d89af04ae07520fcc07303f107a696686ba82c33d94089843102a61b8c7f580752cda07e40b0846f08c2124410b822682c310c40898f650dc607e403a966d008a1bf42e9922d1fd6021ca1081e908c612440b0809d261e00742a4816d219107e68808fdd21f2066c01d957c83d33faca10966d0dfa1b8c0a9847903f2089c24b82f7089e07a40f79019157e14da113c1cb1eca058604387c302c205f20fcd1011fba43e40cd89772af9044e08981451eca07e4235822683f3044c0fc8f65044e11bc043822700b259b4a94907711ce3c5c27385850ed1089e0e8867b2af101d6235846d00e9044e3b5809d022608c433d8226846311bc04f81ca844f044c0fc945d0862074411396c92cde43da113c1d103f210c41134113a04a07e4a2e843108d6074433d8bb50226089e94184ff21ed044e0e8811283f310c44e7805d23f20dac0e8867b274e02a4569851519190756043910502f9066e8808fdd04e6431a0cbc9192db9058609a801c82970c2c4d785231bed044e1318f651f6a41e4801803b0e0d01d60e8867b160e0b846014073a18e1bbc880400b80e6000c00540178dde55f2005c073002e3db4474800b2146139c5d8400ba14a3b4c00b8f6d02d623a40898fbd0b8208c485481d50ba60c54236907311ce3c7c03a9457032e002a089cfbd00e6429411890a903aa174c00b8f6d1c42414408b819b2016089c0a58ed311d207e40b5923f0c6e139c26a877b100a203485190a1211e206c08987cd08da1a542f49535228a390c03b8f1f0b6e0b8c18f800900a2013c0fe80ad032e17f414b830506121c2c0b041f99f7a429400b8f6d1da623a4ba2419b802e3db4852803b04d2238c40687cd02960dd4769414b800601ce85281d5002e3db4131807320163ef4141803b0862423c0a5905111c6091440287b7236a14540fc414b83aa08c485485d300e6005c7b68fbd0076402c85293bb0dc658da039c263214a075400b8f6d1f7a00ec2e080731da609940b5907311c620343f487cd0336390c03b90a30296002a039c0171eda00ec13190a503aa10c413e807320c21bbca4e42659f7a098c8528231215207542e980171eda3b4c0b5826520a2511c27384d5214613c485042658d2e026c35f425d82da510a0eac43d002e07548418fbd046f0f6c9894231846208dc85286e90006005c7b68fbd0152172c276826306c61f94405868711ba4284a1c8e7a846f1a9405e42319da6005c7b68fbd214a06d60b584ed0369052e0cb81ce802f429400b86e30dd242a40c686ba802f099400b81fb20a1005e132814b08d6428c12e80171f7a42942e08231215211bc2308f1f2132023c11b8805100e219c44787bb1b1a17dc8508595158a50da11bcfbd04ca052c2378f1f006e097447190a484631704a1c88f1101e526401b846f1e3d052e132825d002e3ef485285c1029642a4374823120a250e447888eb101e1eec91f8da51da610c4847423184ca07ee025939c8297429c1328fbd029600dc78f8463213217fc23690a304ba42940fd85ed20e507ee2e0872f187e18ac8d282308297099435290a704ba3ef485285c10266052c851846d0272117c78f881f20a242640fd808f0bfe1cb429082370a8a1b84a1b81fd0f26428448183a70521052e0a5818d813a05120a5c54104ca174c025825d214a3ef441f86bb0d7e2edc371966d0b6a1a4cb1b949d0516402c03987f7031a11340a54265802e420c7de931304bb098c00188e8802f3ef400b90831cd6138c26890a32142097400b8e6b2106) (q (ReplayFast.packedGroup 6 0x4a432b8111278e0f1c0c18ccf073104460b385d101da000400c81810cea24ec3e98a8504210436062806101da01640b385d10002118404e86472cc256ec10b9361083211bc235810d088615241ee931b118d04364d585b0818b0184076805902ce1744000846f0832118423580c5021a065c3b287f1278e0ec400c802118660f740e384431d5a1a5c444410d81da0164062816708d611bc31d82170c620184230810d06464bec1568204821b04340b3863b042e0314235846f00c2081407680590fe2231a086c1670c76031423580ed00b206cc2f79076818b059c23580c50c76085c08681b302563dc2086c0c50c760184076805902ce11ac230846f07ba54d408889db2c76231c35c801913ba57d4086411181da0164062863b26920f3a062c06101da01640b3846b018a110c3e1817d07ba0cdc0f586252cc20e044568555118d0316076805902ce11ac230857507ba16b406287830eea19bc0e140c582ce11842ba83dd0c221242030c121028203b402c816700024e442378217083211ac0628205257247ac0f0806106f10316090939102ce03b42378461092a11ac10b81110e8e072c06241118242000c9c8816701da0164237846108d6085c32d813f13b2050435d89270a7a0f3c9c88193038a07848bb8111063e0cbc0bc8eb10d72231c33186e7047a03ec75c84f310a1048600180ed00b2059c230849502fa050422183dd08d6106423781970ba21ae446381e5013a1f0c12d85510a9602b40cc8b6f14fa1d0c1698987273e04346968121096d079624a80012cc2277c5f68548821b1c0c223810d1f763ee40f28fa883ef0e8c38a83a0821b1c0c15c810d11de059c00582b908d640dc81c827500ba161451c41c9948a0d3c50841bb95a20d3c627415d8cd61c940ae41619be605820cec62f079d058612c806102c105060ce814103760d841b280ed23f2059c4b5846b0036002c22185ad037a0274319804d0387051466341bd92d6059c10b8719198d06760a081bb06ca0d84334863b0c7e006c0b38217033906ee0dd87af0c76050407691f9001619fc32c816708d6085c35d806e837705040dd86410c8a47e40b3846f08d602740a280ed0016059c6b68c2901e2331c0be8423005103c6005809d01da1d449dd8747186e03c49d087c2837705048fc80ed02ce25ac23594b9042e331c005817d07b2016c2119358828305048e987ab0eed05064b585b903c205040768001037606f4318886d0d7506f62e794b902b6277c3d58b17011106ee8fc81a58dfa273a0a0c0ed000247e43208633028206944e741afaa4e070a0d2c7ab0439048e1d28123210d06760d2819d025506965da819d000606bc3ea81a506c206cc21e843b228a253437180271f1e20ec7cd8ebb1ea23d7407d823f1dde21fc11241af84322ed20d2d1f9034a0a5c33d8003004e200c00581b309be20ea0d2c1a50c7a305a0d2c96512ba1ad4379868b0706037c3fe8525055906765da87a7080606941d981af033a4a5c9a6419d8faa2ed40ce81a5035e0f040dd887f02ce11842e8822d2d6a36842028419107106ee20183c107660e3a0d7c67b176906969b78bb4833b4d1c5da417582ee0992039c16708d6002c07680730dea1bcc2af846f000201748598175042e153c7b9847509ce08020bac0ed00b20174026863b0ea20b0c5214073a16603b402c846f1e4a516c161907900e606747b98221166d059e07681c8828f20f4836411b8cda002a089d0eb2db903ce043872081db021caec40cd819a35ba073c3cf0409016e219802980b200042e884611356103c24a8493092212f40f080ed0f061dd4add841908d600a402d94070b1a35b449d809d028a331c6b082fa80b700044d58029280e016c37d8d6c8187021c01280d10f7101ee14d807b03765b9a03dc07b0536011c9ce81bb02a606bc06186d301ce149c07985e9023503ce001843a81cf07bc05b40c3853606ec0a9804701ce030ca1e8e5881cf06bc0d2807b183e039c0b383dd0459039e073829b2b1a06bc0d2807b000605d40fb952f05f9039e0d7807b00060a6c023809d176e1bcca1e80b7296a0d9c34d85f912760bc4451843a80f70a6c0de81af008e50f405b8df9028e4e64079809d176e01ec0738997022610cc2458e908227011c9ce81bb0ba6044c06a84350739039e14d81af008e02dc079809d176e50f40a3939901ce05d68f7843a81cf0a6c0d780f3013a2edc0d2868e80f706ec0a981a5035e01ec073868e81e737e40dd815301e601ec14940f38532307c00588d900160a6c023943d037606bc05b8299273a307c0de81a5102211bc12081750bb603cc2b1958d0a6105d621881131ba60e541ce85db02ea0ff214dc047287a307c14d860306d50a6e60f8d6d0376011c4e9869a853321cc33d429790fe19ea061c0c31b4506160c28538852b176c0054291acfe0e420ecc35503b108a6a2e814480e7029c03941a38452068a01cc2c10071041e32c810684db171c13642858db20bba102c2d70dd9076610281d884ff08a428f41b9942606e44904279880e59845c5426fac323c52135c9331fa909a66ff911a84cb4d6c1d6924f128d02ae05584e0849b1fac0864245813257e2118c3c7013a0f1207ac5bf01e9089e48a90ab09a2421a10bc46b013d036606c813c819f011c1268047064205140df80ce8427) (ReplayFast.packedGroup 6 0x6e205ac027176a002c061834701e60094053810905122a5c391824f025e126c04c8793001e02d45968b95178e370402a800d089a2f3205ac025014e03cc06183472386213c16680b4825f1c8c5e78b9d025e26944804109804a03440848215004e2ed400581bd0936070e061800f010e570497c824d09fa2e5a0dec087042a03cc061800f049a2e72084c0c3004a1c8c013800b01a203cc007810909f63b7a084c10901e608b20dcc723049e03cc54b8027176a030c1a380b507ce28ec0848bc681e720a48fc80f2835f009cabc873281e7553407941a5885615fa079c0c30d7603ca0d1c35b15a506760138199849a3b7a0cbd0d90cda436a0c4c8f7164e078c69a40f58f4e408a01ec0171eca400c83c905920da13ac01e80f4830b1704139825c82fb02545da405b806203ec02d87588223133c6c640b5804e002c76f8109016904363118c86820f19b42c885bb123503de07b8053116a1aaca6441058ec2318a080cfc31f423f147db80f18cda450a076c17d0741038634a8104803b008c076801c819b02546414097800225449879490812b008c33d408d801e11f202fc02301da007400540238c6218e40138001001e023404a819d04c60a1c140808500be17a42db802310420084083939d03b5008e3188639004e00042f485b70282003c436805d004618fca46865b01c2025c066810103622c2461440e18bd20194a51828504e103360a0800f0c62009c000886d00ba008c31f8097020230a48858b0905e206fc30092c70aad025e00782f906a62b9a04ac63f03320234011863f0c6218e40138001001e098c1438281010a017c2f4805d10da05042db80cd00162b9c0808097276e00548ba8095020e4ae474881b90222275a066c631004e0004007886d04c6008c31f80e10cd20334573831d004e19a408080f10822422478c86ef02da48da078c86510ba203c3dd95071f861bbc2c840cd9ec63b9c7b38f732a3e1bbc45f408d8866008e31880270002003c43680cd08de11ac31f863b08c218c40138001001e0174011808d25f6005c0788c49086e4c3c2d581850e2e582a078c1cb04920eba066c631004e0004007886d01e206244bd4023804e003c0118c4901e2002a011c19d032e043423084312d8e002c235863b004e003c01180cd1775067631f8199801e16e2046c63f001e02340cbc00f050d03c600080f1001e0074318800110da2ef2066c0230a2606e46be80cc804735f43e0401d8046065c00e843112d6003c046800f0046065c9e8801d92d600720cbc1970eea1e0c01189af001e1bfc28e4197804618cc00085d10026065a011c023032f017400781a4821b003c4b587b9221a4ecc218805d0ba218eca37810c8313009c00080f0804725ac0114183a12a53ac80941818ba6051405c8df9086a0aca0bec39b03ee243a0bcc1451ec6059e31a8c8082af1d740fb8f64825f2e743118bf082533f1485e90b902ae3dd2093c6d5025d04366b68de508b212ca082c1250a66495a078c00f0ea225ac05986ba81cf1edca9940e583122b5a066c73920c902ce6d0886d0045029659f8a8906962cea04fc6bd27361a5425940738b5e113c1a0406fac663d12030cba102d6156202dc0090165016601b87dc809b405c09e402ba3f2292c6408c830942002a014c24d180500661b289e0801f006402d816708de00ac007809d005211ac10b85b30302072c026806113b205041b5823129de264c682808a809b0164026405b88c2059a02cc46b02cd01360078061005218e401380010f4e04a41b2887f221a27640158019013a027c0e589832e1500ae0268029001e18c48f48681279200649a3809d004e0184334826313b244340b3821708d64c3c02c86e300565c2c0398591119e203c14588e31f81016604e86bb00de002a026c167009a00a42e8800f0cb6006404e806100b20dac3fc824b03c207bc49a91eb042e11bc153928480b35b34007404dad3e003a014c63f001d0066007863f0282059c01480610032049c141401982ce00a4007802708de0004030827d003259ec026819d127a438c1d0821b0e6a03143b28a3e809b003c00c813f06d50066030827d02ce00a410b800f004e11bc32a865b08d608ac02695f10032589c073404d86c6438c35d810d04360392014c63b001d004e73a8104801f002c0b380ed00b211842e8800100ba0184007846b0832004c20393cd0e32085c4e3878702fa016c24a80cd0d8e220c9ea401382ce03b42e8800100ba18cc00984c3009a176a00ec1650051004e007805d1ad9003e00e816701da1744000805d001e04840be846b08321e1c04f869b0c661ef2007c0ed132e00748c0800f02ce01642e8800100ba1aec235939b013a39d40a295bd06d603c4521400f803a059c076805908c21744000805d273213fc72c86dd0846079c0ef81ef02fa11ac20c846f001e004c26680a50f0e068c3e5401d82ce03b402c84610ba2017403085fb03060d940bc87190d2a02743a8801c82f3059c076846b00ba04840bc817c8307059c076805d04ae04842ed417982ce331c12f81bc8243108c02d401d80b200041a0800b003a096c3e1817d026a3d92088d12f140104361e78765035d031630580e480c301740058141018a059c237846b021a18ec10b85b308c20184076805903962764a2c86310ba200041b887a7027e)))) (q (q (ReplayFast.packedGroup 6 0x320c0e1864b25d215042a38855109a214c3ae8c7f1102479c47080ef051e013432480bb18de088488d8091187621bc05685bb04464852077c6d518ea059a000c6b30d6a0002015c73d005659b4640402b8046318c04e8b430e2a315c1cf871318fe03a42a3864b13b2320a011c095005500060118000819f224414840c580260d5a059c27304a5020604e80b90d760ac481596e7073901ce005806b812a070a02ec4a1180501560158c14807b1434637401580ba004e4b580230016007400983e50282005404e8407048200f42b28055157249ac0df814680ab008c4b5809d080e360201ec023013a101cb30822705ce048c096815b036626a200ac00b0046004c1f2801d12d600f42348471002a089c17381231fea056c023800c807b002c011801307ca002c0118141038e06e44b5823d040210a400e8433007a089c173815b0d2a0874124403d8046003c30c85410316077c497884f11da1b3439b87bf025d004e005801d12d6008c007803d00aa01cc00982e700d5004e01185cf29721a540ab8633002501ce02a803d001600744b58023001e062c20394b9024201cc92e8ab880ab00f44b58023001e01540c594b9017901ce4b580232972003c035cd7d04350156005801d044e008c0e1403d8282002c00e896b0046186401e8073044e320c64081eb0942015410680b30d4a173c06782112cc2021c07783ab01021c1403540b3801e1bf2039c00f0dfa003c4b5818b016500f60a0800b003a008c00780730316119420384951fd61244b41881724ba131492b84c903c207bc2b2888d018a52341a2843d079610dc01e4073801e1bf401185cf02b6033c10886950c1201cc4e340cf8d661cec10e8164815f1a4c05740a19fd61bfc4db829f02cd00860678ca100420282085c5d302161bfa07ac78f044903860c8908a8003000407a409780020382026c001009900360068096813f000404f4073800201ca059c001016504860068120839300340e4424d801a0a52009c001002500ae006802a8493000413c4245801a2832120c00d056d07a600081e8847f0034122423d801a096a0b2c00d02c902c600680b08457003443c40eb800203aa077c00101dd020e0008082844b00042584221801a1d7a10ec0011069086e00683d882e300340b8421980020d0210bc00d0a91085600695f8842300342a7420580021ab2032c00d00c9080600682d483ef00044a841eb801a1e220f3c00d132905260068148802b003400a41e5800214fa0f1c00d2569077e006838083b700342ed41cb801a10320e3c00d0f8507160008c188387003446c41bd801a26220a6c00d029906e600697168367000489141af800233420d2c0012c150676000871a83330034b59417f800205fa0cac001203d059e000901882af00047564153801a54da098c00d2a4904be0068a688217000473a41098002389207bc00d22e903ce0008da281db003450e40e9801a292a072c00d14ad03660068a4681a3003452640cb801a2942061c00d142102fe0068a30816b003452040a7801a28fa045c00d1441021e0068a7680d700345374055801a297a014c00d14f5009e0068a22804b00345274001800200363f7800c803f1b5c2fc400d8052021c061800d052600940688027079e1cfc00f80bf25f20a0c42f962701b1009e06180870526009c8ee93ff11720fbc380860704cd00a60a280c3010e00341498029042a47749ff835f241e4be41418c0d0a2d00a601280d10186021c0068293001e1e6423680550dea00a40e881ae80ab030c043808b0f32030c0128087001a0a0c97c95c102a60a4c12b836b026209442bf4029874207dc3ae400d818600a41b8802501a2021c014800d00aa01ac1d08b6e80d7015404392f9005200345b780c3001e0e8c076801f24b501560618029078a0f3c38a810b06ce1b5c04395c114164be401280cb017e015405a8819061a15fc053842700d502d6b138682814f0514061802906ce021cae0800d01e6003c0058027103252042648067032a58c40b391e480ab1e7c38a80c306ce1b5c04395c11416141c02a81a50186009c4c983c928fd015606180a70d422bf2014c0250052021c8ee800d010e231c1ee846d103900a60068055016a454401480c3010e0854079800f049a2cdc618854b184902d63d2808723ba085438983dd25f2187202ac087042a030c007824d004a03cc06889dc8053021c10a8055264a030c0438215004a003c01380d10052030c01280d1010e085400780b5049a2cda05ac00b0936030c0438215001e154c1268c2080ab0854043932522a20854061800f010e0934079800b004e59142a88b36801b009407980d1001a0854084400d801603cc01383e900aa009406880c3017e003c04380e9016a2e4c233846d001a15d4678963116ea00443a994db241a03da05ac0872b82009406880550186003c0a2836706e204ac50586d70f3e055c02684a6814f021c97c8c8e80ab03cc01280d1016a009c5da80a70186003c0058bf1166a2e8c5e9849b00aa0ef45ec8beb2b86108c07240b581e61c8c0d980b48213042423f81c282130854061800f0016021c0ce40b5804a03cc061800f0016021c0138109013202d410a91dd122247a4afa82df033102d601280d1016a009c5da800b01860d1c0798025014e04241448a970e46093c097849b0cda) (q (ReplayFast.packedGroup 6 0x860108edb0062422c01b8431212900de0108edb0062422c85c841b008a42f47e2803b00b6117c236800b213a3c9c2408037011e02cc83480030ed6536c1318183160e032202dc031211600ec02d85fb215d016e85a841b0956016c28180a280b713e42558045217a42d427290b908361ba4690966d01450116018908b00423b6c218909500b642bc27c8045216a133c051930b192e59b428181d303120b4430d404580b642bc0108edb0062422c85c803b086242542eb8fc5043e117c2368139213a3c9c82b8037011e047402290130ed6029c834405b8062422c2fd803a8063008476d803b0062134494190ae808f536c23e40319f8a008411b8eda804301b4023828720d23f140498031217200ec13b86ef02de1ee480980a9212a01a48a295351fd61b5c010404780b642f404b803b008e17ec85784d3110a03a202dc097008e01b4aaf803b00b60ad405d8fa480b7011c7938fc5012601b4aaf90b91ce620343eb805b001502ee05d80d7050606345db86bb04fe0bcc06340d786da1a2c37a81451bf20d9c36082b0817717ec8c080bb01ae0514a2e822c81af1aec4d79648818f1a2c6fc82ae817707ec49e836323d206049108478812f3f14845806d2abe3dba023c06d2abe00ec02380e1056a02ec3dc40478076011c7e28093006201b485c846d08c6031c834828704ee05bc0899013212a174c04b817a818f00ec005846d216a118c84e80471f8a00c485c807b017639cc40287b7111e355c84a80c7217a1ba42728d010286415a063d09d216a00ec2e98097273a42bc0889056817701ec02382b5026203dc67840a38016161484a90af099e13e404a8d1d17060f9201dc03b217100b601691a08077028c8458fc500764b247b740a3817600ec7e2955f21723dd476d802f11c620343f487cd1c8601dc051813a817700ec7ba816b1db5028e27381f1110900ee7ba90b9014610c484a85d7007641a405d8fc480773dd400190b9014610c484a82630ed63f14809803b018e035c471957d0a1a34a2063c0a30006098c09480c72779035e7ba8fc500761dac80980032172028c218909504c6415c471957d2e42039c40240c781463dd40018263217210c484a8fc500760732051c0a3211502ee01d80a78dde526a051cf750006098c9d68fc48143067429d845f03c9027e22e8006810700040414059a6c20692022c40124020bfa003d05b1d9a02840058007008a118c02c407d8dca057202cc045000610c403f845f1f66098c02c8f331e563cc43368d790146232202cc263053a419a022c00304c6011405385d30d4a1b8c00a84790a8210c404f91f9012a4c2c2ae89af02e22e440c4819f00fa016431183ab1906066c28d8b1880fb3f3486c829d1e59016603e80591fa606dc7e540a7879a09bc2ea82c700b1027e02286e30862105c05d809f1ad9011604a80a708da1b8c02280150862105c6b695450cda065c45590d50b0a12040a781f90432130422240a78dc611b48fc8045002a0bac64b858b0862077438484170312029c11f814d002e1c3c06b86b71bda0f8a053d6f3014e417a05dc3cd04de27ec2ea40079d9a000c76680a1000e098c7d980bb21b20a74796807f012a10c400a8197008a031c37e80011fd648b4236849103ee435cb368216818f10c4591846d19063544384837281773b34050846315c23ecc131845f00fe419c2bd829d11923cc4051c8d504da3c3405180cd09ce133c7b181af1e5d001e00a85ff000e09ac7e985bb086210fc4cc8fcb0bae10742f88875118a11243db800911f101f679985111e55001e003807d0862029e833851120b901f613182b50b71001e00a80070fc6001c1628017056a01140a996dd08da10c483385ff087e19b408387230d7659b47f5922d027e14f409390f6800f029c2e38015000e01f48cb40598b8e0162003c5c711a2236c433880f0466001c218848121a9029e33681d52331028600a906881370a1c146817c8123000437e4083802a00ac188967480bb0254634805d0122036202ec09518d2036400584a118ce318425a8c65158e143c631404d98020174053402b800200546e9890e800302ec0268001010600040268015281200ac3cf809b0eba0654063409b80020d94379804d017600541038b17031a02743cf86e30e7e0efc075813d108a578c00d812b1d723d147b98f751ebe3d6401885d90576043a041d22d2ad21ee2000c00101761ad44d780830212037c21d40838176020c04d85630875026e041804d017600543cf875d013626bc050836702c608b41ee95350875028605d8991051a08b2041c04d017600543cf875d0d6a020c075828701421ee206fc425049902ee05d86b30d6a037c0ab89af049902ee00a804d0d661ad43cf80bb0b9a160c39f80ef086226bc07a89d904fa058412640ef8176173404e8145009a00ac0ca8813090d02ee4d78991018e00aa048c49f0015013635a86b3009a055c06f8569049901363a9873d0b9a01343cf83f2809b15a404e873d0f3e0a3c36a85cd0a5a00ac11a83d502f100ae01580230d661ad404e879f1686318c026839b07520e7c5fd8c57017600543ae854127be024205dc52d051e0c4c1518166812332044d0899d01d2055c05d80df03b630ec641820b240501360118c63013a2d0c0ff80e900561acc35a879f0e4626bc0098c810002) (ReplayFast.packedGroup 6 0x1ac008804680af003401082c520da4c4c131807100063b3a024c00d004241f41628fc68023003406080211f060b1494c400d80be0034008843c801b002402f82b500ae04c4035804908c611b420b8cc700161aec37a86f32cda3684057828f00a60034332828b1bde1f9a02fc2b50012015c098805f0ae60ad42dc800b27a200242318049026211b42e981e900c208fc985805280c30ad400480570262008403784e70fcd017e15a85b904c6002402b8131024607040fa84eb16ea02c41434057804201ac023c10d019900463b58009056a04c40018263001600fc00880b1261625244bf805280230084b108b7501e20042022c101001500ee7db82c520d900ce15a8b0703c633c2014d3a300bd002600a8b07001200840358d1300521f8c0198ef5008a011c5d0816d01fa02b404586230075011e0048046808b002468984e309d601dc4bc4033805200246898021058e00cc27184eb00ee3c8a019c2b50b72098c9898d1280530024689806b006600145d084eb004200a40018061010100a60048d13004235640198005174213ac9f7841310ba1eec02280288067002402288271a26015c0194077a9b62e82019cd130ab200cc43088dd09d24fbc21c807904c2098c1ee82750d1247b47d84057904e000c13180db27dd01160048d130042011441384e900ed01160108623000a2e8427580cc8053098c08d86988013015c2ac802100164fbc21d866d011a108c00480fb007600a428780cc80130114005802100d6015c9f7866d00122e8400294db104e25e4394801c811b015c010800b27de19b42ac808d04c6023c07d80091742536c23c85fb0f09023e01d80cd0a36150a046c00b0042015c04693ef0cda10ec2ac889d02fa1ae407d803b0bf60182046c057001610ec01093d527de0f74336817c80af0114010800308621dac13193ef0016015c046832905c6024c1638fb9011e3e82049cf1b1e0e023e1238d78811b095478e40578016015c1638f1b1e0e12146bc405780163bd47dc84411f41011600580bd0fc63e9415a85b927a20aac046860f008a05b40298ba126160512022c5b927a20aac022814b00ad023615a87b881032c2c03bc623019901ae0358015013a0ad40a289af139e1e7c0008cc70046129a035c00b0ad201ec03b846708da15a415a809d0456002c029806b00b204d40fa8263000615d418140778ad2002c03b807b95a2030c250802e80ef002c00a809d028a01ac02c8135174101a6985809d193e01a4005809d09420072034c09d01c9019e28d80cc809b0254026405f812a093202dc0952af1016604a81e680af02540d14055812a0522029c09503b5014604a81ca809f0254628404b812a3542022c0952835010e04a90f6807702540764039812a2d2a014c095005100be04a8ad2805b025464d401d812a328a00dc0951649003e04a8c94800b051404e86bb28ba027435d807b000a1b2458b8365003600745c9400580f6007404a8005036200bc641809d0d7601ec099800f068e00b416d823103d6015455b80b506a2076415f8b990e3e0d8c89a400580f6007404a809d005e320c007807b02660d1c17081eb00aa2adc05a83510fb207642a082bf00ce00142d5889900b100be04e86bb0de637e40178039038a010c025843c8073003c04e86bb0de601ec00e803b05c2008437a86e3296a4a0ca1b85fb024a1a54096804508f6156c29a8039072a0e5ca79878107ba17d425740399bf202741ce80811e2e3b3c83c8fb520da41dc01c8836808b1a54969403b812a06c40d381bf013a1aec03d800f068e00b416d8c03046248a435f85d3044e4a0ca1b81250de21c7c18c843b29e60d8c20d83dd172e02fc4168b94805f002c03d801d001e30b4a5b809d176e01ec00781bf034e06c4113802d0ba64ce40fd80a1005e05cc13d402f812a02742e986bf0d264ce408f94b5009605fc05c8df903b611e4332848d091210ec1178181002e0b7407f402d813a1aec37a8df90512003c01681bf05c20204017913502060e34465852c805f00b40df82891bf2003c1708081005e027435d86f5035202e45db801d112250dc1ca877d001e3fa46fc82e1055e0084a5a819300760bf410985990a5e098c0ac80cf008a3bd47db887b1f75011650f8f190406420201dc00f05c207bc72c8056806f51e421a402f8ba607ec21a402d812a027435d8bb7001e02342e9804b04fe1afc05b848d05ea574200ec00f056a3e945838145013a06c435d86f50de607cc1ae86a7267210f2004cf251d6a2604004802d07ba3c1c029815f0f9e3ca4432890d1e32011402f8f21004216ec01b86e304ad002679284eb09ce3c64791802f0012073c00e809a805f3c942758f1900be00842dd8eb5005e0f74783803b0ae1002679284eb1e32017c01085bb09aa3c842738f2308be3c7475a8d830d8a3bd435c8f13022e48fc09b8805101a202443387cd11aa390c03b8009009e01440fe96ab02ee06ac0d68909233100b67928eb5130200b47908ef50d7205a4a238f150d8a3c4a016c1191e4a3ad44c08ef50d7206140da94471e2a3ca400a8f13008a1a5c016893e80a70f7478380531c8501167928095008a3c8c26d800b003a320a022c09500be008426a8c83039e19b479240379d6a00dc783403b8016007600e866d004100de2ec8053041e17da018c8431ec9))) (q (ReplayFast.packedGroup 5 0xa2c38281d6800b003400380a923f2001402e400d81d2003407289af0021003600380a9001a00943b6800d004a001c0548053089a005400bc45b03de4bb200ac0cb0a160342006c00d0023032c28c807a801b001c05491f928ba01740618175004d001e003800981d2146c0614007800e1b8c4e7400380060132003c011261600347558009135e001c00a8acf01c62a245668d3915ad00562868b45192205d46444007935e001c6434011a3f20172006c009093e00f46384009893e12d4637851b1591001e24f930b048a0034004800716822a2425a8840801b3aac637400998e62b3c25a85151911001e9ad8857075a1e6c1e8854d268a01f40f64005a61626bc3b6800515962d0c6438c7f2dde03e400340058eda4c2c104849f135e001456b80e315122b2456792e5096a1c1442a8acd10961f7a002c49f00121db49858004801326bc63d8c87096a0faa003c49f000a2d0c63f8c6f048612d40a88c7c800b127c0028175168212d42878b44800b31cc25a850f191100060028001069247e402881c9094206ea000c005002a00048fc930b135e48bc052966d0dfa25cc11487a90aba368408581052cca04d43d8866d10463e22000c009010a0014671898b01521bf43d58001245a001c0294009800a12840de85190045001e6d0810b253e1eac06293f71286053452a8088800b01b400380051f66000c72e400580da027c00384d12506418a001c0150042005c3118009001a33c404c82b5000600cc10a80c1019a13ac01d40038012034c98580030042005c3118011001a33c404c82b50096010c3dc80f3050a1a2c0d2843c80070044004800d19e20ad40208003016201fc0bf801f000a063c00d401f816200d46f7401b80361dac014401b80120ad40068cf10162000c01080170c462f2c92080290496013a002c021002e188c0088009001a33c403582b5000a01945e592410d76007c0274017802200240068cf101320ad400d8041000602c403f8017108e001418380650c1d005e006801b0006098c0108031058a005c58d40318012003400d800304c60084018846308623eec0058fb909ee01d2018c01b0006098c01f80310ed60112018cfb7001a002467880990006341408a80c1064e2f2a00dc01b001a01a4019401b804201ac0068075018200c475e816b0236006a018c00d004201ac162803103a2006a008c009001a33c404c82b5002200cc0cc82e500d100460088049001a008403580c1008e2f4401f8081019a188c04380571f6a3edc7df86b10829011e0068cf100120ad402f4011801a33c400482b5008e004402fc23f08da15cc1758072808f20bc00440118042) (q (ReplayFast.packedGroup 4 0x14017851901990016016800380160006001800701522c5c00380a9001a001400184a100a6004424a8c3d0c9e313c00b8c8b0d9e055400987ab00022b42009c34706ca0cb411d805080031bfc00080910dfa1b442954011800a015400380a9001a1284002800300a6004445088312ce60064b2a8c3d00a2313c06e91ca8023001c054800d094200140018053089a324c21f83e100220a2c002800d0942014c2268c93087e001c054800307c2004464f92f700b21eac99086c118b50046015808300c61504990400380222154009884b000a000c02c800d09423204029843f089a324c2a5801b030d004e00280070152014c00b8054802300140018059001a128402e800701524d6c9748c9f073600aa001c005000e02a400684a1190201740298013093e004424a8c3d00060ad444f80d5193e11e423b85410aca106420b8c930e0a006c00a85290e1a316c48583b7006e4ee41a386fc802b193c00988a1114a20c442b9215120e259c1448239068e08146714011800e02a4002800d0942320400a8c3d00a611346498011113e327c382828b087e0174104801b0a522284452883110ae48544fe896725ca0a2462d8347073648b49f0401b895612b42228c8a802b0014029967300a90046002800d0942014c2268c9300ba0824026809d193e) (ReplayFast.packedGroup 3 0x201748fc80048003000c0008005135e0074003935b007100060028007007226bc00e80010012003c2ae966d00ce02a2004c8550fea0eb42a6805b0341000600289af15ae00bc0008005001602a43d48007001208244d78a8901c64d6c42a87f5109659b4ac3854115962b3c13491d10e0a07b40d085610c3e02aa005c02f000a26bc56b80010dc600144d786bb000e002454480e3159656642aa81ed222e15745674009800a0024005945d004d002e0748009000a47e402e80c30f5226bc07281752b0e0092004c0090151001e98580058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36733 : (runProg 6 (evenMask 217) (s36733,get4 s36733 0) p36733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h44 h76 h82 h88 h90 h100 h102 h104 h106 h108 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R (R Z7308 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4694,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5336 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z6314,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z179,Z3686,(R (R Z7523 u24 24) u88 88),Z179⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4899,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1978,(R (R (R Z5568 u26 26) u90 90) u106 106),Z1978,Z1978⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6596,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z378 u24 24),Z3875,(R (R Z7715 u104 104) u116 116),(R Z378 u24 24)⟩,⟨Z1235,(R Z5034 u76 76),Z1235,Z1235⟩,⟨(R Z2236 u108 108),Z5824,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6911 u82 82),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z646 79),Z4270,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1479,(R Z5177 u106 106),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6042,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7121 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,Z7360,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4750 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1789 u36 36),Z5396,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2766,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z238 65),Z3738,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z238 65)⟩,⟨Z1057,(R Z4924 u76 76),Z1057,Z1057⟩,⟨Z2050,(R (R Z5584 u26 26) u90 90),Z2050,Z2050⟩,⟨(R u113 Z2958 113),Z6660,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4006,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5053 u76 76),Z1343,Z1343⟩,⟨Z2295,(R Z5841 u106 106),Z2295,Z2295⟩,⟨Z3175,(R (R Z6953 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z694,(R (R (R Z4395 u26 26) u90 90) u106 106),Z694,Z694⟩,⟨Z1504,Z5206,Z1504,Z1504⟩,⟨(R u113 Z2527 113),Z6087,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,Z7440,(R u65 Z62 65)⟩,⟨Z926,(R Z4792 u106 106),Z926,Z926⟩,⟨Z1885,(R Z5436 u106 106),Z1885,Z1885⟩,⟨(R u102 Z2796 102),(R (R Z6400 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z281,Z3773,Z7633,Z281⟩,⟨Z1086,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1086,Z1086⟩,⟨Z2125,Z5661,Z2125,Z2125⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6760 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4094 u76 76) u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1390,(R (R Z5107 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2348,Z5858,Z2348,Z2348⟩,⟨Z3211,(R Z7020 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z717,Z4454,Z717,Z717⟩,⟨Z1542,Z5243,Z1542,Z1542⟩,⟨(R u49 Z2545 49),(R Z6159 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z969,Z4855,Z969,Z969⟩,⟨(R u102 Z1956 102),(R (R Z5534 u26 26) u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2849 127),(R Z6542 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3829,(R (R Z7670 u104 104) u116 116),(R u15 Z320 15)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4987 u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2146,(R Z5737 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3063 127),(R Z6878 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4190,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1427,(R Z5141 u106 106),Z1427,Z1427⟩,⟨Z2378,(R (R Z5974 u24 24) u88 88),Z2378,Z2378⟩,⟨Z3229,Z7078,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z744 79),Z4546,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1606,(R Z5296 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R Z6228 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,(R (R Z7245 u82 82) u116 116),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R (R Z7312 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),Z4718,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5341,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3692,(R (R (R Z7528 u24 24) u88 88) u116 116),(R Z188 u76 76)⟩,⟨Z1023,(R (R (R Z4907 u26 26) u76 76) u90 90),Z1023,Z1023⟩,⟨Z2015,(R (R Z5572 u26 26) u90 90),Z2015,Z2015⟩,⟨(R u49 Z2921 49),Z6608,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3884,(R Z7731 u116 116),(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),(R (R Z5040 u76 76) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2241,Z5828,Z2241,Z2241⟩,⟨(R u63 Z3136 63),(R Z6929 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4294,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1483,Z5186,Z1483,Z1483⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6048 u24 24) u88 88),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3260 127),(R Z7134 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3533,(R (R Z7399 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4761 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1799 100),(R Z5401 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2777 u38 38),(R (R Z6378 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z249,Z3745,(R (R (R Z7551 u24 24) u88 88) u104 104),Z249⟩,⟨Z1069,(R Z4931 u76 76),Z1069,Z1069⟩,⟨(R (R Z2056 u36 36) u38 38),Z5600,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2977,Z6672,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z447 65),Z4034,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1361,Z5057,Z1361,Z1361⟩,⟨Z2316,(R Z5845 u106 106),Z2316,Z2316⟩,⟨Z3194,(R (R Z6958 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z704,(R (R Z4410 u26 26) u90 90),Z704,Z704⟩,⟨Z1514,(R (R Z5222 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u113 Z2531 113),Z6100,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R Z7472 u104 104),(R u65 Z68 65)⟩,⟨Z941,(R (R Z4818 u26 26) u90 90),Z941,Z941⟩,⟨(R Z1894 u38 38),Z5499,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,Z6428,Z2806,Z2806⟩⟩,⟨⟨Z285,Z3795,Z7639,Z285⟩,⟨Z1096,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1096,Z1096⟩,⟨(R Z2133 u106 106),Z5704,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3030 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4122,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1399,(R (R Z5111 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2354,Z5863,Z2354,Z2354⟩,⟨Z3216,(R Z7043 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z721,Z4482,Z721,Z721⟩,⟨(R Z1549 u90 90),(R Z5261 u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2549 49),Z6168,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R Z7227 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R (R Z7510 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z974,Z4881,Z974,Z974⟩,⟨(R u102 Z1960 102),(R (R Z5539 u26 26) u90 90),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2859,Z6555,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z3842,Z7684,(R u79 Z335 79)⟩,⟨(R Z1150 u24 24),(R Z5001 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2150 44),Z5747,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3085 44),Z6892,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z579,Z4210,Z579,Z579⟩,⟨(R Z1442 u90 90),Z5147,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u102 Z2388 102),Z5996,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3238 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4634,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),Z5303,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),Z6248,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R (R Z7254 u82 82) u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R (R (R Z7317 u24 24) u88 88) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5356 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3699,(R (R Z7533 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1031,(R Z4913 u76 76),Z1031,Z1031⟩,⟨(R Z2024 u104 104),(R (R Z5576 u26 26) u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),Z6624,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z3919 u26 26) u90 90),(R Z7763 u116 116),(R (R Z404 u88 88) u104 104)⟩,⟨Z1277,(R Z5044 u76 76),Z1277,Z1277⟩,⟨(R u44 Z2248 44),Z5832,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3152 127),(R Z6939 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4310,Z669,Z669⟩,⟨Z1494,Z5192,Z1494,Z1494⟩,⟨(R u49 Z2509 49),Z6066,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R Z7157 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R (R Z7403 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R Z886 u26 26),Z4768,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u100 Z1848 100),Z5408,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 Z2782 102),(R (R (R Z6390 u24 24) u88 88) u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3759,(R (R Z7556 u24 24) u88 88),(R Z269 u38 38)⟩,⟨Z1074,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1074,Z1074⟩,⟨Z2096,Z5606,Z2096,Z2096⟩,⟨(R Z2991 u26 26),Z6713,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z455,(R Z4050 u76 76),Z455,Z455⟩,⟨Z1370,Z5068,Z1370,Z1370⟩,⟨Z2326,(R Z5849 u106 106),Z2326,Z2326⟩,⟨Z3199,Z6978,Z3199,Z3199⟩⟩,⟨⟨Z709,(R (R Z4416 u26 26) u90 90),Z709,Z709⟩,⟨Z1528,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1528,Z1528⟩,⟨(R u113 Z2536 113),Z6118,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u1 Z90 1)⟩,⟨Z951,(R (R Z4822 u26 26) u90 90),Z951,Z951⟩,⟨(R u102 Z1901 102),(R (R Z5518 u26 26) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2824 63),Z6460,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3810,Z7646,(R u102 Z289 102)⟩,⟨Z1111,(R (R (R Z4975 u26 26) u76 76) u90 90),Z1111,Z1111⟩,⟨(R u44 Z2138 44),Z5727,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3045 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4142,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1403,Z5116,Z1403,Z1403⟩,⟨Z2361,Z5869,Z2361,Z2361⟩,⟨Z3221,(R Z7049 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z728 15),Z4502,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5266,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,(R Z7234 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z158,Z3651,(R (R Z7514 u24 24) u88 88),Z158⟩,⟨Z984,(R Z4885 u106 106),Z984,Z984⟩,⟨(R u102 Z1970 102),(R (R Z5560 u26 26) u90 90),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2881 u24 24),Z6571,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3849,Z7691,(R u79 Z344 79)⟩,⟨Z1167,(R Z5008 u76 76),Z1167,Z1167⟩,⟨Z2154,Z5751,Z2154,Z2154⟩,⟨Z3093,(R Z6898 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z586,Z4238,Z586,Z586⟩,⟨(R (R Z1446 u76 76) u90 90),Z5168,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2397 u106 106),(R Z6002 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3248 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4650 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1653 u88 88),Z5309,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2668 u36 36),(R Z6268 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3452,(R (R Z7287 u82 82) u116 116),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,Z7345,(R u65 Z24 65)⟩,⟨(R u79 Z794 79),(R Z4745 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5371,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2753,(R (R Z6366 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3726,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z226 65)⟩,⟨Z1048,(R Z4919 u76 76),Z1048,Z1048⟩,⟨Z2029,(R (R Z5580 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z6638 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3986,(R (R Z7831 u104 104) u116 116),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),(R Z5048 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2255 44),Z5836,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3163 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,(R (R Z4378 u26 26) u90 90),Z689,Z689⟩,⟨Z1499,(R Z5201 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6072,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z7162,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R (R (R Z7408 u24 24) u88 88) u116 116),(R u1 Z42 1)⟩,⟨Z917,Z4780,Z917,Z917⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z5420 u26 26) u90 90),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u102 Z2791 102),(R (R Z6395 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3764,(R (R (R Z7564 u24 24) u88 88) u116 116),(R Z273 u38 38)⟩,⟨Z1082,(R Z4946 u76 76),Z1082,Z1082⟩,⟨Z2107,Z5650,Z2107,Z2107⟩,⟨(R Z3013 u90 90),(R (R Z6734 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4066 u26 26) u76 76) u90 90),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1381,(R Z5081 u106 106),Z1381,Z1381⟩,⟨Z2343,Z5854,Z2343,Z2343⟩,⟨Z3203,(R Z7006 u116 116),Z3203,Z3203⟩⟩,⟨⟨Z713,Z4438,Z713,Z713⟩,⟨Z1535,(R (R Z5234 u26 26) u90 90),Z1535,Z1535⟩,⟨Z2541,(R Z6144 u104 104),Z2541,Z2541⟩,⟨Z3319,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R (R Z7501 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z964,Z4827,Z964,Z964⟩,⟨Z1911,(R (R Z5526 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3816,(R Z7664 u116 116),Z300⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4980 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2142,(R Z5732 u106 106),Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R (R (R Z6803 u24 24) u88 88) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4170,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1413,Z5134,Z1413,Z1413⟩,⟨(R Z2370 u38 38),(R Z5964 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3225,(R (R Z7054 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z735 15),Z4530,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5291,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6203 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z7239 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3666,(R (R (R Z7519 u24 24) u88 88) u116 116),(R Z167 u36 36)⟩,⟨(R Z991 u24 24),Z4890,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5564 u26 26) u90 90),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6580,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z357,Z3866,(R Z7698 u104 104),Z357⟩,⟨(R Z1177 u88 88),(R (R Z5029 u76 76) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2191 44),(R Z5819 u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3119 u116 116),(R Z6905 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z630 15),Z4250,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1465,(R Z5173 u106 106),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6022,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z7107,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z758,(R Z4670 u106 106),Z758,Z758⟩,⟨(R Z1657 u88 88),(R (R Z5332 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2672 u36 36),Z6288,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3460,(R (R Z7293 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R (R Z7309 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4698,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5337 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6322 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3688,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u100 Z180 100)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4900,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1980,(R (R (R Z5569 u26 26) u90 90) u106 106),Z1980,Z1980⟩,⟨Z2912,Z6600,Z2912,Z2912⟩⟩,⟨⟨(R Z379 u24 24),Z3879,(R Z7716 u104 104),(R Z379 u24 24)⟩,⟨Z1248,(R (R Z5037 u76 76) u106 106),Z1248,Z1248⟩,⟨(R Z2237 u108 108),Z5825,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3124,(R (R Z6914 u82 82) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4282,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1480,Z5178,Z1480,Z1480⟩,⟨Z2454,(R (R Z6045 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z7127,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z7375,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4754 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1796 100),(R Z5397 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2768,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u65 Z239 65)⟩,⟨Z1058,(R Z4926 u76 76),Z1058,Z1058⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5585 u26 26) u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2961,(R Z6663 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),Z4018,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R Z5054 u76 76),Z1355,Z1355⟩,⟨Z2300,(R Z5842 u106 106),Z2300,Z2300⟩,⟨Z3177,(R (R Z6955 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z695,(R (R Z4398 u26 26) u90 90),Z695,Z695⟩,⟨Z1508,Z5207,Z1508,Z1508⟩,⟨(R u113 Z2528 113),Z6088,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),(R Z7177 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7442,(R u65 Z63 65)⟩,⟨Z934,Z4796,Z934,Z934⟩,⟨Z1886,(R Z5447 u106 106),Z1886,Z1886⟩,⟨(R u102 Z2798 102),Z6410,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3774,Z7634,(R u102 Z282 102)⟩,⟨Z1093,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1093,Z1093⟩,⟨Z2128,Z5662,Z2128,Z2128⟩,⟨Z3018,(R (R Z6765 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4102 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1392,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1392,Z1392⟩,⟨Z2349,Z5859,Z2349,Z2349⟩,⟨Z3212,(R Z7037 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z718,Z4458,Z718,Z718⟩,⟨Z1546,Z5244,Z1546,Z1546⟩,⟨(R u49 Z2546 49),Z6162,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R (R Z7506 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z970,Z4856,Z970,Z970⟩,⟨(R u102 Z1957 102),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2850 127),(R Z6544 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3830,(R Z7672 u104 104),(R u79 Z328 79)⟩,⟨Z1129,(R Z4988 u76 76),Z1129,Z1129⟩,⟨(R u44 Z2147 44),Z5738,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3071,(R Z6884 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z567,(R (R Z4198 u26 26) u90 90),Z567,Z567⟩,⟨Z1429,Z5144,Z1429,Z1429⟩,⟨(R u102 Z2382 102),(R (R Z5976 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3232 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4550,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),(R Z5297 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6232 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,(R Z7246 u82 82),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4726,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1712,(R Z5345 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z194,Z3694,(R (R Z7529 u24 24) u88 88),Z194⟩,⟨Z1025,(R Z4908 u76 76),Z1025,Z1025⟩,⟨Z2016,(R (R Z5573 u26 26) u90 90),Z2016,Z2016⟩,⟨(R u49 Z2927 49),Z6615,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3885,Z7755,(R Z401 u104 104)⟩,⟨(R Z1260 u26 26),(R (R Z5041 u76 76) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2243 44),Z5829,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3137 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4298,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,Z5187,Z1490,Z1490⟩,⟨(R (R Z2502 u104 104) u108 108),Z6054,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3261 127),Z7135,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R (R Z7400 u24 24) u88 88),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4763,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1800 100),Z5404,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2778 u38 38),(R (R Z6380 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z258,Z3746,(R (R Z7553 u24 24) u88 88),Z258⟩,⟨Z1070,(R Z4933 u76 76),Z1070,Z1070⟩,⟨Z2083,(R Z5601 u106 106),Z2083,Z2083⟩,⟨Z2986,Z6696,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z449 65),Z4038,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R (R Z5059 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2317,(R Z5846 u106 106),Z2317,Z2317⟩,⟨Z3195,Z6973,Z3195,Z3195⟩⟩,⟨⟨Z705,(R (R Z4413 u26 26) u90 90),Z705,Z705⟩,⟨Z1515,(R (R Z5223 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u113 Z2532 113),Z6110,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3297 127),(R Z7191 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R (R Z7489 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z948,(R (R (R Z4819 u26 26) u90 90) u106 106),Z948,Z948⟩,⟨(R Z1896 u38 38),(R (R Z5510 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2811 63),Z6442,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3797,(R Z7640 u116 116),(R u102 Z286 102)⟩,⟨(R Z1097 u24 24),(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R Z2134 u106 106),Z5706,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3031 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4126,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1400,(R (R Z5112 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2355,Z5864,Z2355,Z2355⟩,⟨Z3217,(R Z7044 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z722,(R Z4486 u106 106),Z722,Z722⟩,⟨Z1550,Z5262,Z1550,Z1550⟩,⟨(R u49 Z2550 49),(R Z6172 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3353,(R Z7229 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z139,Z3645,(R (R Z7511 u24 24) u88 88),Z139⟩,⟨Z978,Z4882,Z978,Z978⟩,⟨(R u102 Z1967 102),(R (R Z5540 u26 26) u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2862,Z6556,Z2862,Z2862⟩⟩,⟨⟨(R u79 Z340 79),Z3843,(R Z7685 u116 116),(R u79 Z340 79)⟩,⟨(R Z1151 u24 24),(R Z5004 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 Z2151 44),Z5748,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3086,(R Z6894 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u44 Z580 44),(R Z4226 u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5165 u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u102 Z2389 102),Z5998,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3239 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4638,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),Z5306,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2645 u116 116),Z6256,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3420,(R Z7255 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R (R Z7318 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R Z4738 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1736 u36 36),Z5362,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2744 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3703,(R (R (R Z7536 u24 24) u88 88) u116 116),(R u1 Z213 1)⟩,⟨Z1032,(R (R Z4914 u76 76) u106 106),Z1032,Z1032⟩,⟨(R Z2025 u104 104),(R (R Z5577 u26 26) u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),Z6628,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z3974 u76 76),Z7765,(R (R Z405 u88 88) u104 104)⟩,⟨Z1280,(R Z5045 u76 76),Z1280,Z1280⟩,⟨(R u44 Z2249 44),Z5833,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3153 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,(R (R Z4314 u26 26) u90 90),Z671,Z671⟩,⟨Z1495,(R (R Z5194 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u49 Z2510 49),Z6068,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),Z7159,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u1 Z39 1)⟩,⟨Z887,(R (R Z4770 u26 26) u90 90),Z887,Z887⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z5409,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u102 Z2787 102),(R (R (R Z6391 u24 24) u88 88) u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3761,(R (R (R Z7561 u24 24) u88 88) u116 116),(R Z270 u38 38)⟩,⟨Z1075,(R Z4939 u76 76),Z1075,Z1075⟩,⟨Z2099,Z5630,Z2099,Z2099⟩,⟨Z2992,(R Z6714 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z459,(R Z4054 u76 76),Z459,Z459⟩,⟨Z1371,Z5069,Z1371,Z1371⟩,⟨Z2329,(R Z5850 u106 106),Z2329,Z2329⟩,⟨Z3200,(R Z6979 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z710,(R (R Z4418 u26 26) u90 90),Z710,Z710⟩,⟨Z1529,(R (R Z5231 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2537 113),Z6131,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3316,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R (R Z7497 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z952,(R (R Z4823 u26 26) u90 90),Z952,Z952⟩,⟨(R u102 Z1905 102),(R (R Z5519 u26 26) u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),(R Z6483 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3811,Z7648,(R u102 Z291 102)⟩,⟨Z1112,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1112,Z1112⟩,⟨(R u44 Z2139 44),Z5728,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3049 127),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4146,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1404,Z5125,Z1404,Z1404⟩,⟨Z2364,Z5870,Z2364,Z2364⟩,⟨Z3222,(R (R Z7050 u82 82) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z730 15),Z4510,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5267,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6184 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3373,(R (R Z7235 u82 82) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3661,(R (R (R Z7515 u24 24) u88 88) u104 104),(R Z164 u36 36)⟩,⟨Z985,(R Z4886 u106 106),Z985,Z985⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5561 u26 26) u90 90),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2883 u24 24),Z6572,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,Z7693,(R u79 Z346 79)⟩,⟨Z1168,(R Z5009 u76 76),Z1168,Z1168⟩,⟨Z2155,Z5752,Z2155,Z2155⟩,⟨Z3101,(R Z6901 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z618,Z4242,Z618,Z618⟩,⟨Z1447,Z5169,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6008,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R (R Z7092 u24 24) u88 88) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4654 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1654 u88 88),Z5310,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2669,Z6272,Z2669,Z2669⟩,⟨Z3455,(R Z7289 u82 82),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z7349,(R u65 Z25 65)⟩,⟨(R Z810 u76 76),(R Z4747 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1765,Z5372,Z1765,Z1765⟩,⟨Z2755,(R (R Z6368 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),Z3727,(R (R (R Z7543 u24 24) u88 88) u116 116),(R u65 Z227 65)⟩,⟨Z1051,(R Z4920 u76 76),Z1051,Z1051⟩,⟨Z2038,(R (R Z5581 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u113 Z2953 113),(R Z6640 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z3994 u26 26) u90 90),Z7839,(R u1 Z420 1)⟩,⟨(R Z1286 u90 90),(R Z5050 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2258 44),(R Z5838 u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3164 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,(R (R Z4390 u26 26) u90 90),Z690,Z690⟩,⟨Z1500,Z5202,Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R Z6074 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),(R Z7167 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R (R Z7409 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z922,Z4781,Z922,Z922⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R Z5424 u26 26) u90 90) u106 106),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u102 Z2793 102),(R (R Z6396 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z275,Z3765,(R (R (R Z7565 u24 24) u88 88) u116 116),Z275⟩,⟨Z1083,(R Z4948 u76 76),Z1083,Z1083⟩,⟨Z2108,(R Z5656 u106 106),Z2108,Z2108⟩,⟨(R (R Z3014 u90 90) u106 106),Z6744,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4070 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1382,(R (R Z5102 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2344,Z5855,Z2344,Z2344⟩,⟨Z3208,(R Z7013 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z714,(R Z4442 u106 106),Z714,Z714⟩,⟨Z1536,Z5236,Z1536,Z1536⟩,⟨(R u49 Z2542 49),Z6148,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R (R Z7502 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z965,Z4836,Z965,Z965⟩,⟨Z1917,(R (R Z5528 u26 26) u90 90),Z1917,Z1917⟩,⟨(R u127 Z2841 127),Z6536,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3817,Z7665,(R u15 Z305 15)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4983 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2143,(R Z5733 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3057 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4174,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1414,Z5135,Z1414,Z1414⟩,⟨(R Z2373 u38 38),Z5968,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3226,Z7058,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z741 15),Z4534,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5292 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2608 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3392,(R Z7240 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z173,Z3668,(R (R Z7520 u24 24) u88 88),Z173⟩,⟨(R Z995 u24 24),Z4891,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1975 102),(R (R Z5565 u26 26) u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6587,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z366,Z3868,Z7703,Z366⟩,⟨(R Z1179 u88 88),(R Z5030 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2197 44),(R Z5820 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3120 u108 108),(R Z6906 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4258 u26 26) u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1470,(R Z5174 u106 106),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6024,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z7108,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4678,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5333 u26 26) u90 90) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2673 u36 36),Z6292,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3462,Z7296,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R (R Z7310 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4706,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5338 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z6344,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3690,(R (R Z7525 u24 24) u88 88),(R u100 Z183 100)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4901,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2001,(R (R (R Z5570 u26 26) u90 90) u106 106),Z2001,Z2001⟩,⟨(R u49 Z2914 49),(R Z6602 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z380,Z3880,Z7719,Z380⟩,⟨(R Z1256 u26 26),(R (R Z5038 u76 76) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2238 u108 108),Z5826,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6915 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4286 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1481,Z5179,Z1481,Z1481⟩,⟨(R u44 Z2465 44),(R (R Z6046 u24 24) u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3258 127),Z7131,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R Z7392 u116 116),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4757,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1797 100),(R Z5399 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2774 u38 38),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z244,Z3741,(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),Z244⟩,⟨Z1063,(R Z4929 u76 76),Z1063,Z1063⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5586 u26 26) u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2965,Z6668,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R Z4022 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z5055 u76 76),Z1356,Z1356⟩,⟨Z2303,(R Z5843 u106 106),Z2303,Z2303⟩,⟨Z3182,(R (R (R Z6956 u24 24) u88 88) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z702,(R (R Z4402 u26 26) u90 90),Z702,Z702⟩,⟨Z1509,(R (R Z5208 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u113 Z2529 113),Z6094,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),(R Z7184 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R Z7458 u116 116),(R u65 Z65 65)⟩,⟨Z935,(R (R Z4813 u26 26) u90 90),Z935,Z935⟩,⟨(R Z1892 u38 38),Z5484,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2799 102),Z6416,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3793,Z7635,(R u102 Z283 102)⟩,⟨Z1094,(R (R (R Z4967 u26 26) u76 76) u90 90),Z1094,Z1094⟩,⟨(R Z2130 u106 106),(R Z5692 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3019 63),Z6768,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4110 u76 76),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1393,(R (R Z5109 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2351,Z5860,Z2351,Z2351⟩,⟨Z3214,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z719,Z4466,Z719,Z719⟩,⟨(R Z1547 u90 90),Z5245,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2547 49),Z6164,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R (R Z7508 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z972,Z4857,Z972,Z972⟩,⟨(R u102 Z1958 102),(R (R Z5536 u26 26) u90 90),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2852 127),Z6547,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3831,(R Z7682 u116 116),(R u79 Z331 79)⟩,⟨Z1141,(R Z4989 u76 76),Z1141,Z1141⟩,⟨(R u44 Z2148 44),Z5739,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3074 44),Z6885,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u44 Z569 44),Z4202,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1438,Z5145,Z1438,Z1438⟩,⟨(R u102 Z2383 102),Z5990,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3234 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4622 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1628 u24 24),Z5299,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R Z7251 u82 82),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R (R Z7314 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R Z4733 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5350,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3696,(R (R Z7530 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1026,(R Z4909 u76 76),Z1026,Z1026⟩,⟨Z2019,(R (R Z5574 u26 26) u90 90),Z2019,Z2019⟩,⟨(R u49 Z2930 49),Z6616,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3886,Z7757,(R (R Z402 u88 88) u104 104)⟩,⟨Z1273,(R Z5042 u76 76),Z1273,Z1273⟩,⟨(R u44 Z2245 44),Z5830,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3140 63),Z6934,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4300,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1491,Z5189,Z1491,Z1491⟩,⟨(R Z2504 u104 104),Z6062,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3263 127),Z7136,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,(R (R Z7401 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z877,Z4764,Z877,Z877⟩,⟨Z1808,Z5405,Z1808,Z1808⟩,⟨(R Z2779 u38 38),(R (R Z6386 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z261,Z3756,(R (R (R Z7554 u24 24) u88 88) u116 116),Z261⟩,⟨Z1071,(R Z4934 u76 76),Z1071,Z1071⟩,⟨Z2084,Z5604,Z2084,Z2084⟩,⟨(R Z2989 u26 26),Z6700,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,Z5062,Z1366,Z1366⟩,⟨Z2318,(R Z5847 u106 106),Z2318,Z2318⟩,⟨Z3196,Z6974,Z3196,Z3196⟩⟩,⟨⟨Z706,(R (R Z4414 u26 26) u90 90),Z706,Z706⟩,⟨Z1516,(R (R Z5224 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u113 Z2533 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R (R Z7490 u24 24) u88 88),Z88⟩,⟨Z949,(R (R Z4820 u26 26) u90 90),Z949,Z949⟩,⟨(R u102 Z1899 102),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2814 63),Z6444,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z287,Z3799,Z7641,Z287⟩,⟨(R Z1100 u24 24),(R (R (R Z4973 u26 26) u76 76) u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2135,Z5707,Z2135,Z2135⟩,⟨(R u63 Z3036 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,(R (R Z4134 u26 26) u90 90),Z512,Z512⟩,⟨Z1401,(R (R Z5113 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2358,Z5865,Z2358,Z2358⟩,⟨Z3218,(R (R Z7046 u82 82) u104 104),Z3218,Z3218⟩⟩,⟨⟨Z723,Z4494,Z723,Z723⟩,⟨(R Z1551 u90 90),Z5263,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2551 49),(R Z6176 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R Z7230 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R (R Z7512 u24 24) u88 88),Z141⟩,⟨Z979,(R Z4883 u106 106),Z979,Z979⟩,⟨(R u102 Z1968 102),(R (R Z5541 u26 26) u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2871,Z6566,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z341 79),Z3847,Z7687,(R u79 Z341 79)⟩,⟨(R Z1153 u24 24),(R (R Z5005 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2152 44),Z5749,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3087 44),Z6895,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z581 44),Z4230,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5166,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2390,Z5999,Z2390,Z2390⟩,⟨(R u63 Z3242 63),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4642,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1644,Z5307,Z1644,Z1644⟩,⟨Z2654,Z6260,Z2654,Z2654⟩,⟨Z3434,(R (R Z7276 u82 82) u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R (R Z7319 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R Z4740 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1737 u38 38),(R Z5366 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3704,(R (R Z7537 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1038,(R Z4916 u76 76),Z1038,Z1038⟩,⟨(R Z2027 u104 104),(R (R Z5578 u26 26) u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6630 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z3978,(R Z7766 u116 116),Z406⟩,⟨(R Z1282 u90 90),(R Z5046 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2252 44),Z5834,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3154 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z680,(R (R Z4370 u26 26) u90 90),Z680,Z680⟩,⟨Z1496,Z5197,Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z6070,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),(R Z7160 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,(R (R Z7405 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R Z888 u26 26),Z4776,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5412,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u102 Z2789 102),(R (R (R Z6392 u24 24) u88 88) u116 116),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3762,(R (R Z7562 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1076,(R Z4941 u76 76),Z1076,Z1076⟩,⟨Z2104,Z5643,Z2104,Z2104⟩,⟨Z3002,(R (R Z6717 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z472,(R Z4058 u76 76),Z472,Z472⟩,⟨Z1375,Z5072,Z1375,Z1375⟩,⟨Z2338,(R Z5852 u106 106),Z2338,Z2338⟩,⟨Z3201,(R Z6985 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z711,Z4422,Z711,Z711⟩,⟨Z1530,(R (R Z5232 u26 26) u90 90),Z1530,Z1530⟩,⟨(R u113 Z2538 113),Z6132,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R (R (R Z7498 u24 24) u88 88) u116 116),(R u1 Z92 1)⟩,⟨Z960,(R (R Z4824 u26 26) u90 90),Z960,Z960⟩,⟨(R u102 Z1906 102),(R (R Z5521 u26 26) u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2834 127),Z6495,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3813,(R Z7657 u116 116),(R u102 Z293 102)⟩,⟨Z1122,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1122,Z1122⟩,⟨(R u44 Z2140 44),Z5729,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3050 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4158,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1411,Z5127,Z1411,Z1411⟩,⟨Z2367,Z5871,Z2367,Z2367⟩,⟨Z3223,(R Z7051 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z732 15),Z4522,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5288,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z6196 u82 82),Z2594,Z2594⟩,⟨Z3375,(R Z7236 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3663,(R (R Z7516 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z986,(R Z4887 u106 106),Z986,Z986⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5562 u26 26) u90 90),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2884 u24 24),(R Z6574 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z349,Z3861,Z7695,Z349⟩,⟨Z1171,(R Z5010 u76 76),Z1171,Z1171⟩,⟨Z2156,(R Z5817 u106 106),Z2156,Z2156⟩,⟨Z3110,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z621 15),Z4243,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,Z5170,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6015,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4658 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1655,(R (R Z5328 u26 26) u90 90),Z1655,Z1655⟩,⟨(R Z2670 u36 36),Z6280,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3456,(R (R Z7290 u82 82) u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R Z7350 u116 116),(R u65 Z26 65)⟩,⟨Z811,(R Z4748 u76 76),Z811,Z811⟩,⟨(R Z1786 u36 36),(R Z5390 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2757,(R (R Z6370 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z3729,(R (R Z7544 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1052,(R Z4921 u76 76),Z1052,Z1052⟩,⟨Z2039,(R (R Z5582 u26 26) u90 90),Z2039,Z2039⟩,⟨(R u113 Z2955 113),(R Z6648 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3998,(R Z7852 u116 116),(R u1 Z426 1)⟩,⟨Z1287,(R Z5051 u76 76),Z1287,Z1287⟩,⟨(R u44 Z2261 44),(R Z5839 u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3165 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,(R (R (R Z4393 u26 26) u90 90) u106 106),Z691,Z691⟩,⟨Z1502,Z5204,Z1502,Z1502⟩,⟨(R u113 Z2525 113),(R Z6076 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),Z7168,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R (R Z7410 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z924,Z4782,Z924,Z924⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R Z5427 u26 26) u90 90),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨Z2794,(R (R Z6398 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z276,Z3769,(R (R Z7566 u24 24) u88 88),Z276⟩,⟨Z1084,(R Z4949 u76 76),Z1084,Z1084⟩,⟨Z2121,Z5659,Z2121,Z2121⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R (R Z6750 u24 24) u82 82) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4078 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1388,(R (R Z5103 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2345,Z5856,Z2345,Z2345⟩,⟨Z3209,(R Z7018 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z715,Z4446,Z715,Z715⟩,⟨Z1540,Z5239,Z1540,Z1540⟩,⟨(R u49 Z2543 49),Z6155,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R (R Z7503 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z966,Z4851,Z966,Z966⟩,⟨Z1923,(R (R Z5530 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6538,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,Z7666,(R u15 Z308 15)⟩,⟨(R Z1126 u88 88),(R (R Z4984 u76 76) u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2144,(R Z5734 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3061 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4178,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1420 u26 26),Z5136,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u102 Z2376 102),Z5970,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3227,Z7064,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z742 79),Z4538,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5294 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6212 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,(R (R Z7241 u82 82) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3670,(R (R Z7521 u24 24) u88 88),(R u100 Z174 100)⟩,⟨Z1004,Z4894,Z1004,Z1004⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R (R Z5566 u26 26) u90 90) u106 106),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6588,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z374 u24 24),Z3873,Z7710,(R Z374 u24 24)⟩,⟨(R Z1180 u88 88),(R Z5031 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2198 44),(R Z5821 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6908 u82 82),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4262,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,(R Z5175 u106 106),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z7112,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4682,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5334 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R (R Z6294 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3463,Z7305,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R (R Z7311 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z765 15),Z4710,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5339 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z6348,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3691,(R (R Z7527 u24 24) u88 88),(R u100 Z186 100)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4902,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2002,(R (R (R Z5571 u26 26) u90 90) u106 106),Z2002,Z2002⟩,⟨(R u49 Z2920 49),(R Z6604 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z390,Z3881,Z7728,Z390⟩,⟨(R Z1257 u26 26),(R (R Z5039 u76 76) u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2240 u108 108),Z5827,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4290,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1482,Z5183,Z1482,Z1482⟩,⟨Z2478,(R (R Z6047 u24 24) u88 88),Z2478,Z2478⟩,⟨(R u127 Z3259 127),Z7133,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7393,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4760,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1798 100),(R Z5400 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2776 u38 38),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z247,Z3742,(R (R (R Z7550 u24 24) u88 88) u104 104),Z247⟩,⟨Z1064,(R (R Z4930 u76 76) u106 106),Z1064,Z1064⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5591 u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2976,Z6670,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z446 65),Z4030,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R Z5056 u76 76),Z1357,Z1357⟩,⟨Z2304,(R Z5844 u106 106),Z2304,Z2304⟩,⟨Z3185,(R (R Z6957 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨Z703,(R (R Z4406 u26 26) u90 90),Z703,Z703⟩,⟨Z1510,Z5219,Z1510,Z1510⟩,⟨(R u113 Z2530 113),Z6096,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R Z7186 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R Z7465 u116 116),(R u65 Z66 65)⟩,⟨Z940,(R (R Z4815 u26 26) u90 90),Z940,Z940⟩,⟨(R Z1893 u38 38),(R Z5488 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2801,(R Z6424 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z284,Z3794,(R Z7636 u104 104),Z284⟩,⟨Z1095,(R (R (R Z4968 u26 26) u76 76) u90 90),Z1095,Z1095⟩,⟨(R Z2131 u106 106),Z5694,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),Z6775,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4118 u76 76),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1394,(R (R Z5110 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2352,Z5862,Z2352,Z2352⟩,⟨Z3215,(R Z7040 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z720,Z4470,Z720,Z720⟩,⟨(R Z1548 u90 90),Z5260,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2548 49),Z6166,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R (R (R Z7509 u24 24) u88 88) u116 116),(R u65 Z129 65)⟩,⟨Z973,(R Z4876 u106 106),Z973,Z973⟩,⟨(R u102 Z1959 102),(R (R Z5538 u26 26) u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2855,Z6548,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3832,Z7683,(R u79 Z334 79)⟩,⟨Z1142,(R Z4991 u76 76),Z1142,Z1142⟩,⟨(R u44 Z2149 44),Z5741,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3079 44),(R (R Z6887 u24 24) u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z573,Z4206,Z573,Z573⟩,⟨(R (R Z1441 u76 76) u90 90),Z5146,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2384,Z5994,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4630,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,Z5300,Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R Z7253 u82 82),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R (R Z7316 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z4734 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5352,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3697,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u1 Z201 1)⟩,⟨Z1027,(R Z4910 u76 76),Z1027,Z1027⟩,⟨Z2022,(R (R Z5575 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u49 Z2932 49),Z6622,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3907,Z7758,(R (R Z403 u88 88) u104 104)⟩,⟨Z1274,(R Z5043 u76 76),Z1274,Z1274⟩,⟨(R u44 Z2246 44),Z5831,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3151 127),Z6935,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4302,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1492,Z5191,Z1492,Z1492⟩,⟨(R (R Z2505 u104 104) u108 108),Z6064,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3264,(R Z7154 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3539,(R (R Z7402 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R Z885 u26 26),Z4765,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1817,Z5406,Z1817,Z1817⟩,⟨Z2781,(R (R Z6388 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z268,Z3758,(R (R Z7555 u24 24) u88 88),Z268⟩,⟨Z1072,(R Z4935 u76 76),Z1072,Z1072⟩,⟨Z2095,Z5605,Z2095,Z2095⟩,⟨(R Z2990 u26 26),Z6712,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z4046,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R Z5066 u106 106),Z1369,Z1369⟩,⟨Z2319,(R Z5848 u106 106),Z2319,Z2319⟩,⟨Z3197,Z6976,Z3197,Z3197⟩⟩,⟨⟨Z708,(R (R Z4415 u26 26) u90 90),Z708,Z708⟩,⟨Z1520,(R (R Z5227 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u113 Z2534 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),(R Z7196 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R (R Z7491 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z950,(R (R Z4821 u26 26) u90 90),Z950,Z950⟩,⟨(R u102 Z1900 102),(R (R Z5517 u26 26) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2815 63),Z6448,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3800,Z7642,(R u102 Z288 102)⟩,⟨Z1110,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1110,Z1110⟩,⟨(R u44 Z2137 44),Z5726,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3037 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4138,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1402,(R (R Z5114 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2360,Z5868,Z2360,Z2360⟩,⟨Z3220,(R Z7047 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z726 15),Z4498,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1552 u90 90),Z5264,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2572 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,(R (R Z7231 u82 82) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z146,Z3649,(R (R Z7513 u24 24) u88 88),Z146⟩,⟨Z980,(R Z4884 u106 106),Z980,Z980⟩,⟨(R u102 Z1969 102),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2876,Z6568,Z2876,Z2876⟩⟩,⟨⟨(R u79 Z343 79),Z3848,(R Z7690 u104 104),(R u79 Z343 79)⟩,⟨(R Z1154 u24 24),(R Z5006 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,Z5750,Z2153,Z2153⟩,⟨(R u44 Z3091 44),Z6897,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 Z585 44),Z4234,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1445 u76 76),Z5167,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u102 Z2394 102),Z6000,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3247 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4646,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1645,Z5308,Z1645,Z1645⟩,⟨Z2665,Z6264,Z2665,Z2665⟩,⟨Z3451,(R Z7279 u82 82),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,Z7343,(R u65 Z22 65)⟩,⟨(R u79 Z793 79),(R Z4743 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5369,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2750,(R (R Z6364 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3725,(R (R Z7538 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1046,(R Z4917 u76 76),Z1046,Z1046⟩,⟨(R Z2028 u104 104),(R (R Z5579 u26 26) u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6632 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3982,(R Z7829 u104 104),(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),(R Z5047 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2254 44),Z5835,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3162 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,(R (R Z4374 u26 26) u90 90),Z688,Z688⟩,⟨Z1497,Z5200,Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6071,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),Z7161,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R (R Z7407 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z889 u26 26),(R Z4777 u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5413,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2790,(R (R Z6394 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R Z272 u38 38),Z3763,(R (R Z7563 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1081,(R (R Z4945 u76 76) u106 106),Z1081,Z1081⟩,⟨Z2105,Z5648,Z2105,Z2105⟩,⟨(R Z3012 u106 106),(R Z6731 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4060 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1376,(R (R Z5074 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2342,Z5853,Z2342,Z2342⟩,⟨Z3202,Z6990,Z3202,Z3202⟩⟩,⟨⟨Z712,Z4426,Z712,Z712⟩,⟨Z1534,(R (R Z5233 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u113 Z2540 113),(R Z6142 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R (R Z7499 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z961,(R (R Z4825 u26 26) u90 90),Z961,Z961⟩,⟨(R u102 Z1907 102),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2837 127),Z6534,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z294,Z3814,Z7663,Z294⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z4978 u26 26) u76 76) u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2141,Z5730,Z2141,Z2141⟩,⟨(R u127 Z3051 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4162 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1412,(R Z5131 u106 106),Z1412,Z1412⟩,⟨(R Z2369 u38 38),Z5954,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3224,(R Z7052 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z734 15),(R Z4526 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5289,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6200 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R Z7237 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3665,(R (R Z7518 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z990,(R Z4888 u106 106),Z990,Z990⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5563 u26 26) u90 90),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6576 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z353,Z3864,Z7696,Z353⟩,⟨(R Z1176 u88 88),(R Z5011 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,(R Z5818 u106 106),Z2189,Z2189⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6904 u82 82),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z622 15),Z4246,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1464,(R Z5172 u106 106),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6016,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4666 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1656 u88 88),(R (R Z5329 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2671 u36 36),(R Z6283 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3458,(R (R Z7291 u82 82) u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,Z7351,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4749 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1788 u36 36),Z5394,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2764,(R (R Z6372 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R (R Z7545 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1053,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1053,Z1053⟩,⟨Z2040,(R (R Z5583 u26 26) u90 90),Z2040,Z2040⟩,⟨(R u113 Z2956 113),(R Z6652 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4002,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5052 u76 76),Z1341,Z1341⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z5840 u106 106),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3166 127),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z692,(R (R (R Z4394 u26 26) u90 90) u106 106),Z692,Z692⟩,⟨Z1503,Z5205,Z1503,Z1503⟩,⟨(R u113 Z2526 113),Z6080,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z7169,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,Z7436,(R u1 Z45 1)⟩,⟨Z925,(R (R Z4785 u26 26) u90 90),Z925,Z925⟩,⟨Z1871,(R (R Z5429 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u102 Z2795 102),(R (R Z6399 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3771,Z7584,(R u102 Z277 102)⟩,⟨Z1085,(R Z4950 u76 76),Z1085,Z1085⟩,⟨Z2122,Z5660,Z2122,Z2122⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6753 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4090 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1389,(R (R Z5104 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2347,Z5857,Z2347,Z2347⟩,⟨Z3210,(R (R Z7019 u104 104) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z716,Z4450,Z716,Z716⟩,⟨Z1541,(R Z5240 u106 106),Z1541,Z1541⟩,⟨(R u49 Z2544 49),Z6156,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R (R Z7504 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z967,(R Z4852 u106 106),Z967,Z967⟩,⟨(R u102 Z1955 102),(R (R Z5531 u26 26) u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2847 127),Z6540,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3826,(R Z7669 u104 104),(R u15 Z309 15)⟩,⟨(R Z1127 u82 82),(R Z4985 u76 76),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2145,(R Z5736 u106 106),Z2145,Z2145⟩,⟨(R u127 Z3062 127),(R Z6836 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4186,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1425,Z5137,Z1425,Z1425⟩,⟨Z2377,(R (R Z5973 u24 24) u88 88),Z2377,Z2377⟩,⟨Z3228,(R (R Z7068 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z743 79),Z4542,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5295 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6219 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z7244 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3680,(R (R Z7522 u24 24) u88 88),(R u100 Z177 100)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4897,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1977,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1977,Z1977⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6591 u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z377 u24 24),Z3874,(R Z7714 u104 104),(R Z377 u24 24)⟩,⟨Z1181,(R Z5032 u76 76),Z1181,Z1181⟩,⟨Z2230,(R Z5822 u106 106),Z2230,Z2230⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z6910 u82 82) u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z645 79),Z4266,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,(R Z5176 u106 106),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6040,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7118,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4690,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5335 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3464,(R (R Z7307 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36733 ok36733)
