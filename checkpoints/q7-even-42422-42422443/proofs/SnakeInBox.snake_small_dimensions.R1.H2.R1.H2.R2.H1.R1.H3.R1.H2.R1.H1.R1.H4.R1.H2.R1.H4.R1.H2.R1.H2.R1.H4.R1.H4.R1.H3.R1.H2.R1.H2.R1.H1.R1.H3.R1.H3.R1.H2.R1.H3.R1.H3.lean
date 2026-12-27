import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s29987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 127555295051826) (lf 57349)) (node (lf 303139) (lf 6862972500923845558288) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 1004406080123928584) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726061) (lf 118756383326216) (lf 15906726061) (lf 15906726061))) (node (node (lf 9740205152083120300036) (lf 878296495001272336) (lf 9002902918560800620594) (lf 9740205152083120300036)) (node (lf 129205167055019) (lf 8043744272225569259548) (lf 129205167055019) (lf 129205167055019)) (node (lf 1974479) (lf 1826852) (lf 1974479) (lf 1974479)) (node (lf 8121147447) (lf 6936804511016068513804) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 107213927022636) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7852154917) (lf 819749698234925100) (lf 7852154917) (lf 7852154917)) (node (lf 51133398212635) (lf 778332) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056383) (lf 1099008059235991572) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 1080969474624847936) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 864793387868880954) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443580645) (lf 1062972120894373958) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 111056849027108) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3408225) (lf 118759872987196) (lf 1597575)) (node (lf 100617059377319) (lf 8265069165716397735952) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964745) (lf 122604942032908) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927759) (lf 7453376393276635529224) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 107212048367632) (lf 891813887463702584) (lf 13624254603)) (node (lf 59927477723173) (lf 783718698971414568) (lf 59927477723173) (lf 59927477723173)) (node (lf 16309215443) (lf 127550328922148) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943288) (lf 97859890610196) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570453523) (lf 95668450951214) (lf 5570453523) (lf 5570453523)) (node (lf 30239992635415) (lf 94566053642284) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 1004411580500721714) (lf 778319) (lf 778319)) (node (lf 2105569) (lf 972870983906312228) (lf 2105569) (lf 2105569))) (node (node (lf 103914654638221) (lf 981897981551394894) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559227) (lf 963875881427320896) (lf 12953559227) (lf 12953559227)) (node (lf 16577781927) (lf 1099000918718709842) (lf 16577781927) (lf 16577781927)) (node (lf 3391797) (lf 97867675353126) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 129755660517446) (lf 4630814725)) (node (lf 22542605918217) (lf 774704902646890524) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537163) (lf 6375637012) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792662171752) (lf 828739301008506892) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 95117487743115) (lf 963877533110681628) (lf 1044942872669552708) (lf 95117487743115)) (node (lf 11142112669538808283150) (lf 7600923341861002149928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16376332484) (lf 1004421475300212774) (lf 16376332484) (lf 16376332484)) (node (lf 16846250171) (lf 13288128532) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237127) (lf 963877534855512118) (lf 1237127) (lf 1237127)) (node (lf 9076653868811560468630) (lf 8855274920576303972398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 972878680957845560) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 891810587452260388) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 1080987068958376032) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 119854821228616) (lf 1581121) (lf 1581121)) (node (lf 132506789388457) (lf 74769206771720) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506497) (lf 8560262118987189125158) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 16375513180) (lf 13355786375)) (node (lf 127554691580040) (lf 837755300651417628) (lf 127554691580040) (lf 127554691580040)) (node (lf 129755929673868) (lf 108858027065364) (lf 129755929673868) (lf 129755929673868)) (node (lf 16443662547) (lf 7231889365801174908940) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239499) (lf 92369916067880) (lf 3154239499) (lf 3154239499)) (node (lf 133603213631667) (lf 8265123222106065813544) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571222) (lf 14966784056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056887) (lf 1044936275599491092) (lf 1056887) (lf 1056887))) (node (node (lf 118757994446984) (lf 1080966176089964602) (lf 118757994446984) (lf 118757994446984)) (node (lf 105565532897448) (lf 981880384332185646) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925315) (lf 1004418178778546244) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 972880879511109668) (lf 3293461) (lf 3293461))) (node (node (lf 2214830097) (lf 756683907067609104) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 1080987063925211232) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 1044909887320260616) (lf 16040943819) (lf 16040943819)) (node (lf 3457353) (lf 6936804527508742930474) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155655) (lf 3178841) (lf 107764488110136) (lf 155655)) (node (lf 1368227) (lf 8855220860888101011472) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 891817738707189768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177901) (lf 134149546344456) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731907717) (lf 878307490117713936) (lf 1044932977064902706) (lf 9731907717)) (node (lf 8633913991695816810658) (lf 1080949680529866780) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1843345) (lf 107764957872164) (lf 1843345) (lf 1843345)) (node (lf 16577880247) (lf 9002839847275296391180) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971768328) (lf 981879287706239020) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 7852236857) (lf 837764096744439852) (lf 7852236857) (lf 7852236857)) (node (lf 1126021967331868874) (lf 15570108511) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1958111) (lf 909818389160312868) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 105561169879104) (lf 1286173) (lf 1286173)) (node (lf 4362575931) (lf 1080966172667084858) (lf 4362575931) (lf 4362575931)) (node (lf 16443547845) (lf 972888576562495562) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 1062964968028782628) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3514795) (lf 134153036005436) (lf 1335443)) (node (lf 127005875314855) (lf 1080943083460100112) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 12818939916) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194319) (lf 8560262102494514708488) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 878296495806578716) (lf 8560262128882793775160) (lf 13624500363)) (node (lf 130304812884139) (lf 783718702192640040) (lf 130304812884139) (lf 130304812884139)) (node (lf 16309182611) (lf 1004396186532397094) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955257345633878072) (lf 115454224138260) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161240211) (lf 1008901980485435427) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 8265105209906579554348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 1004421476105519154) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 13153894436) (lf 17248821441) (lf 17248821441))) (node (node (lf 846764701413228684) (lf 113262784872526) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559213) (lf 1080969471739166784) (lf 12953559213) (lf 12953559213)) (node (lf 66528037642343) (lf 1062968266563772504) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 108862791794726) (lf 3473719) (lf 3473719)))) (node (node (node (lf 107761535877253) (lf 3457393) (lf 13556744266) (lf 107761535877253)) (node (lf 57727112241161) (lf 774704905868115996) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772246155) (lf 1564692) (lf 15772246155) (lf 15772246155)) (node (lf 132507192107241) (lf 909804095509135372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731940485) (lf 1008913529384468508) (lf 8560199086184591867974) (lf 9731940485)) (node (lf 96218744414351) (lf 8855301938875533361192) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 1099000915765919782) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846266557) (lf 15570108436) (lf 16846266557) (lf 16846266557))) (node (node (lf 14429642899) (lf 100066497855542) (lf 14429642899) (lf 14429642899)) (node (lf 8120639543) (lf 8043645202929371578414) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 1099000916973879352) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 97862709297188) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 131954482544752) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705601568) (lf 8265105228598277226574) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 128108541542568) (lf 891787497707831304) (lf 128108541542568) (lf 128108541542568)) (node (lf 3195205) (lf 101166478721066) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 6936804531906789441586) (lf 13355901063)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 12322848423038629232654) (lf 122609640030228) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846315731) (lf 101164465455116) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 92367030124579) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322978) (lf 1008898683561574440) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332287348809) (lf 13154115652) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007727) (lf 1044942872669356052) (lf 1007727) (lf 1007727))) (node (node (lf 118759605141640) (lf 105564055601216) (lf 118759605141640) (lf 118759605141640)) (node (lf 94902964506261946789871642) (lf 864791188845625398) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8929278100447367282850) (lf 107758515617860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 891820483057057828) (lf 3473693) (lf 3473693))) (node (node (lf 6509830161) (lf 8855193839290336739344) (lf 6509830161) (lf 6509830161)) (node (lf 1630403) (lf 74773166194696) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 6936723444023752441864) (lf 15772246187) (lf 15772246187)) (node (lf 3260747) (lf 8560172049193664806954) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 118759604551736) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 864770298124697616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 945830694914506760) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676909) (lf 8560090965708674318344) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885787659) (lf 963859940119330832) (lf 846777891189915704) (lf 2885787659)) (node (lf 1417261) (lf 774711499716657192) (lf 1417261) (lf 1417261)) (node (lf 63228026216531) (lf 111057050353700) (lf 63228026216531) (lf 63228026216531)) (node (lf 1112522164304265398) (lf 8560172032700990390284) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88520417976457) (lf 1080971124496269356) (lf 88520417976457) (lf 88520417976457)) (node (lf 4093943829) (lf 8265006130714777223212) (lf 4093943829) (lf 4093943829)) (node (lf 53332555816989) (lf 16376127604) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 1044926379994693668) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 119859854393416) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124061) (lf 1008911876090298432) (lf 4094124061) (lf 4094124061)) (node (lf 6912794663) (lf 1062960569982378058) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 1062968266563715108) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3260771) (lf 13154091076) (lf 1409359877)) (node (lf 127005338427527) (lf 7084306414808068325404) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101532535098123534344) (lf 1004411577950584844) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040911055) (lf 9395404812) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559941) (lf 878304192388087836) (lf 972880879779774524) (lf 15944059559941)) (node (lf 129754989961386) (lf 8264961092519480180776) (lf 129754989961386) (lf 129754989961386)) (node (lf 16443449555) (lf 882796792805621798) (lf 16443449555) (lf 16443449555)) (node (lf 8255266875) (lf 134148203511828) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946329093) (lf 1080959579020197934) (lf 1946329093) (lf 1946329093)) (node (lf 101717107859607) (lf 8855419034664868462636) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600517664) (lf 1062954527366152242) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3219847) (lf 14496235556) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 1080981571400237142) (lf 270359) (lf 270359)) (node (lf 532543) (lf 1080977167783411784) (lf 532543) (lf 532543)) (node (lf 62129454227529) (lf 630578715964833800) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440955) (lf 129753513033766) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 127557442535506) (lf 2617319431)) (node (lf 57728185999369) (lf 8855220867485170778140) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663117) (lf 97862910623764) (lf 1663117) (lf 1663117)) (node (lf 17248952557) (lf 1044912086343516172) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537246853) (lf 107212853674012) (lf 9003056051943247773766) (lf 10537246853)) (node (lf 855780147877691534) (lf 1008898681950765096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151174) (lf 891817740988891178) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443613373) (lf 882803388063301652) (lf 16443613373) (lf 16443613373))) (node (node (lf 12416376969) (lf 102265520717882) (lf 12416376969) (lf 12416376969)) (node (lf 4362543145) (lf 927837185985019950) (lf 4362543145) (lf 4362543145)) (node (lf 1990885) (lf 103360469106748) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 846777889042399268) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 8264843985735028801552) (lf 1826971) (lf 1826971)) (node (lf 141300197695649) (lf 1008919574282502222) (lf 141300197695649) (lf 141300197695649)) (node (lf 8255283307) (lf 747672307484622856) (lf 8255283307) (lf 8255283307)) (node (lf 3342661) (lf 111062083518506) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541129293831) (lf 3539327) (lf 9002839868166017318962) (lf 22541129293831)) (node (lf 90068884532266470469812234) (lf 963856087936204828) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714443) (lf 129749620613140) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 111060070252556) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 783720904101576748) (lf 11745222795) (lf 11745222795)) (node (lf 4094107699) (lf 7600842279266732589100) (lf 4094107699) (lf 4094107699)) (node (lf 1549291054346977352) (lf 14966898758) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 115457138689183988937637950) (lf 1044946171204288532) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107127827) (lf 927848738507571264) (lf 6107127827) (lf 6107127827)) (node (lf 103916399648923) (lf 963870381587365942) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258149) (lf 1004413780866187334) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 909835981346619428) (lf 3473695) (lf 3473695))) (node (node (lf 12953329821) (lf 6862963493724590800912) (lf 12953329821) (lf 12953329821)) (node (lf 1459221259681833026) (lf 1004393985495842824) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 13429734148749317144620) (lf 7305676339897124077576) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440975) (lf 8707836073776157229098) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 134152767569976) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 963849490866438160) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 1044909887320743944) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211047) (lf 8560117987306438590472) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 1008895936393117712) (lf 7305793459875714990136) (lf 5033517067)) (node (lf 33538124898317) (lf 8264916056523206393896) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470512451469747699730) (lf 118753631862820) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077753) (lf 972854491500707852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 720655664502898824) (lf 837765199141748782) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11363716799950966112292) (lf 963864884029227052) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1826911) (lf 860290894866645042) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 828755793682972708) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127537679366701088780) (lf 131954482479176) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738221912093) (lf 8043708263219759530048) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257831) (lf 115455097012306) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 1062977062656868388) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3178861) (lf 115462009143366) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 756690507358601244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328519692063694914) (lf 1004421473555382284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 1062926485121302540) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997286160605194) (lf 107212853280796) (lf 8707755023276515573828) (lf 9887652997286160605194)) (node (lf 129754989961356) (lf 837761894499958824) (lf 129754989961356) (lf 129754989961356)) (node (lf 14497235140) (lf 1004413778718703654) (lf 14497235140) (lf 14497235140)) (node (lf 2056411) (lf 11945787412) (lf 2056411) (lf 2056411))) (node (node (lf 5838659603) (lf 864791194952532022) (lf 5838659603) (lf 5838659603)) (node (lf 7010591510958326464662) (lf 7084369475098456277038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821465) (lf 882806688410271800) (lf 17248821465) (lf 17248821465)) (node (lf 3293443) (lf 16375513124) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 1008926176385433690) (lf 221199) (lf 221199)) (node (lf 1581247) (lf 1080981565829988424) (lf 1581247) (lf 1581247)) (node (lf 66527500509225) (lf 7305541231908302716936) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375425) (lf 8560118003799113007142) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 129756868477016) (lf 4765048839)) (node (lf 128104447402121) (lf 7084387479601361141788) (lf 128104447402121) (lf 128104447402121)) (node (lf 1941701) (lf 105015977410580) (lf 1941701) (lf 1941701)) (node (lf 8255332435) (lf 6789149493632830849036) (lf 8255332435) (lf 8255332435))) (node (node (lf 1171471) (lf 864783491727163427) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 8855364989270316662824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 12819251250) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754267504828) (lf 1062947375842476052) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 14563942537) (lf 963872585778118714) (lf 14563942537) (lf 14563942537)) (node (lf 106115288719529) (lf 1080959575597318190) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990887) (lf 1004411581708681284) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 101161244229668) (lf 3490065) (lf 3490065))) (node (node (lf 1564815) (lf 6420223621556246741008) (lf 1564815) (lf 1564815)) (node (lf 1153027620231151776) (lf 1080981566367072342) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8255266891) (lf 846751500763168776) (lf 8255266891) (lf 8255266891)) (node (lf 3260743) (lf 127554758180906) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40134926016521) (lf 878287698908119056) (lf 7305793456577180106802) (lf 40134926016521)) (node (lf 102815948431499) (lf 85769960620060) (lf 102815948431499) (lf 102815948431499)) (node (lf 16040714383) (lf 122606955348004) (lf 16040714383) (lf 16040714383)) (node (lf 2007269) (lf 127552744914956) (lf 2007269) (lf 2007269))) (node (node (lf 13892968591) (lf 878307491996762156) (lf 13892968591) (lf 13892968591)) (node (lf 4094058533) (lf 7084369473998944649260) (lf 4094058533) (lf 4094058533)) (node (lf 15101272279) (lf 14966997074) (lf 15101272279) (lf 15101272279)) (node (lf 2105567) (lf 1062968266563715092) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 1008911876090232867) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 8265105215404137693238) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 108858027245638) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 1062958370958917668) (lf 3195173) (lf 3195173))) (node (node (lf 1843361) (lf 8043555114444149587984) (lf 1843361) (lf 1843361)) (node (lf 1459221259480481796) (lf 14966390792) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175177963) (lf 103363220307976) (lf 16175177963) (lf 16175177963)) (node (lf 3162451) (lf 111062620389426) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 129754318340146) (lf 90117)) (node (lf 319523) (lf 7084333429808762830864) (lf 319523) (lf 319523)) (node (lf 98531217821735768226848834) (lf 882810539452432392) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726061) (lf 9127559176) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731907719) (lf 837759150552727568) (lf 972875382221635634) (lf 9731907719)) (node (lf 129204361715851) (lf 963856090218020892) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695889) (lf 122607492284452) (lf 1695889) (lf 1695889)) (node (lf 7986896951) (lf 7305739392490930634764) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224988445433233416) (lf 927836092177694764) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7852154901) (lf 7084387488397454164012) (lf 7852154901) (lf 7852154901)) (node (lf 67626072694859) (lf 1826908) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023663) (lf 11140382756) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 1080971125838446656) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 8265006138411358617658) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638241477) (lf 1098987173548294214) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 1098989367538040868) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3440993) (lf 12617220156) (lf 1204363)) (node (lf 96218610196615) (lf 927820696129224720) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 1004393985764278284) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 7969885227341442498568) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 774704900767768604) (lf 8560181064089500958776) (lf 11476787339)) (node (lf 59926403915789) (lf 8043564134837543878696) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 129749620613156) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950812216) (lf 101158828146708) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013723795) (lf 107214061240366) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 8265069181109560524844) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843423) (lf 1004413779524010034) (lf 1843423) (lf 1843423)) (node (lf 2105537) (lf 11945787428) (lf 2105537) (lf 2105537))) (node (node (lf 846764701413228684) (lf 1008919577168183374) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 103916399599773) (lf 981890279936835648) (lf 103916399599773) (lf 103916399599773)) (node (lf 15503777959) (lf 118753631895640) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 101166210285606) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 134153707094086) (lf 9463472261)) (node (lf 57727112241189) (lf 7600833263271384809500) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 14965571604) (lf 15772278987) (lf 15772278987)) (node (lf 1657395039200723052) (lf 846753699786424332) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731940491) (lf 981874339434151964) (lf 8707908145663846449220) (lf 9731940491)) (node (lf 11142328850567594852390) (lf 7896071247040891846696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 122606687322150) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 13556596756) (lf 16846119099) (lf 16846119099))) (node (node (lf 1499287) (lf 981891933365026870) (lf 1499287) (lf 1499287)) (node (lf 1515577) (lf 837765196256067630) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 1004421476508172344) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 909824986230177828) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 123156242038880) (lf 1319063) (lf 1319063)) (node (lf 11806208975238779568160) (lf 1080987063388209224) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 131957033582820) (lf 9126969352) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522881) (lf 1044926379995136038) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 129757942218856) (lf 11208351879)) (node (lf 1044936279962468488) (lf 864776895194464284) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 122608834625556) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 7305676342096147333132) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 963877533915988008) (lf 5301723147) (lf 5301723147)) (node (lf 133602945163411) (lf 8855419032465845207080) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061472918) (lf 12617244732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056879) (lf 972880879511109652) (lf 1056879) (lf 1056879))) (node (node (lf 118759605141654) (lf 102265521111098) (lf 118759605141654) (lf 118759605141654)) (node (lf 1531963) (lf 8855446057362144362542) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 972885278027612228) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 1044938474622779428) (lf 3326229) (lf 3326229))) (node (node (lf 4362346525) (lf 7600815242275805528080) (lf 4362346525) (lf 4362346525)) (node (lf 614467) (lf 122604673818632) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 1098953083654012936) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 8707691958588081111082) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 108863999754296) (lf 155659)) (node (lf 1400995) (lf 783705508053106704) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 1004411577682149384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177901) (lf 7231925392399170682888) (lf 16175177901) (lf 16175177901))) (node (node (lf 11342520453) (lf 89619861930000) (lf 9003056040948131495986) (lf 11342520453)) (node (lf 8633859947400709554314) (lf 6420241649148895789096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1974417) (lf 107758515421220) (lf 1974417) (lf 1974417)) (node (lf 16577781975) (lf 7969840193544191967244) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724190736521) (lf 1008900885470511148) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825508373) (lf 864785691287486508) (lf 3825508373) (lf 3825508373)) (node (lf 999919527894007962) (lf 15571083368) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1958079) (lf 945847186716147748) (lf 1958079) (lf 1958079))) (node (node (lf 51129237069845) (lf 107215269593152) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026797) (lf 927847081589669952) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 1004421477716131914) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 1098993765584617508) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597587) (lf 3539297) (lf 108864805060676) (lf 1597587)) (node (lf 127004935774343) (lf 6346436651858344083484) (lf 127004935774343) (lf 127004935774343)) (node (lf 57730333745161) (lf 9396019212) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194287) (lf 1044909887320719368) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 783715955829489692) (lf 1044936275599786040) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 7084369471799921393704) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605361377491) (lf 12819152934) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 118753161674772) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 1008901984982138926) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 8855401020266358947884) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 97862910967858) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 13288128548) (lf 3162371) (lf 3162371))) (node (node (lf 103364630364300) (lf 981902379597906006) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953559197) (lf 963883575726948424) (lf 12953559197) (lf 12953559197)) (node (lf 62129454243881) (lf 1062972122102333528) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506487) (lf 118758396592166) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3482023) (lf 127556905664586) (lf 1105927)) (node (lf 31338833158153) (lf 7084333436405832597532) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478159274122) (lf 778260) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 945832893064970252) (lf 16175194345) (lf 16175194345))) (node (node (lf 95118293082253) (lf 1080953531236483100) (lf 8560262136579375169606) (lf 95118293082253)) (node (lf 131403384971431) (lf 864783495485456424) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254295) (lf 12819185706) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985325) (lf 15838576660) (lf 17248985325) (lf 17248985325))) (node (node (lf 12282159239) (lf 107214598504502) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 8265006131814288850990) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 1004410481660166204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 1044932977064558628) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 6346382602065745772560) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705568800) (lf 8855401038958056620110) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131957033582760) (lf 972852292208459784) (lf 131957033582760) (lf 131957033582760)) (node (lf 3227973) (lf 103365502009386) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 828760194145517618) (lf 13356032135)) (node (lf 32438747504683) (lf 8855301932278463594524) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339945998) (lf 118753631862804) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 103363488743436) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 92369916461096) (lf 9731956871) (lf 9731956871)) (node (lf 1089971177395601554) (lf 1080956277599633448) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526963769431) (lf 14966882372) (lf 66526963769431) (lf 66526963769431)) (node (lf 974959) (lf 1098986069003108372) (lf 974959) (lf 974959))) (node (node (lf 1269787) (lf 105557948653632) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 8265006136212335362102) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 1044942872669577284) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 1044942872669356068) (lf 3490077) (lf 3490077))) (node (node (lf 6510092321) (lf 756683910288834576) (lf 6510092321) (lf 6510092321)) (node (lf 1663171) (lf 122604673466376) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 8560036922513145774088) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293515) (lf 8707746001783609655338) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 12348784696) (lf 1138821)) (node (lf 1368103) (lf 8265006115321614434320) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 1004418174752014344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941677) (lf 9002812823478508863496) (lf 1941677) (lf 1941677))) (node (node (lf 5033271307) (lf 963877532305375248) (lf 8560136028093227171896) (lf 5033271307)) (node (lf 33538124898341) (lf 7600833269868454576168) (lf 33538124898341) (lf 33538124898341)) (node (lf 63228026183699) (lf 122609103093796) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528440393785) (lf 8707745985290935238668) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9731940489) (lf 94568939716652) (lf 9731940489) (lf 9731940489)) (node (lf 7852236837) (lf 8855301941074556616748) (lf 7852236837) (lf 7852236837)) (node (lf 191321466445914) (lf 16375513183) (lf 191321466445914) (lf 191321466445914)) (node (lf 8658034801) (lf 1062940778772611108) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569877) (lf 123156241842248) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064438813) (lf 1080969471201968192) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040927463) (lf 1062972121162809418) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 127550328897572) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 127556503011396) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 756690504137375772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12101532535098123517960) (lf 909804096918732812) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040911023) (lf 828739301008375820) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957921293) (lf 864780749122306076) (lf 7453376426261984362564) (lf 24740957921293)) (node (lf 129753983303820) (lf 8855256902879259574312) (lf 129753983303820) (lf 129753983303820)) (node (lf 16443400389) (lf 1004410480183771174) (lf 16443400389) (lf 16443400389)) (node (lf 8255135803) (lf 11140382740) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243008891726479364) (lf 95668451344430) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802102669479) (lf 8855446056262632734764) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471084095537184) (lf 1062972119552196658) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3227907) (lf 753700) (lf 3227907) (lf 3227907))) (node (node (lf 270351) (lf 117658683899990) (lf 270351) (lf 270351)) (node (lf 516155) (lf 113257751363656) (lf 516155) (lf 516155)) (node (lf 66528037642313) (lf 630578717038575624) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506491) (lf 134151559610406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3375481) (lf 129756465823826) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 783712105122873372) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15906463941) (lf 122607492284436) (lf 15906463941) (lf 15906463941)) (node (lf 17248952553) (lf 1062926485121433612) (lf 17248952553) (lf 17248952553))) (node (node (lf 11610988677) (lf 774711505823563816) (lf 1044946171204436042) (lf 11610988677)) (node (lf 1071961176664260774) (lf 1080956277062434856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215052822) (lf 1004411579963850794) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754267570412) (lf 891810587452260372) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 14563860617) (lf 107214866546746) (lf 14563860617) (lf 14563860617)) (node (lf 8120705081) (lf 963865983540854830) (lf 8120705081) (lf 8120705081)) (node (lf 1876163) (lf 1099000917242314812) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 909828284765110308) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 8855139796094808195088) (lf 1237135) (lf 1237135)) (node (lf 869299194305118368) (lf 8265123247394833252438) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315742795) (lf 9127100424) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 115460130095146) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133315338247) (lf 107214597963811) (lf 7969840214434912895026) (lf 40133315338247)) (node (lf 102816082665643) (lf 981870486714122268) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893197967) (lf 134153237331988) (lf 13893197967) (lf 13893197967)) (node (lf 8121131123) (lf 115458116829196) (lf 8121131123) (lf 8121131123))) (node (node (lf 13892706443) (lf 819749701120606252) (lf 13892706443) (lf 13892706443)) (node (lf 3825623077) (lf 8264925065921484406828) (lf 3825623077) (lf 3825623077)) (node (lf 1549304248956297288) (lf 13557555274) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2105595) (lf 1062964968028782612) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 963877535526600768) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 1008906378532159542) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852630117) (lf 1004418178912763974) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 945864778902454308) (lf 3490079) (lf 3490079))) (node (node (lf 15100813469) (lf 7084324422609508073488) (lf 15100813469) (lf 15100813469)) (node (lf 1459205866317692932) (lf 860280996443275272) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1639371844329750572) (lf 8560054936911655288840) (lf 1639371844329750572) (lf 1639371844329750572)) (node (lf 3457359) (lf 101167015591986) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3342685) (lf 107764756545596) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1008885487811231760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 1062954524547579912) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211023) (lf 8560136001704948105224) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 7969876246530466807864) (lf 9597722763)) (node (lf 59927477723179) (lf 8855211866882985787432) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512453668770955282) (lf 122610042732580) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528305946681) (lf 8707836057283482812428) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1204243) (lf 878304193596047406) (lf 1204243) (lf 1204243)) (node (lf 11363716799950965997588) (lf 981879282807144492) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 794719) (lf 882810542271004722) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 846770192460890148) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280084) (lf 10939727944) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 8855365002464456196160) (lf 4094009373) (lf 4094009373)) (node (lf 16040911047) (lf 1044950569250971730) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 1099005860212703268) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 118760544075846) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 6715389547731715719196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 76972190040076) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946281) (lf 747674506507878412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887652997285959254020) (lf 927831143905607708) (lf 909834883042984004) (lf 9887652997285959254020)) (node (lf 1433647) (lf 8855274917277769089064) (lf 1433647) (lf 1433647)) (node (lf 16376332498) (lf 945847187588923430) (lf 16376332498) (lf 16376332498)) (node (lf 2056379) (lf 12348489748) (lf 2056379) (lf 2056379))) (node (node (lf 5838659591) (lf 100066497462326) (lf 5838659591) (lf 5838659591)) (node (lf 9076653869361651925158) (lf 7084387489496965791790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272225) (lf 1004410481391730744) (lf 15101272225) (lf 15101272225)) (node (lf 3318163) (lf 828760191729549348) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 1080983768276009050) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 117655797940296) (lf 1564859) (lf 1564859)) (node (lf 108807456308923179341512744) (lf 7453115184498247565320) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408193) (lf 8707691956389057855526) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 3473785) (lf 134154915053656) (lf 9597689991)) (node (lf 128105521160329) (lf 837755297430192156) (lf 128105521160329) (lf 128105521160329)) (node (lf 1613965) (lf 107764957872148) (lf 1613965) (lf 1613965)) (node (lf 7718199347) (lf 8560036924712169029644) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973575) (lf 864783498371137576) (lf 1140973575) (lf 1140973575)) (node (lf 1466419) (lf 927833890268758056) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 14966734898) (lf 135804116164807) (lf 135804116164807)) (node (lf 137455329968316) (lf 1098976173398310932) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 14564139169) (lf 981886984287633466) (lf 14564139169) (lf 14564139169)) (node (lf 12953526455) (lf 95665565270062) (lf 12953526455) (lf 12953526455)) (node (lf 1892547) (lf 909834883244310596) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 1044936275599491108) (lf 3522833) (lf 3522833))) (node (node (lf 1826959) (lf 6715371526736136437776) (lf 1826959) (lf 1826959)) (node (lf 1153027620231119008) (lf 8855446081551400173658) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 882780298319003656) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 129753781469226) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740061023700435124228) (lf 756694357259911184) (lf 8560172053591711318066) (lf 9740061023700435124228)) (node (lf 129205167038635) (lf 7896134290838605381660) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532717255) (lf 516132) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 129751768203276) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 94562832187427) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094058517) (lf 819749695013699628) (lf 4094058517) (lf 4094058517)) (node (lf 1843417) (lf 14497079384) (lf 1843417) (lf 1843417)) (node (lf 2056439) (lf 127550328897556) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 1008911880586788928) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 8855401025763917086774) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 1044943978019749958) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 1098987168514752548) (lf 3227941) (lf 3227941))) (node (node (lf 12953329809) (lf 8264916043329066860560) (lf 12953329809) (lf 12953329809)) (node (lf 1876165) (lf 860285394489851912) (lf 1876165) (lf 1876165)) (node (lf 16175177963) (lf 107761266884616) (lf 16175177963) (lf 16175177963)) (node (lf 3195219) (lf 115460666966066) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 134152364916786) (lf 155653)) (node (lf 352291) (lf 783705504831881232) (lf 352291) (lf 352291)) (node (lf 98530627489893313900199942) (lf 882780300131205128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057823917) (lf 127552476479496) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 92918464454791) (lf 878304191582781456) (lf 8560262125584258891826) (lf 92918464454791)) (node (lf 129205167022219) (lf 8265123215508996046876) (lf 129205167022219) (lf 129205167022219)) (node (lf 16174932113) (lf 101161445556260) (lf 16174932113) (lf 16174932113)) (node (lf 7986667575) (lf 828739303424589836) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784716) (lf 963864889196724268) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 4094107685) (lf 8264979109117012951084) (lf 4094107685) (lf 4094107685)) (node (lf 104576584825608357357895706) (lf 15570108479) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 828753594659684388) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 105561169854499) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 8855301948771138011194) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 945866978798223434) (lf 16443613413) (lf 16443613413)) (node (lf 3227943) (lf 972892974139195428) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3473761) (lf 127555966140476) (lf 1335435)) (node (lf 127005338443943) (lf 8265123208911926280208) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745221) (lf 860280996711710732) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194347) (lf 891787499184635912) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 774708756574732316) (lf 945857082992246840) (lf 11476885643)) (node (lf 59927477723149) (lf 8264925063722461151272) (lf 59927477723149) (lf 59927477723149)) (node (lf 16309248211) (lf 129757338239012) (lf 16309248211) (lf 16309248211)) (node (lf 113643491687329514818043960) (lf 107756703219732) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161207443) (lf 963877534318641198) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 8855364991469339918380) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827035) (lf 1004418177570586674) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 12348489764) (lf 17248952545) (lf 17248952545))) (node (node (lf 87971467575436) (lf 1008919579315667022) (lf 87971467575436) (lf 87971467575436)) (node (lf 12685107373) (lf 8855446067257749012544) (lf 12685107373) (lf 12685107373)) (node (lf 9076870068535266164902) (lf 122610042765400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 103365233573926) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 115462277578826) (lf 13221568645)) (node (lf 31338833174537) (lf 8264916049926136627228) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772377291) (lf 91265840758804) (lf 15772377291) (lf 15772377291)) (node (lf 1657395039200723048) (lf 882782497342259212) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10537246859) (lf 981891931620196380) (lf 9003074065242245660740) (lf 10537246859)) (node (lf 11142328850567594852366) (lf 8043645199630836695080) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 1062940778773078054) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846332141) (lf 14496235540) (lf 16846332141) (lf 16846332141))) (node (node (lf 1761431) (lf 1008906383028650038) (lf 1761431) (lf 1761431)) (node (lf 4362543159) (lf 864786790799114286) (lf 4362543159) (lf 4362543159)) (node (lf 876647) (lf 1044936275599810616) (lf 876647) (lf 876647)) (node (lf 3260681) (lf 945853783786012708) (lf 3260681) (lf 3260681))) (node (node (lf 1319055) (lf 123158389522528) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705601592) (lf 123153356161096) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1080992019110461608) (lf 801715503818244104) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3547567) (lf 8707908129171172032550) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 134155988795496) (lf 13355835527)) (node (lf 1044936279962468488) (lf 7600923335263932383260) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197556295) (lf 111057050353684) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 7969759128750899150860) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 1008913530189774888) (lf 5301723143) (lf 5301723143)) (node (lf 133603213598867) (lf 981877085797302312) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 14966816828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056863) (lf 1098981670956531732) (lf 1056863) (lf 1056863))) (node (node (lf 118759605059720) (lf 107214866939962) (lf 118759605059720) (lf 118759605059720)) (node (lf 32439015923739) (lf 1008901982096457774) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990851) (lf 1004421477313478724) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 1062952873400696868) (lf 3375389) (lf 3375389))) (node (node (lf 6509830173) (lf 7895963147455695224848) (lf 6509830173) (lf 6509830173)) (node (lf 680003) (lf 122606687084582) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 91268592222216) (lf 16846250187) (lf 16846250187)) (node (lf 3195211) (lf 8707709972986590625834) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 111063023042616) (lf 286739)) (node (lf 1466531) (lf 7084369458605781860368) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 909801897895477256) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941733) (lf 7305712368694143107080) (lf 1941733) (lf 1941733))) (node (node (lf 11342585993) (lf 107212047974416) (lf 9003074055346641010738) (lf 11342585993)) (node (lf 8633913990596238000266) (lf 6715389554328785485864) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131956429406352) (lf 122608700391460) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577781943) (lf 8707709956493916209164) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 1008913530458210348) (lf 9731956877) (lf 9731956877)) (node (lf 7852204069) (lf 7600923344060025405484) (lf 7852204069) (lf 7852204069)) (node (lf 1126021967331868826) (lf 15839256684) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1827007) (lf 972868784883023908) (lf 1827007) (lf 1827007))) (node (node (lf 51129505521685) (lf 117658683621448) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738222026781) (lf 963875879145504832) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 111057050501194) (lf 7047274567) (lf 7047274567)) (node (lf 3457321) (lf 118753430536228) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 111063828348996) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 6715371533333206204444) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098123534404) (lf 1004400582834143244) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040943823) (lf 8707908112678497615880) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 878297595318222876) (lf 1062950674377703480) (lf 1155085)) (node (lf 130304812884109) (lf 819747495990444072) (lf 130304812884109) (lf 130304812884109)) (node (lf 8929206034056095482002) (lf 14966636582) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332443) (lf 127550328438804) (lf 8255332443) (lf 8255332443))) (node (node (lf 945853788618670227) (lf 1008901980485607470) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717107957911) (lf 963864886311043116) (lf 101717107957911) (lf 101717107957911)) (node (lf 70925010313305) (lf 122607492628530) (lf 70925010313305) (lf 70925010313305)) (node (lf 3187075) (lf 13556596772) (lf 3187075) (lf 3187075))) (node (node (lf 103364831715468) (lf 1008923975214694486) (lf 103364831715468) (lf 103364831715468)) (node (lf 12684992669) (lf 981897974504865864) (lf 12684992669) (lf 12684992669)) (node (lf 66527500755017) (lf 129749620613212) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359035) (lf 11140825126) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3506545) (lf 129755928952906) (lf 1006706695)) (node (lf 57728185999397) (lf 783712101901647900) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663173) (lf 1826836) (lf 1663173) (lf 1663173)) (node (lf 141303419347177) (lf 972854491231846412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537279629) (lf 1080971123422527516) (lf 1044943972181180486) (lf 10537279629)) (node (lf 131403384971407) (lf 963862685005971496) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426781003847) (lf 860285396771553322) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248985277) (lf 16375513108) (lf 17248985277) (lf 17248985277))) (node (node (lf 14429642887) (lf 864793393975787578) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023607) (lf 8855301942174068244526) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1004411581171810364) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 1062947375842476068) (lf 3244301) (lf 3244301))) (node (node (lf 1269903) (lf 6420169578360718196752) (lf 1269903) (lf 1269903)) (node (lf 106115557171361) (lf 8265123242996786741326) (lf 106115557171361) (lf 106115557171361)) (node (lf 131957033566376) (lf 1044909887320129544) (lf 131957033566376) (lf 131957033566376)) (node (lf 3260741) (lf 107763548586026) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 8560118010396182773810) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 864776898415689756) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339913230) (lf 127550328922132) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 107761535320076) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 92367030345768) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376418857106) (lf 7084333445201925619756) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882121) (lf 13289119814) (lf 66526426882121) (lf 66526426882121)) (node (lf 974943) (lf 1044943972181000212) (lf 974943) (lf 974943))) (node (node (lf 3959660571) (lf 107215269199936) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 8855301946572114755638) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 1062957271447494724) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 1062957271447273508) (lf 3359007) (lf 3359007))) (node (node (lf 1319069) (lf 6420241635954756255760) (lf 1319069) (lf 1319069)) (node (lf 1728707) (lf 74773166325768) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 93467615510536) (lf 1941613) (lf 1941613)) (node (lf 3342667) (lf 8560181056392919564330) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 127555697705016) (lf 1204357)) (node (lf 30239724216359) (lf 8855301925681393827856) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 972852292678778888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 6936804508817045258248) (lf 1957999) (lf 1957999))) (node (node (lf 5033287691) (lf 981874338628845584) (lf 8707709980683172020280) (lf 5033287691)) (node (lf 24741897609229) (lf 7895981175048344272936) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470512453668972421186) (lf 115455096930340) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621122617) (lf 8560181039900245147660) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10805715085) (lf 107213927415852) (lf 10805715085) (lf 10805715085)) (node (lf 7852236821) (lf 864785694508711980) (lf 7852236821) (lf 7852236821)) (node (lf 1567305453124927516) (lf 16376389748) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658034785) (lf 1098969576328445988) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569869) (lf 123158389325896) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575917) (lf 105561169920064) (lf 4362575917) (lf 4362575917)) (node (lf 16577798375) (lf 972892974609006674) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 129749620588580) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 129755526299716) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 8264898035527627112476) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663051) (lf 1004413776973873164) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 882782497342128140) (lf 16040714415) (lf 16040714415))) (node (node (lf 80999653353768227677749252) (lf 878307490923020316) (lf 7969885260326791331908) (lf 80999653353768227677749252)) (node (lf 1062952877763674252) (lf 819747499211669544) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443449541) (lf 1004411579695415334) (lf 16443449541) (lf 16443449541)) (node (lf 2056435) (lf 1044926379994693652) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 107214061633582) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 1008900882584829996) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 1098983324385181746) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260675) (lf 15570108452) (lf 3260675) (lf 3260675))) (node (node (lf 778273) (lf 117660831383638) (lf 778273) (lf 778273)) (node (lf 516151) (lf 981902372551442504) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 76974940848136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522875) (lf 7969822193439333613606) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764852231) (lf 3408249) (lf 14496268376) (lf 4764852231)) (node (lf 101716168335497) (lf 7084369465202851627036) (lf 101716168335497) (lf 101716168335497)) (node (lf 13624713357) (lf 105015708942356) (lf 13624713357) (lf 13624713357)) (node (lf 1153054011731837160) (lf 1098955282677268492) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11611119757) (lf 783718705078321192) (lf 9003074085033454960744) (lf 11611119757)) (node (lf 1071961176664260750) (lf 92367030386728) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 93464864456746) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058959936815292) (lf 972875381952888852) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14564139159) (lf 927843788759089210) (lf 14564139159) (lf 14564139159)) (node (lf 8120639529) (lf 981880382318772270) (lf 8120639529) (lf 8120639529)) (node (lf 1876131) (lf 891820491177246788) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 945857082320945188) (lf 3408145) (lf 3408145))) (node (node (lf 1564823) (lf 702640714760290320) (lf 1564823) (lf 1564823)) (node (lf 1153027620231151800) (lf 981902374564741206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742763) (lf 801715503818375176) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 118758665027626) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541129293829) (lf 105564055560256) (lf 8560136024794692288562) (lf 22541129293829)) (node (lf 96218878664843) (lf 1008892084880998428) (lf 96218878664843) (lf 96218878664843)) (node (lf 16040714439) (lf 134155384815636) (lf 16040714439) (lf 16040714439)) (node (lf 8121131109) (lf 118756651761676) (lf 8121131109) (lf 8121131109))) (node (node (lf 11745222791) (lf 837764099630121004) (lf 11745222791) (lf 11745222791)) (node (lf 3825623061) (lf 8855220876281263800364) (lf 3825623061) (lf 3825623061)) (node (lf 15101272279) (lf 14966931530) (lf 15101272279) (lf 15101272279)) (node (lf 2105591) (lf 118753430536212) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 981890282822516800) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 1080963973643829302) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693637) (lf 972886377539240006) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 108857825738788) (lf 3522847) (lf 3522847))) (node (node (lf 1319057) (lf 774698305577123856) (lf 1319057) (lf 1319057)) (node (lf 11953940559313576148996) (lf 12818907144) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639370194860933164) (lf 97865662087176) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3490127) (lf 103366038880306) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 108864268189756) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1080943082922901520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 1062924286098661384) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210991) (lf 7969876220142187741192) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 1080953530431176720) (lf 8560172056890246201400) (lf 10403029131)) (node (lf 59926403964941) (lf 774711502937882664) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222074355730) (lf 6376095780) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66527500640313) (lf 91262015537172) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422724115) (lf 864786796906020910) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 1008900880974020652) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 1004410480989077554) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 882798990016725028) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280076) (lf 13087211592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557187757) (lf 927847084408291392) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911015) (lf 1062964968028889170) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 1099008059235991588) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483200005) (lf 3260781) (lf 13288308806) (lf 2483200005)) (node (lf 1384489) (lf 6862963500321660567580) (lf 1384489) (lf 1384489)) (node (lf 12175328513094792527882) (lf 1062926485121916940) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186217) (lf 9395535884) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887652997286160605188) (lf 927848736091652124) (lf 945863680062013508) (lf 9887652997286160605188)) (node (lf 25841409253391) (lf 837761897721184296) (lf 25841409253391) (lf 25841409253391)) (node (lf 134154915823812) (lf 1004418176765280294) (lf 134154915823812) (lf 134154915823812)) (node (lf 16846315739) (lf 12616957972) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 107214598111286) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 837765193034842158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564909216) (lf 909828286174543928) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326211) (lf 846774590507466788) (lf 3326211) (lf 3326211))) (node (node (lf 778255) (lf 119859854639194) (lf 778255) (lf 778255)) (node (lf 1564855) (lf 1008926169741606984) (lf 1564855) (lf 1564855)) (node (lf 108807751456828358694338600) (lf 8559919828922833928200) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440961) (lf 8560136018197622521894) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 3506553) (lf 15570108508) (lf 10134560903)) (node (lf 101166412513416) (lf 8264979100320919928860) (lf 101166412513416) (lf 101166412513416)) (node (lf 1941645) (lf 107758515421204) (lf 1941645) (lf 1941645)) (node (lf 16577896691) (lf 93467883945996) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 864783491928686632) (lf 3154255887) (lf 3154255887)) (node (lf 3959873587) (lf 8265105207707556298792) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 12819300408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753864851644) (lf 846777889042399252) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 14564139145) (lf 1008908582051905594) (lf 14564139145) (lf 14564139145)) (node (lf 12416639145) (lf 927837188803641390) (lf 12416639145) (lf 12416639145)) (node (lf 1892515) (lf 1004413780731969604) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 1062950674377408548) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627507527822) (lf 6862945479326081286160) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1597507) (lf 1008926171352268890) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 891787497707962376) (lf 16040960235) (lf 16040960235)) (node (lf 3342663) (lf 134151828045866) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605864921497911300) (lf 878294295977984016) (lf 9002893911361545863218) (lf 79791760605864921497911300)) (node (lf 129204227498123) (lf 8043708243428550230044) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092016033906830) (lf 1564708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147495) (lf 134149814779916) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 94568939323436) (lf 1187857) (lf 1187857)) (node (lf 7852236851) (lf 8264961094718503436332) (lf 7852236851) (lf 7852236851)) (node (lf 51133398278219) (lf 14496292952) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 129749620588564) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 1008911876090257472) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109979) (lf 1008906380142968886) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 1044943972181205062) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 945866977925742628) (lf 3309861) (lf 3309861))) (node (node (lf 15101075617) (lf 8855211853688846254096) (lf 15101075617) (lf 15101075617)) (node (lf 1613957) (lf 1004400582565707784) (lf 1613957) (lf 1613957)) (node (lf 132507057873069) (lf 108860778528776) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227987) (lf 118759201898546) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90119) (lf 3473751) (lf 103366441533496) (lf 90119)) (node (lf 417827) (lf 8264925050528321617936) (lf 417827) (lf 417827)) (node (lf 98531217785703672605851654) (lf 1004410478170505224) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974509) (lf 129751499767816) (lf 1974509) (lf 1974509))) (node (node (lf 11342520455) (lf 864780748316999696) (lf 8707836078174203740210) (lf 11342520455)) (node (lf 6862972516324592599178) (lf 1008892086491807772) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1974497) (lf 122607894986788) (lf 1974497) (lf 1974497)) (node (lf 16577880279) (lf 8560117989505461846028) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 963877534184423468) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4094107669) (lf 8855274919476792344620) (lf 4094107669) (lf 4094107669)) (node (lf 120410684874907) (lf 15570821224) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 846767993437601828) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 105564055994432) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 864793391090106426) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 1004418179181199434) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 115454895603748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3490145) (lf 129754989428796) (lf 1597579)) (node (lf 100616656707719) (lf 1008885489422041104) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933166948361) (lf 1004396184787566604) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194343) (lf 8707754990291166740488) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 774704902311346204) (lf 8707809059874974351416) (lf 13624369291)) (node (lf 103915460059277) (lf 8855220874082240544808) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 134155384815652) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445145505848) (lf 108856349065236) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013756563) (lf 981891932828155950) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 927836089292013612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 972875382422962226) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 12616957988) (lf 17248952513) (lf 17248952513))) (node (node (lf 103364831715482) (lf 1080977171206242382) (lf 103364831715482) (lf 103364831715482)) (node (lf 12685107357) (lf 1008911877701107776) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 1044953867785855064) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 107763280150566) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 118760812511306) (lf 13221601413)) (node (lf 57728185999399) (lf 8855211860285916020764) (lf 57728185999399) (lf 57728185999399)) (node (lf 14698504331) (lf 105014769303572) (lf 14698504331) (lf 14698504331)) (node (lf 1657395039200706664) (lf 891789696731217932) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11610988683) (lf 1008895937198424092) (lf 909835982554611782) (lf 11610988683)) (node (lf 11142328850567594819598) (lf 8265006128515753967656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426915254343) (lf 1062972118746890278) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846332093) (lf 753684) (lf 16846332093) (lf 16846332093))) (node (node (lf 12282159251) (lf 1080963977066709046) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 7896071250339426730030) (lf 3825655849) (lf 3825655849)) (node (lf 942183) (lf 1062950674377728056) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 972875381952888868) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 131952335061104) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 131949449314376) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1080992019110461608) (lf 882780298318872584) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178821) (lf 97867943788586) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 134156257230956) (lf 11208417415)) (node (lf 127555698237576) (lf 7896071240443822080028) (lf 127555698237576) (lf 127555698237576)) (node (lf 43435743043599) (lf 115455096930324) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 97865930522636) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 1080956280485314600) (lf 5301985295) (lf 5301985295)) (node (lf 837769598262853778) (lf 8855446054063609479208) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777753) (lf 13154902084) (lf 1777753) (lf 1777753)) (node (lf 1007735) (lf 891820483057057812) (lf 1007735) (lf 1007735))) (node (node (lf 972878685320429704) (lf 105557948629027) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 67623924949035) (lf 1080959576134516782) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990819) (lf 107758314094655) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 1098981670956531748) (lf 3391773) (lf 3391773))) (node (node (lf 4362346513) (lf 8264898028930557345808) (lf 4362346513) (lf 4362346513)) (node (lf 1614019) (lf 122609640030271) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 6789149491433807593480) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 7305793452179133595690) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 115461069619256) (lf 77978150488493595035746308)) (node (lf 3020234789) (lf 819734305072136208) (lf 3020234789) (lf 3020234789)) (node (lf 1035945575865442498) (lf 1004413776705437704) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906676909) (lf 7969795155348894924808) (lf 15906676909) (lf 15906676909))) (node (node (lf 756683911430455428) (lf 927831143100301328) (lf 7231970454783723536440) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 7084324435803647606824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 108858027065380) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 7305793435686459179020) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956873) (lf 1080958479508570156) (lf 9731956873) (lf 9731956873)) (node (lf 7852204053) (lf 7896071249239915102252) (lf 7852204053) (lf 7852204053)) (node (lf 1126021967331803290) (lf 15838576735) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445859000902036996286) (lf 91265639432228) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537050976269) (lf 117660831105096) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124077) (lf 981890277923422272) (lf 4094124077) (lf 4094124077)) (node (lf 7047274535) (lf 1044946171204460618) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 1044953867785797668) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3228003) (lf 118760409858116) (lf 872488965)) (node (lf 127005875364007) (lf 6862945485923151052828) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532526851584983048) (lf 882782499154460684) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040943791) (lf 76968230027276) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559947) (lf 837759151358033948) (lf 8707908139066776682552) (lf 15944059559947)) (node (lf 103365704237196) (lf 7896026211044618059816) (lf 103365704237196) (lf 103365704237196)) (node (lf 14564352197) (lf 1004400584578973734) (lf 14564352197) (lf 14564352197)) (node (lf 8255332411) (lf 129749620129812) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946329107) (lf 1008913530592428078) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669491) (lf 8265123224305089069100) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555800609) (lf 1044940128856637490) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195139) (lf 14093533220) (lf 3195139) (lf 3195139))) (node (node (lf 270363) (lf 1008923977362178134) (lf 270363) (lf 270363)) (node (lf 864795044787617948) (lf 1008919572671742024) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 66528037642341) (lf 1062977062656868447) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391803) (lf 127554489745446) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543577607) (lf 3539313) (lf 134153975529546) (lf 1543577607)) (node (lf 57727112224777) (lf 8264925057125391384604) (lf 57727112224777) (lf 57727112224777)) (node (lf 1941707) (lf 105015306240020) (lf 1941707) (lf 1941707)) (node (lf 16175177961) (lf 76971988254732) (lf 16175177961) (lf 16175177961))) (node (node (lf 11611021453) (lf 85769960316956) (lf 8707908146763358076998) (lf 11611021453)) (node (lf 131403384938639) (lf 981877083783888936) (lf 131403384938639) (lf 131403384938639)) (node (lf 47834326425623) (lf 882798991828877354) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248919741) (lf 846774590507466772) (lf 17248919741) (lf 17248919741))) (node (node (lf 14429905047) (lf 878307492936286266) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 864786794020339758) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 1004421476776607804) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 1098976173398310948) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 7084252365015470014480) (lf 1564827) (lf 1564827)) (node (lf 141300197728441) (lf 8855419053356566134862) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925227) (lf 1098953083653881864) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 108863060230186) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 3506559) (lf 8707691962986127622194) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 927827290380369948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 129755190755348) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056519836713138) (lf 108861046964236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 107213658980392) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 783720897994670124) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769417) (lf 13288333382) (lf 66526963769417) (lf 66526963769417)) (node (lf 909407) (lf 1098987168514752532) (lf 909407) (lf 909407))) (node (node (lf 6107144219) (lf 927847087293972544) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 864791192066850870) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258181) (lf 909835982755938374) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 1098986069003108388) (lf 3440927) (lf 3440927))) (node (node (lf 10805813393) (lf 6715389541134645952528) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 747672311309844488) (lf 1613893) (lf 1613893)) (node (lf 1639371844329750628) (lf 7231889363602151653384) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359055) (lf 8707755008982864412714) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3244381) (lf 129754720993336) (lf 1335429)) (node (lf 56628540203047) (lf 864770301345923088) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 1004421473286946824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 7969822176946659196936) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033385995) (lf 981891930814890000) (lf 9002857885863061717048) (lf 5033385995)) (node (lf 59926403964965) (lf 8043555127638289121320) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470404365078690807826) (lf 122609640030244) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077785) (lf 8707754992490189996044) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10805715081) (lf 819750800632234030) (lf 10805715081) (lf 10805715081)) (node (lf 7852040213) (lf 927836086473392172) (lf 7852040213) (lf 7852040213)) (node (lf 191321265094684) (lf 860288695843356722) (lf 191321265094684) (lf 191321265094684)) (node (lf 8658034753) (lf 11408850980) (lf 8658034753) (lf 8658034753))) (node (node (lf 85835946946058649289785356) (lf 131952334995528) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575901) (lf 7896134310629814681664) (lf 4362575901) (lf 4362575901)) (node (lf 15638257863) (lf 1004421478253002834) (lf 15638257863) (lf 15638257863)) (node (lf 3408175) (lf 134148203970596) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 134153572876356) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 8855193845887406506012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033081278475) (lf 1004418175020449804) (lf 50033081278475) (lf 50033081278475)) (node (lf 8855513644349823500462) (lf 972854491231715340) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652990688889487364) (lf 89620667236380) (lf 891820484533469252) (lf 9887652990688889487364)) (node (lf 1062952877763674252) (lf 7084387486198430908456) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134154915823812) (lf 909818390569893926) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056427) (lf 11408850964) (lf 2056427) (lf 2056427))) (node (node (lf 3691175955) (lf 837769597188259894) (lf 3691175955) (lf 3691175955)) (node (lf 135801968418967) (lf 1080958476622889004) (lf 135801968418967) (lf 135801968418967)) (node (lf 12987084341976450662432) (lf 1099000916571226162) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3285391) (lf 15838576676) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 1008926174237950042) (lf 221207) (lf 221207)) (node (lf 516143) (lf 1008923970718318664) (lf 516143) (lf 516143)) (node (lf 62129453998121) (lf 7231754255613330292744) (lf 62129453998121) (lf 62129453998121)) (node (lf 3350935) (lf 828753597075750950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3424633) (lf 127557845188696) (lf 2617434119)) (node (lf 128105521160359) (lf 819740902141902876) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906463885) (lf 101161445556244) (lf 15906463885) (lf 15906463885)) (node (lf 7852679251) (lf 91268860657676) (lf 7852679251) (lf 7852679251))) (node (node (lf 6346382602072256233604) (lf 819747502097350696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664227982) (lf 8265069178910537269288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415315) (lf 1062972119015325738) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754267570364) (lf 1044932977064558612) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 12416458889) (lf 927848738104918074) (lf 12416458889) (lf 12416458889)) (node (lf 66524816023593) (lf 1008901980485648430) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925351) (lf 891820484734795844) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 972878680487821348) (lf 3457297) (lf 3457297))) (node (node (lf 1826967) (lf 6346436645261274316816) (lf 1826967) (lf 1826967)) (node (lf 9445602264933595545760) (lf 8855446079352376918102) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449960523) (lf 828737101985251336) (lf 7449960523) (lf 7449960523)) (node (lf 3227975) (lf 11409260586) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133315338245) (lf 734172510832263184) (lf 9002857882564526833714) (lf 40133315338245)) (node (lf 129204361732267) (lf 1080949679992668188) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893165199) (lf 122606686879780) (lf 13893165199) (lf 13893165199)) (node (lf 2007283) (lf 9395994636) (lf 2007283) (lf 2007283))) (node (node (lf 13892706439) (lf 864785697394393132) (lf 13892706439) (lf 13892706439)) (node (lf 7852204083) (lf 783720901215895596) (lf 7852204083) (lf 7852204083)) (node (lf 1777879) (lf 14093639762) (lf 1777879) (lf 1777879)) (node (lf 2105583) (lf 1044953867785797652) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 981891934036115520) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 100063611781174) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693605) (lf 1004421477447696454) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 1044943972181000228) (lf 3178789) (lf 3178789))) (node (node (lf 1581217) (lf 7895981161854204739600) (lf 1581217) (lf 1581217)) (node (lf 11953940559313576148996) (lf 9127583752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639371844329701420) (lf 101164197019656) (lf 1639371844329701420) (lf 1639371844329701420)) (node (lf 3539279) (lf 107764085456946) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 111063291478076) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 79172890853392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 76972189581324) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960527) (lf 8707745983091911983112) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476770955) (lf 89619862323216) (lf 7969885253729721565240) (lf 11476770955)) (node (lf 33538124849165) (lf 7084333443002902364200) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698602707) (lf 14966030372) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950943320) (lf 294932) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570207763) (lf 878307492130979886) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 1080958476085690412) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 891817741525762098) (lf 778327) (lf 778327)) (node (lf 2105585) (lf 891806189405683748) (lf 2105585) (lf 2105585))) (node (node (lf 103914386186381) (lf 963883583041880142) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187741) (lf 8855401031261475225664) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781959) (lf 1062972121699680338) (lf 16577781959) (lf 16577781959)) (node (lf 3375413) (lf 93469628776486) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 127556637229126) (lf 4630683653)) (node (lf 31338833174565) (lf 7084324429206577840156) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519691862294538) (lf 1062972117002059788) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242088) (lf 801717702841630732) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720907) (lf 963859940924637212) (lf 8560262135479863541828) (lf 86321394720907)) (node (lf 61026049810471) (lf 864783492264230952) (lf 61026049810471) (lf 61026049810471)) (node (lf 16376283332) (lf 972868785353195558) (lf 16376283332) (lf 16376283332)) (node (lf 16846250203) (lf 13153894420) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237139) (lf 927848737836482614) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651826838) (lf 8264979110216524578862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 945857083193573432) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 882803388063301668) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 1080987066810892384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 1080983764853276744) (lf 1564847) (lf 1564847)) (node (lf 132506789404841) (lf 8707493781512778776584) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473729) (lf 8707755006783841157158) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 15838576732) (lf 11208302727)) (node (lf 127555698237606) (lf 8855274910680699322396) (lf 127555698237606) (lf 127555698237606)) (node (lf 15906414733) (lf 122608700391444) (lf 15906414733) (lf 15906414733)) (node (lf 16846332147) (lf 6936741460621285212172) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 878307491728326696) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 963862687287787560) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 12348809272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056891) (lf 101161244229652) (lf 1056891) (lf 1056891))) (node (node (lf 101165808402568) (lf 1008913531397734458) (lf 101165808402568) (lf 101165808402568)) (node (lf 12953526441) (lf 963865985822670894) (lf 12953526441) (lf 12953526441)) (node (lf 1990891) (lf 945863680263340100) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 1098979471933243428) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 7084306408210998558736) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 1080983765390327898) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 972852292208590856) (lf 15906726059) (lf 15906726059)) (node (lf 3424585) (lf 6789203553321033809962) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9740205152082650513412) (lf 774708755769425936) (lf 8560181060790966075442) (lf 9740205152082650513412)) (node (lf 102816082649227) (lf 8265069172313467502620) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843407) (lf 778276) (lf 1843407) (lf 1843407)) (node (lf 8121147479) (lf 6789203536828359393292) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035172900632860393480) (lf 94562832375852) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3422855189) (lf 8855256905078282829868) (lf 3422855189) (lf 3422855189)) (node (lf 67626206978123) (lf 14967046232) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056415) (lf 1099005860212703252) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 1008913531800387648) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 1080963974181027894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906709733) (lf 1062958370959122502) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 972888576092618788) (lf 3326245) (lf 3326245))) (node (node (lf 1335331) (lf 774698308798349328) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 828737104602660872) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 115457848393736) (lf 1941739) (lf 1941739)) (node (lf 3277139) (lf 11946131506) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p29987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x452a884c3bf22110b4e1df82d285b30efc16c447d8a5211f2143c20b050d0a2e105828a8513082c14445098a4a1422225c3eb08950cee1de833a867f0ef419f4341877a0d021c2c3bb070908e61048238846b082411a423b841208ea146c20b05190b9e10682e685d7083417544ad87da12b2119c209046510561f4841489cb149c27244e38a4e138a270c52709c10ce61de8338867b0ef419e42ef841a0bba174c20d05d10bb610682ec851f082c147441787d2105a209c3e90825103e1f4840e88230fa420844dd8a4e137226fc52709bd0f561dc83d487af0ee41eb43d387720f4a286c5250a19142e292850a8a1f149428751c387d2470a8bec20b22f945be0f8916ea223149c888513d841a44f288dc3bd223517de10485f6a39f16048e442d5846608e42ce82d4a39b00fc1fb478b90b21e2a8d2c145234a05823d3c8590f4d472e03181dca39318ac32a51c783ee0f628e2c70f059e07728e1c06b0b46105a8e0c0f501e200b21fbc3df07ed46fe2ad8021046d46f628d871d0a653b1e7639023031e39da8ddc18301d207728dcc57f0b9146de0fa815e86ff1aec1bf45378a3614da8dac5990b9146ce31386250ad146c61de8143067146be34f91ad9046215e42c8856a357032c0d551a98b321712584c6f50df61b4a530cb0914da29841c58a48a34f1c7c30486d4a34b149c3ab91990d16138a8c9c3eb0bd215a2584d193162a0e34584438187760e028d1c1c10396057a8d0d195233f07b40e581a6a33b465c8cc519b8dee177436c519980be08e28cbc5a10b3a1c3a8cac1ed02bd464e1c98399170d46461528e3ca31f1aec1c0513f8e3e44fa8c6c07f231720dc3a3c81d0e8d46260a1833ea30f0fa42cb8412a1fb08242cc82348f2b43f43ca518581ba0b1a8c1c1ef074e45fa1c1c3bb070546061dd86bb070545fe0bc81a8a2fb17a4054828c85af0efc16b40b58122175405a9175a2ea09c28bdce5d1cd60a6c73d51798ade16f2865c2d3217f18cc317856884e308140488270a16b432c85f842321691e3e14e878ea19710a420e90caa2ef11c42255175a1f61d2a55ac14509c11f3e01d87908f2707040e581608f2315d41fc478f8aea17541ef8205012200ec138878f07f11e1640e87ce8ec320743b047638f6e1d8a3abc5a315691a0e39186d8826f07a438c851b0c3a0edc06e8363103e2094434884b0eda1e544338757109245c41638105020e190c32282690b1e0144048802f0baa15ac13887930f2220744288739105e1e14007854b043a04dc34181bf0de205ac3558382a2e71ca40fe83d8a2e318741db80dd058945be1d5916d8e460f628b5c51b0e3214d2862c09904dd05a60b4857b0aee43120b4cf6d0ae63dba0b2c165038605a28b4c12b09590c9e1da8326a2cf1d0c3e45145876245121fac03507e945961958ab485c700b487482e30679458e3dc916190d21e528afce9f04823aca8aec51b0a6a06648adc8210ecf21943b34167828a059a8acc6b70d6a15a28abc5e10c6d08de1048236956b082455a43db87720f6a8aac1b90209454e35c86d8a2a305bc282514f8c3a19128a6c61d042a0b1a8a5c6bd094a14328a4c51b03d6451429a91478f82209e4148826a28b07ac1e55143828607dc1ad8166a2831acc0b9836a8d830eec360913f8c4a1c3a29ec5230a7944f6336812b05d506b607681fb023106ae0d581c1035944a62a591290be944ee2c88059081144e63bc874390c61d0a89bc113011d44d6029807e8e631f2402987310e8601fa899c6bb0e1d44c638f86d2a25f20ec3bd512d849e0842895c72d0f8d44a641c88611059449e2e985f0a24b07dc0b1475f83da058a39bc7cd0e6e1d7c099512386ea0772890c3f5223f17d488ec7cb1077214441d51198342044406b478fa2321e3a88dc68f029e0cf23f1c7e3223321843e351178fc621843bb51158af200fc1fc51138cd61b0c17651118d1e053c270510f83ca06fc299876d10d2207a886c8430ebd442e0e281c305ae1c0c19f51098c560b5a883c6b90a19441604f80d68bef166412b833100ce08e22f9c5f70a8217ca881c5d30be91e261df82d48dbb14a431a847c8db71b6c37986dc8e7f1cfc3c451018f0e1f6e40e87daa1ff1bc4322886721fb21a442247d390c21f8a396c72d0fa543ee430878ea1f305140ee47ff8e6e1ffa87bc58d080d20d639888348fab1cc43ea50f58fce21443fe50f38e761e4a3f5c5f50fc6218441c478390c61e0a168c3bf05a11cee39d87ea8f0321843c050f1821243be41290ed90961d5a875c149029a00b2874c14b028e00b2873c141027e00b21ecc3b907b1439635c817b0a19438e06e8106956b01ac11c43c987620f22555caab06a60d141a88ab495572aac5b7834715952aae1a483551555425e72e82a31fb53d9e71e8f37053a3c5a7afc2a31cf93cf60e181cb0351388e20d8429084a388a108c20104210bc617890971e7a3d9c179907685e33d7c18482f1060a3d3a86fd0df06120c1479c4f3d85ee0c3479e50e19e4e0c047fa5097a12e3d7e7af82fd06263cea7afcf5f05f241c286fcf250626406284bcf5120d20c0484b50dd80c6019c0ee4e2f86ba050c0b243f387be0fca6d8d0dd1b6200bc0198e2e9b6343746e080391b6143760188037007a36ca86dc2a50536397286cc29b05423c5a86bc1eb078d) (ReplayFast.packedGroup 6 0x4b363d78796a59709d43c452c784420b4c1688703258d4b2611082d7258f074c19f52c5893e4442961c5a300d610528f4c0f923d14b063a887d0a57f14ac24652bd906a1f22912c6b924494aee0f592029027204c41052b98ed61f0295bc0df02094ad693183f6a33b186c06f919ca5671c9c8e352b184e64602957c7950c854ab60ba817700594aae041802ca55311b420f8644a2db07ec8b652a7a1da1dc2952c5b700f24642951c17923014a860ba81a6a50f187406e87f70fde1d6c3ce8845250d4a7e30e80dd103e20948b090ed10864a1e8b8928702094a7637a86fb0db14a6e3a88840a5331c8435d86d8a52f181c36c529584d63f2a949c6870e1d4a46311846aa51f199c387528d8e4e0f62945c62305894a260f8917ea50f0a7432152858b7a4a0e41a8778a5031f044138536a4ff00ec05d527d8c260ad293dc0dd0c3a4672920c273248207348c0527981ba041293bc723238d453e412884321da207c8b080dd0c3a453c4318249020d49d62ef8288a1f3149c87c52738b4e47223f0c7e1104949c6135836ca4df2014269526d8d7205ec912526b82f6487a8f8d1f10c8549a606881a4a4bf02cc92f526785a20b5c317828ca4cb1ae491352638efe1f42930d0ef0a6d497e06e826b020a45c492ed1610ea5496e0e9815ea4b309dc2f5525781ce11b292ac5f500fe1d2442052538e4e48ee0fb923aa40f0794059916b240e20940dc90ed020918163028568a4a313a42008685027a134a927c08d249b07d408c524b82860cf28fec61b23f9492606f846d08461912923c72903fa48ea922c0dd24870f249088104a47f187491f524184e61e2291fd217247b213c321523b86be0f6a91cc1730d660db2732ce6505463fc291bc6770da548d60b98504a46707140e98160a463017c11b522f852e3e7a8aad155033948b62cc8236a45748441e4522982f6143a913c49f0a114896220850ea4471b442605221a25e17d2903c1e5240d487e0f681a4a43b05741ed521b888248660c286c30a1d191e38184e28c83191c3718640a42f078c90ac71b0791484e08392118eb21f02907c0ed0f11483638e83c8a417183433c86d2a41306447645207a2d648168ad819ca4071c748ff83c8a40305940a18360a3ff451c29a51fd81be11aa8fdc0df23b147e62c085c8a3ef210c32251f58d72143a8f9c61b080211b2427c7c3109d47c68f68536a3df475404751ed904e21328f5c7ef0ea547a631a8788a3cf13ec0fc853ca3cb13ec29e51e38c460b1a8f0c5830b2e17228c8c107232219128efd0ed0ed147763ff87cca3b745ac8ecd0ef020d475e1248f34a3ab016c02e81dc8e731ce43b951c58afe17128ddc1f707b543c6878916aa34b06fc418519d820a190c8c8c75b109d4626062802ca30b037c08351779e5215e479c515d9b6a381c14e8deca2a339e4831829d1fb1452631582d28f6b0db43da882aa27f04ac33682ec826f0eec09b5121877e471288cc3eb22ed0b8e1de82e2a21f146c887510b87be448216ac20905a943de10491a4a1af0ef48c450cb877e432a862c209233921c60f2915c816b0a7405a486f8ae617d2436c3b1229121ae29291ba90d31adc89f486585424642431c3b723091e461ef879087eb0f7c1fa48618bb6431242cc51d22a121460e3910a90970f8487b484980864462414c043226d0f2e1d883ca858b0edc162426f840a09ba40ec1e721c514d628d853488070f84201440987c21022194c3b506510876101821c8437080c10d42198406086210fc203043d0b1e1db82c685830edc160443d87c610f2161c3b705851fd61d890d6878f0ec41e343c587620f121e1c3b107851f1601f83f287e30f7c1f843f987be0fe224cc3e5093110161f08404880f0f84203440b87c2102a24ac3e5092912761f2849c892f0f9424b45058a3a1412235c52108d51dbe3e2876e8f871f143e147b58f8a1ed23cec7c50f391d6e3e2875a837f20a40df476b90521daa3dbc8290fe91d664148758801f1edc007477f8f6e1dfa3a8c7b70ea11d263db87488e73207439c474f903a1d3a421c84b10911fce42587f28fc3212c3f0479990961e623c6c84b0f191e8e42c87a2900b216440247df90b21f7a409c86510251ebe43287ae8f4321943d0482f90d220ba39ec8690e7920464348810900721a440147ef90d21fba3d6c8690f591e9643487a49033210c40c480d9086203240bc851102d1f9e42887e68e9b21443a6480b90c6202a3bac8610ee91cae430872a8ff321843fc46f190da1bc2433c8710de120ce43586f0906321bc378482f90ce1bc22a5c8310a9520b6417854a8eeb20b42a547739066152a0dfc773037d1dc63b881be8edf1dd40df476d8ede06fa39ec76d037d003e39e800e8e731ce400747358e6a003a399c733001d1cbe397800e8e571cac00751d388de112a1b4c3b306d10dae1d9836a86db0ecc1b644d18a3e1342269c51f09a511a6290846888db1484236443b87c610ea21fc3e3087d10e61f1843889370f9424d45338a3614ca298c51b0a6146f60f591bc86ff0eec1bf51078a4a441a8cdc6fd233546661049198956b149c55a51938416464a8c7c3bb231d460e0669182a2cb168c8b2516b83d245aa8a2c71d228945a63369168a22b0f7c88a51d183e614f2889c20d222545061d99140a2770f8489d514b8a4a)) (q (ReplayFast.packedGroup 6 0xc0417f8c729af704846bd4c558afa01041de83b904220bcc11e836118a9345e2be8041077a0ee41fc87d10efe0844185823d06c2345a6bdc65b093520c69bc88308beb17542fa4d558796217e3e1885e9a5f20dc3c283f09a371c5c1e54d0d89fa126a601cc0318f93346668883f0be9341e3c0821a99e717542f84ced87f244742f84cd18f0a44525fdcbfb042132ae2bf8d1a984b0eec1de935c9837008c1734c0988520fd2601cc4907760ef418b82e90cc634425fdd3690ef92fd6151821090df17544374bf3812613f421f41d583aa33649c68caa8e6344bc2f841d583aa341c63e8cab047a093c5fa41d59a0e1cc49b98c7d0ae208443bd883b17e61cc40ea8c7d1a0e15c4226910319e52fce686845903a91cc60ea83ef18fa32ac5f9937d1849075639881d518522fce655829118b631f414a8cca83ab4dcc63e8d070ae232ac9bb81d500de093c108877d0e8e1e146bd8d5522ce44d20ead37318fa341c2b88cab26ee0eec1de83bf17f608440ea823d046608d49a5801b0aae300c604828f07ee2fcc3e585d5107617d25fdd37318fa341c2b88cab26ee1df43c28bfb19cd1cc6673873126e631f468385711836093c9318d7a98371cc49b98c7d1a0e15c46558c1b042208f45fad34b17e9306e63e8d070ae232ac9bb877d0f0a2fee1fb841b19d9075663e8d070ae207546558211047a2fec9a58c1a8e6331f465583bd077e1cc402f823b0aae4e1463e8d070ae207546558bfb1a191cc69b98ce719560a4462d8c7d1a0e15c49bb8c0907ee1cc45f9829708ba306a398ccab0522316c63e8d070ae207549bb824f0e6233445fd829727053096655829118b631f461282971a5d4df622f8455270e34ba9b9cc7d00720104614845b19cd4ad6049843c9af731f40198d7b07ed341e0ea8d06a2cf300c2118d549af707546559377085210746bd4d2f99560a4462d8ce71a1a332c22f8295185107561de8cab077e43f412c81d5038e095c0af407d806a0fdc8b3807c9a37193c2e14c898e9244d2604c41b0852302262dc3bb077a0efc1449373050d1e569a3879510c52fee9c68bfb1912346c17f8c5a97f731f49c78bfb05fe312268fd37d07ed2fee9c693771a6a347c69792b5047a093c9a58bfaa56b4e4c02092b504214e4e1489361199a0a4c3688d18a56b106c95a53918f0a0fda9c7d38d060233629c6c3bb077a0efc6c1c2e905ce156400e823a9a3f0eec1de8d1f26ba360a9c5c09f051d4e2604880b6a70f1c041dd870b077a0efc14893850aae17ac11d801b050d4e161dd83bf05220a5c1448cca8e6300cc2118730a7070bfc637538187760efc9bfc5e901520a3a9bec7d126f71d2403f45db8bb610f289cd13904214de629080e7037d4dde1de83bf26eb168c035823aa6e7155c00d823aa5734ae40cd536781264d9a9b8c58d08054dbe0308414a6db02642ed843ea6d7024c05d53698f0a0fe29b3c77d0e9e02ea9b2c7990ee14d8e1dd83bf26a54d861dd83bf24e94d7e0ea81c702bd4d7633182e8a6b74a6c05d5359812202ea9abc74d0ef54d560ea81c702c14d4e04f8286a6a3165c20a534f8cb6048424c534da1de4c8a9a5c3bd077e4d2602f8232a68f187432153458e36490e0f39242a6871f0c433534180820fc4931d26304214cfe105820905a54a3e335928ea59700b48e092caa67b19dc33c90bea67707e40a2853d0dea138a99cc67f09da1a7a948c0e725214cde0a28160a66b1bd4381865488d707a406f846b0a6d201e06681ef0351200e06f880710061fcc40f846d0dc64c8a999c1f707a54cc6212917887e7014401a807f22ce0fca997c1850d861432996c0e901d600b2995c17702ea4aae04492aaa65348441e55327874a4602992c68d06814ade0f492b6a64707a429b53218d0a04f4194531fa07e1074819531d84963cd298dcdf7202a093c79253199046209442b88430d4e1bac31f520583ca05bc28892050a6517360f285cca62f39e41518f34a62b39a41518f24a62716cc5734e378326065471b53119e6241641518e74a61f053c2724f5f9e723d7c833530d8cfe1a8a092c129024a0772985c3bb02f20772984c29518f94c1e7938e6b052a3f2a96ac13d25a94c161c5923984d648e2981c5c304c51eee1b687bb07914836135838b0d6605cc906836d0f771ebc3dd5301813e4bfe2ef828aa5fb458c16252a3874e4a8a97dc1eb241948d63599234a4d30d14507515583ce45c438d91610f720f2a3d9c6b324d117360b686b30a220db43d9819c8b97172c2a685cc8ed707843ac876b22a94be68778104a56305e4958519d8e3207a48ce52f7827a1a140df87ab064d08b607a822d05ad4a9e9538104a5eb010c06b52f3893e1382975d2eb02fe0b9a978c05104394bbe25384b8a59b18d496652eba27a4bac17452ed8bce0a32975c66b0a1911ae23592e98fe62092973c3390d120bb2972c2dd22814b8e16e836aa5c3053c27152df828a138a96ec0df01ba2d7296dc4ad097d4b668e082d6a5a74b4c24f86fb0a194b5e1f683eb0a154b3607c82d6a4d309ac8b892cd06d946260e58141027e487c9349188a5ab1a1419352d3893e142c270844721d5143e22381830a1d4aa60b2808b21ce058a937c61b0ea61d643f7884d25511fc693787f0a5a305fc0ee52cf89ee138a964c6f50dee4b223d9c76b0f65) (ReplayFast.packedGroup 6 0x342598cf89503116c0064659823e3432006c00d18991196262934e801b119404b800d03b734a417f8c9a801b003432c809719360c2c0ed8d4288cb1964675809727d630d42b7803f07ee1f443b187c70ff200340eb81c908ca336c0ed816288cb017c08e82f505fe04cc5408c87184609542328015226d2a0617f8c97098a2a02654c11f023a349263bc35b02c5308e293852517cb19842564a738cc631ca32cd3e9012f025c25a8cea88cb30840c88c9e812f119462693eb007e106c2b783f70fa21d24640815d27ba025a266c715240911966268c810616338204bd13517f100366268cc327d60034659841b19ca15bc1fb87cb10761f443a887630f8e1fe43e98465197a34ec5f2851914e6308c65c84fd092e126c2a48659087e10e404b845d198e04cc0c684cd0c7a17ba611c465197a00346598ce527d6106c2b783f70f8e1f4c3fc87d10ea21144539cd3b184606442048cb9277232a49ac829518ed102627e938717e500362328cbd081233049f084b51992330c2b6865708b6308c22684591972331c2e9800c88cb102466085270a4a0fb48b48caf096229ca204c409196611946264409989a10246614d3b8a4e149408f811d197a4e5c657440999ca4fac20f856f07ee1f443b187c70e5a4f8429185270a4a34ec5da8bb7081214446a4c009026534ee9f585270a4a131465e83ed22d232bc17f8c769a5b04740994ce5808231da616c00107ed29ce1818cc888cb4fac20f85230a4e07240e885251986119465c8455184606940c88a7114ea29cc27593d288cb4fac20f8be50a4e07240e88cc308ca332461684b31846069465e8191098a29c2232c41f0d2e1192616c4551972149c2928cc309664fcc65e41db8df2072402f8255065634c41b0855905d20f64195870d03b64f9205ac70d03b60c5c188830b05fe02d46648d531a9234dc02f8255065634c42ac93e6816b0c2c05a84b5279902d617f830b0622353c05a8cb31a9634ec68e82550cc630b205ac1d7039202d40b14bb384e64c9a05ad3eb083e0bfc18884b3176602d46724c2d8e12076c02f93ec816b02d412a8cac9767149c0e481d11a5a34942628bb31a4611540d293ef18592ece293852527e102d625993eb083e148c2938525016a0cac65e8cc3098a4fd422a8cb909fa4f3c5d98bd2a7eb330c29381c903a2069461193ef832229c205ac663008a00f4292852905d60ba4011801d06c60dbc9f7845508a6112c2ab808f1a6203f46618ca91846331c0c880b4a7df12cc9f5841f0a4e14949f78cbd198632e49f9c4c527e313f45da53ef8cc60ba41b782eb003a1c340ed82d49a9f0bfc18583110e12076c6a18cc11a9e34a412a805f0cc64fb6195823305d20dbc3c453eb8a4e14a467891c319594fa60eb81c902c14f9e17493e586de0b529f1c01d05d54f862c6858b19e2149c294840ea7bf027c14553dd849e2fe25eac4c517a94cc602083f6986b107c20d8d64984f309c9dc8c34a1e307a48784d939b2613f46cf478f86c61e3a41bc425106e4cc266bc2a3052a335a9edc3f925834b0405d53d9898a2eea896c57122594f5e2b88210a7ab177c14644938e56124c3ba4c538c721232621cc530602310a9e9ca790a222f129e8c5230a4e14945ee93a797aa13a45e0526198264efc6b94bb38a4e149427593a68e6b303c9df8d708a5f037c0f49261020d003627e83e317e61fa439d87ff0ee6003424d452d87c64f2c090873488cb148c29385190a4a14a45d98bc517822eec23384650a5e14b428084ff0992131c8d253cf8a4e2eea9e6c15d1a754f2e27e8d7aa61f198c98753c9853a4d649608790880f01642c884069503196c24c4a7d89fa29f4540840114e51cd63ff8734a78f46b4353405580aa1caa9e2c7e30f214f0e2e987fd0ffe1f9c3e6843f00061e429e0c5d309fa10e29dfc5270a524e529dec11f026521be14e886ea777157c25653b98a4a14a49dbc0a90bd2112a9dac66305d9133626784cd08ce11948d253b38036035a072c0e301ca1caa9d8c5270a4a4e5a9d7c5270a4a14a420784110aae006c22553ad86de0eba5fdc04117f54eae12083f2a517039c94553a98c0e12329d3c4ef17694e960f2939b0a694e8e30386548f9313c440587c8a5fb039c31192fca7431c6c30d81e7273f47dc1e5539d8e3245ac9cdd1ed0c891d363a68732a733033c92753918e360f128fbd1f70f7d20de9c88836a72f0fb48b4539580c210428e8c72123a10e0e361818507054e4e2e98ced8aea33b2899c71f22654e3e1ae833ea57b4af42dd4dd580b2086a10cc31d043137166e28301060637026e2cdc5062e37529c3c54909354e163b18132a7071ae4284537d8ab208e29bbc28b0aae08da9b9d28304214da62319262a6c7056c0aa81dca61f0dbc1765263812634d28b3c58d0846014c2034d358ba610f2138c5d5053a09c2698c32b0471346635d86d49a2f163c9784ce78b1a108c2de4ccd8f061cba639c32b05d531be347930e8fd7024c2e987eb0879316601c80331b6d313e8ee83f8988f01042be83f8980731f46018c47189e0be417f8c58989f313c1888d1898ab058412d8162988f30a463e8ce71806311c3688c73189e0c5c69a4c47a2ce311c63782ff1a61311e2be804107f21f443bf8ccd189e311c14b8c54999b0bfc66682971a2d459e153936298e7))) (q (q (ReplayFast.packedGroup 6 0x388425e542f841608344ba942f1299519e33886a4a8cb04d41a0510f8a2205bc88754638bc60a22a30c90111fa15a2990c2152641517e200853725d2495aa2ec01f0825516e0f18397078d46f61a991bc947b15642af863686770e5c1c48a3c82970cf419d814b046d51660c0828aa8af0e5c5855455826a1392252c4a508821422a29c209041a0ceaa28c5e327bd513e2c985c4a89b164c2e14cb98c6232e2354c4f70d5142ce8598568a16b0d1485a474d806e1d32a25c74b0175432627084dd029a104a859c3ed07d21372710c20d07da19b42b4485184422142236c1b308d9244e48989150ad12436485890d0ad12cb61a680bc939f273c59a84e91659273e27784ed165121567bb841d1ed51e862d985b915351b86105820927dd1aa62508ab48d4b1aa437086a48f3f3884864842921650c9e07d81dc863307944e741b785ba1a0418c87a10f3e06dc19347a186321e7c3d087ad10aa0dac36f86a08f4b1a0405e82dd27f2214c0d883278f4a0c9a967c145259d51260a284f725e5503e38a940e833b0674298544781460a2a3f8c0e70d0b04f420086850fe11d363a680baa81b0dbc144515b8e2a14da7cdc023003a03ea7a5c14f06813a9ea0692669bc7088412f4d0d8e2a2baa39ccd0d1d4e1ce47cd419da2b606726e2cdc51bc51ce618183171e9510de21b8738a88b070428647f18fe211b23a1c7430e5d47fe1ca94028feb1c748ff87f4a8871c6429b4ea79a1a3ab269dcd3b1d4d42d61cb9402837706ec2364e1da16a38727b4c42908463da2a0cd41903b9510602083f88c7f1c6431f8536a87f049c0ee51bd872e46f2a14c591081514b6028852ca6af053c19f50cf8efe0842683cd070eed38b671690c3083a433a6eac5911ba942163d283289def3bdc17f90849c27049ca144dcf8072373c9c440b9807202e46e7d357042137166e28dcf05fe384aa1ec03d042150ee27d81fca87313d40fe53e7882603d41685179a85a01ac9f34d2f9a5e45e2a1bc349141950d6564834d15653d0603382389d4f3dec75383031e81509604e9424a86744fc1a054318e2a4fe2a17c185070950b60358236a83f019ca0f540d81e250326f1cdc51bc550ae1e3885f0d4d38767148e231c3950660e6941905a150a61b882ec896f127c25b542780be01741a053b380224ecaa09d41316020d1458a5425833e035aa11c25b0b9550861af85ca8fb744743c847878f0e1f6c89d541f866208e2a0ec0352215500e0f5940280fb014c03e54159526505454847e18fc214daa0dc0311bb550661ba80a524cd505e1ba828ca82b100454a541386920d4c57c541183d64fe2a07c1e527f1503604f82d0a8171004269540987420bb2a03c1eb09de500aa02c1d3023142e62118429217146f68de91470fe9500e38e92810fe950060fd83daa7ff008c06b53fd8b662c529fdc4e70a6d4fe627793c7a78e14da05ec6810d4d02e605e800301714fde0309186a7eb46b429b53f190ae211a9f7c0ed05a118fe41288430c7d4f8e9f18a9a840f024c10353ed8382073408c4081806a1f443a48080a7d7018420953e78c6a3b5295ed2bd07ed4f9623a8ed4a7c72a742d98a90a7bb002c05d53cf86564f8c6984ce585960a22177c5510a9a0cac698801d05dd14b60198ce4840f081c29648378ade20da965d33f25954bde28f92f6a233178488c42e38aca0b8a885c5752215350e0f38d42a79b00fc1fc53418afa4d023cac61d0f294e3e98b9062a313070c8c4523f8e3648fa922c1e7248943169a590c4a70f15d41f84cdb824e336a299c1e50a6532be0f48cae990714446414bf580722fd204bc56f012d44ce1dd9132a6f300ec1fc533b876e4de2998c1e724f1480e0f49202a29b0edc8a653278afa4cc2137c29d04dd481612c9204a63b1c9c1ed42278296089a896c0332259345e1248d16a603050c9c74c5980823162958c4f9267521861d292b08f9f0f7c3e74205840a21823fac71d0fe94be61559300a1cb14948724c098ade3022137c0910baa09ba970c42707ed4b469338286a4931a3c97052058b0246d28b4c5930b2a1c3a193c681064d0e0e1398382a2c7027c04d8788a26f14d4974846ca11707b40b0466f8e061bf433791b2a103156c2a985c29dff16e42d988e69ddf01a42084ed78396070c0d24ed58b36104a769c06503b9089e113833e9b4b4c6c6a9c251263911a606f84689a9f353c76a82f91d55353e18882fb1e8d350e1e1916310c534ee69d830105fe3bba69dced3062e4202686cd0d21160c5c76b4d0d86020bfc77f4ce5848244e403d4cdb83a2073c664d28f05d9331e29480ef03b9330e10483e90b464562299c5110a6529f62758a7c8a2f145c3fec8170ff9330630d80df0f821efc3ac87b7108649240834cbd875245b265cc62d0ad132be06e92f922d521b638e886c8e53037c30d846c83fb07f4394853c8be3498c2e9846318a617c264fc09f0519326e37b86fd0da5321e0fa886b255614949684c8382de0672540c1e5033506760f2819c94fb1c5498640b5862e0c0c641409788364732006d3eb0392074404b800d09662a0405a8c391b2e06946268da50322149c2928529089a29f46c540b5989a025c0068c8707de4fa405a8c9e990f4fac20f8a81190e131429381c903a2326c0d28a709937131429185270a4a2ed42888bb6990f) (ReplayFast.packedGroup 6 0x541673c82951fb153869f8869ea5c300c4970520d83d64832a64c57d29c1525e2f694c8a85b1c4ca4b52578c46495a672c5e319c92fd62bb8bf4a4531ae491446a98d0e1aa29abc68f26ad4b5e2d1942c89270f9424952d3a5ae4b4a805d0152012106c80551f7a3ee510a7d7cfaf047e3cd2790cf212a0a0d3c1ab8b68a2f316748bc54cfa8e2533a7dad0a91eae090c7da550596ee0d2c5ca54d58c925352a81c5b50b7254065e18bbf0a2229da7e0c2431f453c367e0824d048e3c327e0cf8f047e3f0286dc59b0ad1425e123824d1e1d3a367db90ab04863d62152c2a51d193d9e7b38e9b212e0a5473d4f1d84863ec2730c5930b06171a72fce5f05460a7478e4e5f9cc20a5c7224e4384a61e2c3de42a5a1b60a9472182971cbd0a9615182a4a9ff05440ee54fd8e3a2b2a7d5cf3120ae090c7d554fb8a222e3aa6fc05f29bd14360e5850c902f205c3e554f9814e141c0c354f780b2087a72bce790486395a732d0251e4e090c7d24b839cca2e0aa75d4eb06960d5c5be54f581da04627f8c59d04693c8655f8ad5069a2ab2427c84f29713c167828df69e372a3c54e834d15193a6e7b38297212d0a9614e82a51e3539967328f21053a39325c1cff11d360a547c84a5d94ba2e0aa79c1f505c70b8c0b054f1958e28d41cc8a98a9df2afc5488399146553b64279214a9d72e9c1a78b6aa9d32b1c558834d15d1539e0f581e5146136f680a9009085237da6dccdb9083636f2427c84f2969176e04c85daa9cb38f474f81911e65538e10582b0a1ab439c8db4f1186ae0d3c57c4de58496379270cc2971f8d37ae2bd90669baf15c486a4dd19e22379c6f08dd1048e375a6f3cde7049a08fc6f54de79bce3862788cf0504a209141258f109e0b3ee478282491eb53ee612782411f7153862ba856f1f31430e2b885770afa430aa6fc59d046d379e1218de6a2ef45dc2bd857d206d537614b8eb6a9b73f5414b90589e0f475c7028f071ba5475ea6d91d71e05536e12782411f5d3ef6702824d1ba53c1e12782431bc937a67838e1b1bb2090c6f44f079f7a3d8c1248f069f7b09041278fbca9b3381c6f6cdd3052e37b281dd03b205e107470054d7a07638042119056a9ab164c8e254d39fb240941498f34a63f4c7c7028dfd083637ea98fd31f084610a481554d1828a1392a1ad43515d5533e56a8ad109d62b32a38d47109da13bc56e4e65852e39928abc5d31fa111ee23d9156810302041fa4ccd823e33327dfc05300a23efa7d4c05300a23ea2a66c2a32441532e01e8dc6a99315d40b44b83970629a2a63d009201610746fb54c5a06a410420e8e06a42f485ca61d4c3207e106481954c3883e10948155217a07640bc20d90569c473f6c90b4e1d9c3a388ca60ce05084e40ca86cd0d91e69388e2158e231bf543667ec829720c53f367e682971e513f3e79582971f9d3f6e86c8fdb05263cdaa5fc29921b63f6a90bcfcb204e0a5c79351f78e324e6a7f2c71b23ee485a5c1cb8307262c427b2c1e329413a367468fe5052a3d92a57c717295e0f2aa5ed4430b664e6aa5dc5b30c892a060b785111501373e73a90571e623f542b88dce9377232c28889baa9731c6c1e554b79cf21a6473e54b58e36190a8f6d1ed0c8152ce94091449d2b107474a432986521e6416151f18e3247c2a2cc1eb0e3a14dc8a392fa94bb516452e838b148952c64279214a8b30e641c68b049b9f0a546e753f586fe51648c744d18cfe1342060c27501820aca859c6a909ee42ca3f0c71509d64fd453e470b8e161c242f1828f0fc2028c0ee54af90be1a92a56c20b055d52ae89f8c6e8f53016410e47998f321ea2a54c85f2619529e76e906905fe3d42a52c1eb0a6d183e3078568a91f099c12f80870475472e3858709291e472c11d54a38752184c34153c78e2a19fc27593c6a86f19fca4f5269a4d250dc50b526986a649a2a50c681069a50aaa14c0592851527e0f49430a8231c5ca08549d83c65272a36c64928d944e689c807ea93b0e5ca15543fa27e12e291bc6fd0dee48da84fc41b1a75426e84f90a90836426a5c0c391170142263858709024650fa77dcefb1f260bfc844549ba6761f021b4c36d06d21b9c17b869e8fc30294a4644318fc210c2a4cc5b30e71519e2ae85630c6d3abe75783031e992e16a33873894d7198c1754a5f94be2e141c88a6aa92f1c5438b8ba4a92b14445d14ed986023b62a15c7172855524e075806ca9231bf415383812919523e03390c09def3bdc7c7548d8bc60a3aa45c5812899522601182ec97bf14445ef54058b36103a171c1c32809089e11382e2a90f0acc15c83a3051d51a63319468a907082c1595481a9065204a4384eb131d520ea4189c4a90f13bca40548586a62dda5a9c4ef09d62d4a541c4e91505520e4da84e9133952064d784ed132951fe27784eb171951f62748ba096f319fc5bc546d8afe5132866c6791935297e1cb838914bd430638586fd0e121bdca364e2b8b6638ac866841d218151ee04e809b03b9011e02380d6a8331c2c38482cb059a5062891c70b0e12518ca239122a8f3004400980faa8ef049c1b882e689a7019420941bb8cfe10040dd84d2a8eb178c145547385ba4b52a38cae909d22b7aa37c0a503b951b68cb823a97b351b45ec84e9178d51b627784eb1771443e275813d221d51ae1768340a8d3)) (q (ReplayFast.packedGroup 6 0x1c5427585331046207c41088570f5a1d9c8a0819b05ea4c36181930caba72a3c1a98a9ca61707b49854edb88de1182758c1f70e4e0d6c1ed4ea18902378217ec2fd06263b6a17ed5d31d620bf475055d385f60c547a755d1a6fe11828bfc4ef06a6500a1d1c3a322fd573e19f936f8b3e1a3c9b755cd86b646c20d8c6810361572e7b388d2886313bc2dc8430ab9313dc55a55c78bce0ddc1474eeb9bde3baa193d47b064d532637a83da8bbb17742ef920ea1874bb41e7870e9edb3d2c09591109ed7430ca648f6d0ad63daa68cc7231a31571601d83f6ab870aa497f55b18abe56c295ec56f0b1e4af2ae0c9df069a276aadfcac7069a2ac2879c2b9013e0ac22edc609056108162ed90f30409470e96b875723d2446c8e155bda27e446aaddc0ed05ad4ba606f84e923e64ba46aa55b983ca144429a42ab8bbe0aac64f515b83d2456aadbc607297f1c7c8e4517b870e52fc8bd486590ca3cdc14f8e7a9e971a3c7a54f6fa00a0bfc7664eeb9dd63dbaadad0671cfa0a747ee55b383ee54a23d2c5b30f4956c613b90caab5f1c8429e556588de37823ecd5650fb156b62ac85510b8556ae11c90fd00c61e2283bc46f08253b9639691669d9f0c0418983171d9d3b6e76d82ff062241da76dcee505f23b6aad4c22105ad48469088102aa930d7c99954aba956446a90ec1f724394a4e1d483d8a51b149c94941b38ab215442e4417f87524a32084c17f094e142a081c10303660422409c7130f7a1efc42b88432a921a9a3d2c4ef0e321e92282c53510261412887c715221d569e12282490d4d0f5639383d4ab4b1aec34155a387524ccaad0cde12491567e1818f38ab3b1854162463381da4fbc3c481dd0c663d028f6d1ed22d551be14380a328dd566e1ab9144ab3308fc1208df69bcb37947d1539b8c3a1c649cd8d54a53f1c6494f8d54a4bf078492f55978b6a094aacac70329be0cfaac9c20b056d41f62ae85550b853bae6f7907d05fe3baaac8c55d0aaa1712ac7c5570a9e170aa99c20b2a65563692492d726ad3fae95681a29d2746cc32a4e5f9cbe3fac7b682951d25562e23793f6ab1300dc0c780baa7f315dc3988bf4a10b163c2dd4cdb85524d82429c143077a1c3c1a0837d19b51fc631187f0836313bc38a85b9069e085405e93f910a606c48425509aa1238c40c98e6aa507149c29490c88937195c24d4ce78ae2093c896928319cd341e6838210a24b0d7c89255878e4e19528a3cd55228e52e2ac2c3bf0c661c3a864c597081d060e0c190c8ab07205c28a55818e5a100aabfc2590b9555f60fd83d2aaf716042e155798b2e4dba864c17f005912ae2558687219155de22285088d7b1af435f8568aaeb15e49bc55738b2a1a1c2b440038a421474001557183221fa4ab7c8190a293cfeab38f3f2ad5000e3eb872d0fce1f1c21d800307ed558e290851d2ac555b6ab58d008ffb147428f86572ad61ff424a556b8a3a146c28955698a3a147c32b879123ba1252ab3c5210a3a174c21c53718a42147c9b85565901a13c2ab1c093087555868ee8fe6a1bb06447f387fd0a293fa60c885149fcf147428f811f092d3da621d8f3f8fa620523fac053080910fe2e9843e8c0b07ac3fa45fd8bfa18126f0c06b1bc13b4686e823a9bdf3cfc18b83011da137767f38fe9084637ba42acddd1ed221526f0c5a3082537766f08ddb08363772aafc68b09c54bb61bb92ec9e7f3a941818f3eaabb18ac88480f181e20b4aaadc5570a9e1722aacd28f05d119a620c8dfc8cbf19a4332870e89cb1a1c387866909c903c6078828c89a7461c2cb84d300d6442232ec65f0cba1c3aaabc257236952a60f3871729520f2a252c6bd0949555635d8384aaa7079c1c583c8a3c7039c8f155518c460854431554f8afe170aa59c71b0c1f07aca5946018c02183aaa6c61b0c85552e0f39329020d355638c932294fb1c541a98d5514f91a7e38993231046209442b88430d3e55263758644a983187406e92a49c0353047009057085240baa60d4c1085610946fd4fc19f823ebe7d7824d048e3c0aaa3c15d242d551620794052a87167c3875541a2d2170aa92d5250b9554fe2cc825c83e707cc0d2553d8f260692a9dc1cd243d54e620e9036aa6f4b0c16b86352809547e98f88e0962f2c2c5908b1f152227d4a8f8b16aa6b4cfc01691c100be0b5aa99c20905b154c600b801f011d53b60f394ecaa5f0fac1f3846097cb13045f284b8aa5b079c1e4551b8b661874a8d9338aa57079c38d8cc1079152ee38994baaa4f186c38985b30c8a211c42688052a4d54a60a1815ea60708242ae85552605549e3db81baa457079c91580feaa4b09742cc85c2a8bb1574a2e540b8cfe13b4a05552391fa240401651d189f64742a90c55909a5547e2da93a09f8340547e08f24a9c35384322551d8b661c4c5c2951ba7e21912a8cc061011d545e1d49276a97b1bf43798654a8671c4ca5e414f829e492488892d728654a069c582b08f771c5c0f5914509de4a020dcc143068106be1c5826b0e3618740d782c5036606e43dd41af8f2e45843d787b906da06bc90a5515a5164a443db879aaa2716fc2e09158aa234bf497d550f801a342a91ec71b247a0f12a86c5970b8d542e12b85caa74b1c649d255098322065475e5209a41239e286dc3e921b52ae655c8a33071a2afaa83c2cb29bd) (ReplayFast.packedGroup 6 0x255a439c565005615841d093f510e60f4a31bc1f52bba253c2b2802b004e15842ad89911d3622e428891bd03f606743918cbd12020a2c1cd819b12a6120c1d093f52302340c24583d305d60cbc195863710a53a6e1f383ed097e19c44b88a7d83d629f2430c94f0056008401380191172248c4a9835323fe2184a9148f987d20fac47c4e2587660edc48d45338e4650020ccc7150a6620843b381e50a2205bc26683070331359e38f86bb252d32be20d8ebe989f181c2304bfb9f923c9414b90168c4313ec3104b2d83d24a7a4d2cfc91e4a0a54734498b83d247624c1c5530ab6172492985c292ff1874a194977811a46da4b9c62328bd213627b884c885b22844d480dd08591e7e1f383e907d61e7a444c0df01ba2222418c6231061253e273884d129d25c68b7819c92db06740fb81fb126a159401588ef237e25b44a5814306b60ce4a0483d292db0d1c990494fa902139c4a1c1f92b5d24fe9a08f24927b0354483491f8396058a47cc0ef08f9237e38d8644916b186c30e8889934a576c497487386b60baa42cd2b92a5921361f483ed24dd1ea63d48f309007536c79847a99faa0a5473a476f83a21c3a398c0410afa313c9e546438f02040204ac7e324c5015604a8054893b147c28e849c8c7f15f45fd421d85d60c7410e462187ce0fb425c461fa2261422268d14f026d11a62bb8731042110de30e861b135210b6aed8934837744ac1fb41018b221ea2039c1e90e3a14dc41290ed1046215caed860b00e601dc38f91c90b4e2cb44d4952f01be02b4080407780e607a438e8537104a43b403b8101015a06ea1eec71f0ca906ee1f3860b07d6118203bc62b2bb6036406f95a9127d01ce30581e90e3a14dc411885700e6267438f91c90b4e2cb4281893c80e7182caed81e90e3a14dc411885700ee01cc38f95dd2392169c31f85030e3a0f741f483ed129624fc43989430c8606eca688940837707a429b881f0fde208c42b88050fbe10040dd940b2672134409c8469085a187c3108579092210da321c67b06a6504231fc60b0e3e47242d395db0e3a0fa41f68b2d1352200c4da81452bf9140e2b2802b06ba088496391b104e60bb227cc0ad08db17b474d4467816649e20cec1fb123e13e44b8862308da25fc23388b503ca25b40ce848b2bbe260a27cc4830339119e0ce8467033a13e48c1894e89f307ec48f80e70c4611b44bf819d091658144c185ed0c261c6447c826b255e0b12236c489033b07ec48f83b7111203740ce898308da02b4aee89770a3a140c4bf863f116a07840b7847f020a4a9c4b8896d0ea613e43f795e28c7f140c8e8897e8a0757744bb846d015a07ec0ce8983123e222406e80270ac207a465781050a221d4c45a916101aa45c414588f904d6140a236c46d12fe06744c1847f12da549c4b84503a546253a236c88903d207ec48f819d13061874a9785ed08da47c20cec6070e3e2224aee952f090e25dc056897f090207a44b8896d2bca140c45a816f0a2206741c386d90d760e444a74503815a22240fd891f004e158406a828b11f24a8caeb826b129d13e609a84f888db57944b64467890625c20fdc46d1316119caee916d0742009c2b08cbd051a483c38480ed24ce1c8ca0081fb077e00ac2ad818703ba48eca0f4467abc211b445a88df12fe190caed8971131625b40b7851103ca17b429083e707d20fb4af28531103e2094415884310b2181c4c1861b0e3218fc4268e25217a359c85b850308ce1004417876f12e619eca2a4e258a220fa4214841b011a389242cc51103ca5794298881f102217b41f383e907d642ec863885908361ba4869863f0c9e260a46fc4891315190e4c584890c8623e423688b512fe0794a9795dd015a25dc288816f12da57941cd819c909b260c46f85b70c89190e4c583e707d6033c230446d93165814309898b22de0fa41f6960718de25ccaed897101da009c321884d2306499c110846d11bd2136245898a8c8758144c5446d9306186c2f6848912fe1c64321896d109a16dcaf284010f6e11b431f5607931603b41df8021004e15840669183051a499c92782d4ac0b0f9c1f580cd08c1580e06b8f66a3231c4c06f861b0b6a4642b00c333047153260fb835b0286532419e55ff8e060b4aafec4f709bd13e61f483ed09f2137a8efd1df190557ee39191baa2e70e8493b498b931645bc8b955f9abf2271438c89c8abf31c4c38a89c0abef083c42a55f581aa0ae2af9cf672a4557c60f883ab07a545ce4c58027003245cca8b80d6abdf1d640835173aa5e45cc36895ed87ce0fb425f55eb9cfa399c1808e3ca2e754bc30395db22e61232af4c723247549be0a284de931749bc243897f1112181c4b6871f2bca0f9c1f691c9131612e425f85a70e2a456c27b8671104625cc42b9338abcf19c425f55e589de262aaefc98b286713bca19526fa4de01bc1f383e912da420498f552783f20fa4390853d2562139c4b99527131549be4c1888924de1c64aef897ea4df22249378982abc747cc4b9526fabb625c406f95df12fe07a408390ed104a3554937896cabbf576c4b8861b01be577c083875912da2134a5d898aabc357744bb55df83c2474445a55dd87d60fb49c155db8c6a576a401c40124a213a440155db87d20fac07c847cabb309acaebd2b72bab497494546dd81f21b720cdc16d03ca)))) (q (q (q (ReplayFast.packedGroup 6 0x21c410788f107523b3a438c20d1e452186106820b07420dfa2a9c1850aa5213638b954a90670eb48d5482b85be0e12402c71501791fae4f589e509d6279a3dac59904b246623d8c4d525851eae961879fa6de435a3a1c62b2b291cde1d381a68d87163c2b882430b791a8e2be856f1e69188601f86208c6f3b2c79b82ff2005188639b83f68c1f011404745b1a1c240a22b2c5d528391586a848ec68ab707940f181e11425154e106820b0d860e12298c1d302c5140e38d939e8447088ca4944cd998252e2242c1e924f5119e743841b1d0510de3fc8658885b1c7430743ed86f20bb21f4c2a725d90f9e23e848c83f702cc1358e5c836356646f2419d903a497443141998dfa1b5a03bc4291fd901ce01a8d1e80571aec1d291a6804f1d0c03f402183da068a00cc0192bba26f44a788b5138a00840fd819d126a07dc01388a1197a45bc48a887311a225940f2816f0a220e6c359826b0f6a14c2013c021033a1c8c0fb801903f624d445a89c5129e009c929929313922cb448a4027803200840fd893501ba22d44e281e9133a21344da88ef12da01e4af787aa8043006445a89c5133a253c2b285530ac2156c38e94a5104a43b403b891300562284013871f0c12008447785c900f2472440e8934804f006401588a100ee253c45a89c5133a1c74a528825108643b40f5884d136a2724840843725d252d4322842d0b62041c08287eb00de108c3cf4021803200ac450894f116a271438e94a510561f0c97d83870ac2154c2b2855b00ee244c41290ed004e18240398935266202b415a828f00420e5c468402b8ac2154c2b280190ab601dc489894f116a27144ce871d294a208c40281eb109a26d41f383e9033223bc046802b263e24d42e18973090a26a20ccc019116a271438e894f294a20ac3e181eb06a20f2a015d5db0a0600aa03bc94f003222d44e2871d294a20ac3e181eb072a0f22015c9a924a2252a00cc1b1109a00643108199129e00ac449915b10561f0c0f4882521da0fb4acd88e306ba050c18e846703da057c037835323fe2074a5c8907124a01dc4d84467909a00643108199129e00ac449915b036207a441290ed07da57744d588a911810fb60fd819d124a0d6cad195f1120e119c460402b836200643108199109a07d4015835d011a54a2015c98f11c600ac1f5c3570f7500ae0fa8565005607ec0ce8cbd299221cc17641b1803218840cc884d131e250434083eb099a18dc1f6808d11c616e40d8834f124a50440fd43ed803218840cc884d1282263c1f584cd07da18de4cf894f112607a48fd915a87d700644268941131e18840cc83eb099b576c49281b111c61334af4819c899b0d343dd43eb80de0064426898f0c4206644a783e707d60fb4449848d00f2181c471846124a6067485a834923fe24f446043ed909a0064340898f2bba26ac310819907ce0fa424589b1210216cc715851106922304a088970878f16e41a7949e8333006442689ae80430e9c6b34019878e1c7c0cc8637116a15942a985610ab60064486860907da0674a9780ad00420e1c1c486d90d76257a1f6c1f702fd008644d8889033a1c5c9214019916a06644ca83c70c6e226c01083e700320fa41f6819d1306494c04795f711c90fb64a78353295219c4af643c7916a06644ca88b503322704afc863707ce0fb424695db125e579ca8d41998e2a18dc45a95dd129e009c1f3801907d6066414883c703d24c8c41290ed1d36035c2308607091a576c35180b324f2249c28884cc8d47253c4668b2d115913360f4894f016646f41cd927903f6133449343c78c6e577444b81990522253c1e388790a22066c8de888503f606740fb8872878f18dc0cc829100420f9c2ad83ed03da22c425c81fb033a260c43995f1075622141ad835f02ba0e3c11d8de910f9066638a86372bba253c1f383eb078e225c440861308c202b406a887903ca05bc28884cd10e2066418a87e0878f253c38a86a32646209442183e707d61ec41e384608f6317b43098607122216cc32043c783d218dc01380190f62035c30983c68f6357b433887e111620d0caf8819c878f009c00c80d703d2253c38a932310561f0c1e383432b460d4c0ce43c78e2a1f8433886db070e0ea41e3819c8d4718dcaee894f0056008401383e700320fac446899103d21a8ca91861308c202b406a88b9099a0e1c36d867103321f82351c94f22b6209487681e907ce0fac351892324f22cb40568c4f13311a8e4a7915b10561f0c38a82bb03f6554c97d839910c118de45a8637132a18dc45a88330f621a8a45ac72123cd1ec61a9867f129e2324a4e85b309162702351c8330c6e07d433f95dd0aca00ac2a985610ab607ec0ce8723197a260c8f3890d10e623244dc892f07360bb44af816f0d6609ac1b687b110ae22d44a783e707d21a8c5c28671213e37ba45ac34328011a8e4a786a3170a57e42dc925311c920ce31b83e707da57b425c867109f626544b8867f129e1c5c1a986a310b6210c24589c1116a52ea31bc637106622c64a78715294a20ac3e181eb06a60f2a454c511237920ce0fa95dd03f6067465e887322de389438a867f0a3e240446288a9116222b40b986b3071e09ac1b687af1066185431188f91179240638a894f03ca24040cd892712e6120c4d0419b872214440cd490183ca253c48d89730906) (ReplayFast.packedGroup 6 0x264649981a4931f02a42f4828a931b05e439b49838426465c2cc950e92e703dc016497182f623c2282c16f03ca14124b6c1e923b51a1e26e92490d0e0baa4b2ca4b14aa29943f88a6682cf13dc0b34963a95637849ab495f8ad221a42e141c389ea14f40e192f292af0eb40d547878f0e04024a9c03100fd18062cd9542895312a4331812c80330064300494f80324b624a5c0192b611af600c86bc92830064ab9493d80323a4a0c1c019030524de00c8fea926b0064a9a493380324ab2498c0192a2517f600c85fc925f006486a492b803232e2493c019190d19be00c866e924b006499e492380324aaa490c0192655247600c92ca923700649964919803242fa48bc0192311245600c92a8922700648d949118032432a486c01922b1241e00c90e89203006487348ef803243aa016c019005915a600c856891c716cc99c48dfab3e3c8a44bc2091e0e3f0411e80cb036e082c0ae88b51f56225c78b8f03042a237c1b083a1075224dc13588f291bf08341048f4b0709225e104820d112e23567d082ff1d65225e1068243112e22c617f9000912f3a7c1218ec89127032c44283ad115d0e161c2899b132613ac4c64385870a13bc27489b2870b270c27689ac829706dc15d820d0412157410583390296072c37d8384911339641218e868edf073c3b745c78aa2171a111c1e707950216042822290fb187446f43c78d020f1a439c3a524810bf61c382fc8957156425548718d721b4a431c1eb228d0c861908de6905f01bc6d2459da83216721bfc09f06fd089e2b38226905713a43f8480782fa20aa3d9c71d294917be1ad95b28bc7079ca5c43e9813e0fa22edc019057606dc8e045c78ab251a22cec5e322450dfea489450844f1a24113436789d225ca191c3b525ed0c861258fb8848b16748e541b183623c0c79282451ba50af610582b78c0e3d9a0b9c5750bdd032e0db820b0bb60adc94a80cb056e176c15e81b7076e083410488890c0e21f4477929d0a3a05cc191887f01ba07a446a80ad06ce240c31192b7254e1d4c09a91610f5a0d044319141064223ca1b3c48101950c8e24580cb856e176c15e832306ce032c1bf85c711ee23cc3d9890b25f61ee43d6880702f64b9448447b389120c8a2e3c5db0646238c15e437f86460af4066837f041a082415e8f3d12190dfe19182bd01960dfc2ed8555041215742e388d286cf45b4191c2bd22de0c8a1b2c1730f650c8e10588710bb624041bf82b7036e0edc1068209041621fc48788f701ba18740f3871b242a3f2c7d28ce30f720d941b3873d064620bc09a88b111e50dfe15b85db036e082c94a42b78bb60834105837f036e241c441887311ea0adc4b08897129a224c38d80ad24890ade106820b06fe0ada483c2bd041a082c1bf80cd120e49f447a4907857a033444985db857a176c06681aa91ab06ac15e45db91aa0e242ed487d8e3e0af4444860722a624222edc89711aa21f42ed838f11ed23be15e8889090e242a46ac20d04160dfc43e82b7856e23d43038e22918b39741498e3c856f0af40c4820d04160dfc30488ef056d21f615e916f10f9225e8b782bc90fb21f4106820b06fe06dc44b838910f9225e441896103ce18741ca88f511aa52e41a9896290fb0af4106820b06fe25341c7887d11ed121638c8484857b22d415e438b8e2e270a15fc94d02da22ca15ec2bd0c26538c15ec38b041a082c1bf81b70412225c47a88a5121605b40f288c512023e941b382bf057a0b7447988f924ee23da462c20d04160dfc46248f98a3606dc1db820d04121c7497d87c10f7206fc47c882e912f0834105837f118a225a1c5d277120e0e2a486c35d06710e2e106820b06fe21cc1c588f6920f0a44106820b06fe2314483438b87163f2a483c20b1f9523563df88430f821d640db820b296a23549984905a5f654b444c43258f7245843e083b701ba079c4318325037d24061068ff48b8f171c73248f98cf65192478c1ed034d23be06a88ae91cb00ec9ac48e3819a224a46ac5ed015a0ada468c20d04125732466c2411bf1223616e8ffe8d0b02b444641b7836e082410593ef0d0923267868fb4918b231447a839b115d23161c78391114923061048f06917b0a44012820b002e580a450c0d529051a160db88a10d0a22f4246432386ce0c8419191a4917b08241059148917355541d748b18cf60d02456c0df2a9522ae7dd90af04863d72266c1e70e361332454c5b31fc90e2e1c588a5071a23d21c5c38b073222ba450c0f90c6a54ca2b1c56312091a160db933f0416082416881c51141158e2b385550ac6157448188f30d0a5182450c6f723c9226e17f8196912f082c449845d1c45224e1059306911b17b4a41488981aa182cac94885841a082c1d2837e90fb0354a5641b790fa22d44958921036e24748bf8932910302b4a41487d836e2474106820b070e0dfc1c489188197032ca5648798752176e10585da90e7082c438c613056106de1068209036e573448b41b790e621c44308919041a082c49981b705ba0d2483890691fbe3cec36883a920de0a5c47841b783ee218448c820d06860d7c46a82dd036e24c40bf88f1041e3c8a0dbc861123224cc16e88d510e621c410686390b6a56440db9075041e0ea4478487390c224641c8916f115521c639181f707b6218448c820d06b60d7c48b88d505ba)) (q (ReplayFast.packedGroup 6 0xe1c0db82c70c3a1c6c192888b116e266ca76952d248a3f94058819106a616bc3de91550bea1e8c42090cf06350c960db861d01960e1c192889f115221da192c71b036e032c1c3952d0f821efc3ac8843103a21f4215945923ce09b2163c0cb070e271c4cb917f116a09b215fc98712d216cc4c042bd81960e1c95d898712d2260444385b309de1a7a136c1b71132270c4df899312f616cc30e899e83ff07b448f921e83f707a408241bf8e321912098cfa11e060c047d940579fba3c5c1808fc6802f07a406e87190c3a1fdc3f792870f3a1d6c40f884522e20b1c08381051aaa4d1c3228051005e17542b5842b04924952007c017001e14ac6294017836e04c406e800f00ae0aec31c946701960e1c00b83b907560ea41d08723118e22ec45288af0a460d9413588c32a2a45c435c84350f361c3c0fe85090f6e135c45f91f3116d005e0db813101ba003c02b861d01960e1c1058017117625bc1d694ed268a13e44814025836e037430e80cb070e082c4bd88c729da4d141d685ed015a3d9c48540178262003c02b80cb070e005c459952b116d005e0db80dd001e187406583870052007c012820b002e0eb43f694ed268a54ac2f680ad2be504c602b89af10ed015e02b88b51131015e0078057037e04c40ff81b701ba187400f855d03f6104c136890b03fa139c46892b10ac509b60f081b701ba02cc92f927912ba25543a987ef23e650e44ac41ff836e23dc92f894c83f707840db80dd03f604143a9916122e206dc0ff826b12a107fe014801f004a005ca9141fb8052007c01280170166548a098c1b701ba032c1c38029003e009400b871b133a04c448141bf81960ea4007812f116a25ea097c1b701ba18740658387025d065e7668eb906023a7a0b8d591112d04bea7686852689015e442800f00ae032c1c38029003e009400b812f12060e8447b8131aa56548a097c00f00ae07840db80b324f21d543b380250312005c06b80cb070e0834105955502d6226a02bc18901960e1c0db80250416005c1d283a101ae21fc443846d247d003e45a88cb00ae04bc0078131110a2572098c893026221e4442894c8263032c1c381b70e3a4aec97d92450a221f0405687b7110a25544ad92910e3e182435c8871086a11842598508801f06dc09780dd00ae003c45a80cb070e05c40df81e9026222ec459945925f61f043ac87b7020e495c21088b6826307a40658387036e04c40cb80b324f243b43df92fb129a1aeca17413181960e1c2888131257623da0dfc1b701ba032c1c3890b118e25ec1c5899c82e3015c45a80cb02e20e844ae4171804a003c00b80d7025e015c46580cb02e20e84457417183d21c9c0db8171032e02cc93c87530fde21844aa895b25221ae421a85090c0e21c42598460832f23d42a9890882e3032c09883a111e904c60f480cb070e06dc05991df24f104be02b800f116a032c43b88991106154c44a85110742032c1c392bb110d015e00788cb116a032c1c381b7076e05c402b8877111e22640f2816d10f21484073888728b24bec95d87c10a221edc0df88952522495c26486b9086a07ea02bc171119621e415e81e90a3606dc06e817106c6003c46580cb070e0edc0ff8609064a0afc459887512de520c0568105254e575c3a9875504da45843f7876723c64a440cb8c8300ae04c40978732864b06dc06583870e3a220492242bd82e2003c46588b501960e1c4d188c710f225ec30482bd0716241215ec209041a06dc0f082bd128a3d2c20042bd836e03740658387068a0f0c3e08759110204120b8c171001e22d40658387036e21dc447889910fe07940b6826b2a2a4a2c21a879b0f2e209c3db933b0f5e495c93886df0d561acc29b8895099207ee284849f112105c600788b5036e05c44d1890b118e09ac0f080b32516497493c4171804a003c00b80d7119605c40db820b117607ec481417181960d8c1d78025002e035c0db82bd02e21e6c8f1925311a6085446888f282e307a43ac918511fa01e492988d2801f032c1d588cb116a032c1c381b7001e223c44c888725f61f043db9291086a026606581b7074e0eb4914888310fe483444a400f819606dc3f6800f13460e9c1d6895d121609aca8a928b086a1e5c91487af260a26da007c1b701960e1c105871d248a02b400783ad056e240a007c1b701960e1c38e924525f61f043ac881d005e1ee48b087b7257651640c486232522495c94591e30126003c27f89610131003e210805307c6032c1c392fb0f861c740f4851b036e03741db81ff10ce131c89d87dd0fae003c3f3936d02e223e4192893a8fdb032c1c381b712de0e9c1d6894d11ee09aca8a928b086a1e5c91487af247225d204cc02f015a06dc104820b2522495c94591e301324db43f6873f0ea2040405d91d70c9e3d9a200c9ad0f821edc92b840113252586948925725165544210936d19121fb2465c8b51362232c4d389bf01960e1c0db83ab074e0eb44c08961121e4bec13592fc936306dc44e88b5137e269c065838713622604a2c92fb0f821d643db881d24ae10844cb49b1819606dc1d483a1121e258405995d88e671ccc3f3936c913738f444d8e668e4b1c948f349afa3a222624d5c0cb070e06dc443897506ca25324d4c90102c126860348ed2933f0d4c0f38502933b02cc92149998a1e00b24cac1ef019a) (ReplayFast.packedGroup 6 0x1ee03d80550b5e00341a18cff0ce212c4656857d07e21f443b187c70e5a01041ef82010a461464292913b080e4eac5f18beb1826087408f84cf0312062c0c680e50eda215c352879680f701540068d0b250632d403d8d7702ba074203dc3ef09ce01ea0e8d3ab181501ee25c93b1043501560068d0b2506074402a8ceb083233c202ac1d119d600346858cff02ba4a0c02a8cb5083a2fc202ac5af03b633fc258800d1a164a0c0ae80410afa51043e88763063e01ec02a431f843a107463193bd1ae508765f593bd182501ee1208bf880ab15f4a2087c7008208041a1807b0436107402a82ff17d5086e63182ff1a4101ee2be804128821f443bf8211073608743e688190e921f1c3fc87d30f0208041a182db0da2126402a8c631ae6302c6c0865909fa014403d82972782151c28995d7043501563fc878107c610740808beb1826047c0c5818d09fa125c02a8322843b300420e8d4c83b707442d7800d1a161494294821d063e4ebc0ed8d651b2e35dc611841d0046305c225825b2ab5076e9d785af0962076c6b9431f9b1612c46c3421d83a20034685848f09724a0c0ae821d1aba35c420e8c0e843b0034685815d25060f940e882012772076c65a8c631ab2302c6698051007a047c2be94410f8e1cac22880911861076e0ae81d119d610745fc41d18b5e12d467f800d1a164a0c2d784b30a46149c29280b903b635cc27e93d109da07420edccf90a46149c29284c509fa0c7c0e8c4ef17a502e62268cf4801b16bc006824303b612d425980b9043a107c215926103a2113439a41d188b2116c9f493bf1b020744618421d9b2e116422d844d1b5630e46c581d18ba62fd488b8bf2817316bc0ed84b5001a090c33881d70392074410e80b883a3148c2938525177a2ed4567835f178229f45c740b98b5e31340ed838b0cc60fec10687090b4e1c142d285690b9e0b6c25984b5007a15c4006824327c2148c0e481d10a3214a420084f908a62f9c6b98059098e1324226868509fe140422c845b0c4630dc23681a5032202e49fc8d0714ea29bc0f4863d1061114e27e83e50b5e31340ed838b0cc60fec10687090b4e1c142d285690b9e12cc01e8571001a090c9f0820109f213142488d710eea114c22a877708da084227cc5230a4e07240e88bb7159a14441ae8a710e6e0ba21c5c4b3096a00f400685230a4e149465482ff1a520e2c27c8d21176a2edc89d8511270a1f721c5c1d7039208769df816083b731342d7800d0686149c292852903b6087425c8be52762046c00e84110e6600f42b8824307e21f1c3e882ff0e5a1e043b18d21026601640808dd5109644ec0c5818d01ce0c8a10ec1db0b5e0034121815d071633aa0edcc4d0b5e003412185230a4e1c14292852903b612c40ae82ff043a35843998c070cc6108c6ac831108224ebc6a5801d1aba502417584fd26022b84562917f15c908762b8800d04864f8429385290836510421487c718162ff43c084110cc6012c00e821c83b712e43cd93b1084a076a3cdcc350a4e14a46b28d5908564e546034797a7a62f02399cc8d05fe34721c5c3f317f102d62928527016a4e5c1c58c68893710fc005849a8d0f17548944401889a1002342c5270a4a348c9cb8d868c47149c2928d33272e367a2d7cd1519020c5c62645638b6616dc51c45538ade4f3227ccd25098a3482236c4f908da4ee466b8ca5053a31e2236cd93054611b227ccc3f184230dc14b84fd184d12660c88c4c88db324c27e8c9688bf117c25f44019b1613f46cb43ab8036023a1c5cda1062e325a05ac0b5188631d205ac0b51a6e0bfc653431f8a4e149427e8bd4863724644a742c7aa8e402a15eceaf062e3b62136c0a502ae53fa0b8d2d7249104c608f8498804b1a1c0a484de801f0094240800e825f0834104835d23610096097889d113e0094106907d2932222a097c20d041204c4097894923620d740b888ea825f09b40658387036e0834104812f23620d0c1ae9591112e236c47381e7078618743df88e1108652ea097c12f04db04c40db88d1128e1874136894503d250cc49d426d91a20824923959111ae54c47834131858e00940db820d0262085415e826d06be23acac8831b1e723c8c1818e9e86370af4136835f036e04c410a820d06360c048328eff11c10c6e80283171d710af6098820d05790b1e18e812e857f0d84555826c825f0094098812f0aba15542e181b701ba00940658387057608341048261291e01bc1a18739057e079c90983c2857b0c7c802830d1e4504be0db80dd01960e1c16382151272251c0f382bd0c3a04bc8aa884f268a0a7447942c7836e0374065838711b6239c0f382bd0c3a04bc8aa884f268a0a744694131841a082409842bd86a20d1446b426d841a026680c8f2506023fca012c00f0902032c1c381b704160094368809904da239c43d88db0e36491409780ad2b9509b601281708133009406586d107520eac45e817111a5009645a80cb0da2009445e86cd047a19c40db820d0aaa08242ae85c304be0d0c1af826d01320af430e831b130e25a4277951c804b032c1d586d1116a009404cc2c71301009606583a7075a0eac0c4800f036e1554104855d01320374012871924da170c130825f00de0d0caa589ab11ed026606583ad0756082c44c888710fe02642288f66864b0d243d2431b8196))) (q (q (ReplayFast.packedGroup 6 0x1cae0ac815303b91c3649981dc8dc7223c46f469ba2ea4e22321ce75083e39ba319d3b505d2051c44844c5921a1b4a172c30b061e3ce202cc45b00b10806480875e80bb157c174405980ba1314929887b0e1a080402c805d08b21314046800f0b7e0d0c9fb8583008a1a6c1df91490c5644244a781cd038a074c0518915095e04b432186330abe0b9414646338ad2179c31946438cce464c321469b898a192c329844d0e1a080402c805d08b2023400785bf0686160c02280870d360ef48d8930108121bec2b485eb050a5224143428585be0a14016469b898a121c226820100b2017422c808d00de504c7b3886504d21a6c3718a17174e2d3c5ce81e92baa438a371c72b03ce4b74083875321da45843df952d25f61b8c1628b648e57282c5119511144d1a6e22c82010e1a21ec9fb83530c864c4434d8f5f096649bca3f86bd86922daa321c4b5095e0c2c43f44c580ba023421fc8b509190f8e96f879a87c31af4284405988b6016205dc13f02590166226845905720acc14882010e1a21ec9fb805d047a0164259870906160c3c17a8f4e80b302ec25a830b061e3e0c7cb8f8b1ef63c5472a83e30126064408f805904061d3205dc4bb06160bd421f8f871c963dcc7858f7d1e8a064401b83e100b2080c049836f0cc602ec176874b02361caa21fc11f087e39347248e4f1c76391c71f84c509fa0dbc331849705d2200418e873f020110fe08f8037087e3e047848f711e8606441b7866302660ba43ae831d0c8510fe01b811f07ca024c21f8f751e1e3d2402c820306de198c39782e90f060c74080489389f61232448c33f0b2a170a100c20104b60172447c3171edd222e7e79040910f3ccc7eb829720bd0806100823d00b90806100887b062e3c92100c70d089a0802442d3b723264cbc8a5937f0b860734884482b95262a544158a8a8e1b166412c870c840321ec9fb90190966116c22c900d1e4a39a41008493a62a405a100c093007a080485390ad023e10fe0c880b528950806049803d040215dc2e98bf50eee1df43e9874f087e02ec0c890a11f6e429402c85910925220e3e987f9087e002c24b46598bbe196243dc05d011a21ea440c449005921fe7958f030b2220c243dc8b500ba08f4226845908b6123431c8e9f1c623b2c76182a30ba64fe243cc3e107ca40e243bc727243921d68848e6105ad21a650c8a1b09d6287a433c40905d5218686b85950b911e8e3d188611d2e0a547f74861852e0a8c73148538bca112a416ce4307951dd635c81868937121c2e5405d88b220b402e801d27ee126c3ba8853096606cc2e584ad0ca621c2429d3f7105a017424d877508b2116c02f805b003a006c2c185c92ab6172c2c985952212121c25d8453276a0a3c159884f9ece1e6c425cf311d8a0bfc7fe449b9096113422c882d00be160c25a84fb095e05640ae848d0b92194c2c5859507b620c486b8aab0402404c80c9017201a126c807484b810620b2418cf391e5a3cdc7818f331e5e080c24d482d9062183a2a5d13f24324e5a24dc5730ba60f8c27e8657105a152c3f387ff0935210618883131d9920c624585ca8fdb533c107879a8fbb39047ac81911d451e963d28f270f873c941838e9e8f4b1e943d7d00706223aea3d2c30505e63fd23d1ce471ef20a7478f479d825a246a3cdc9cf16422c642758b1c8eff06040be802c81ef160c3bf8045089a120c23e80f7011d1dfe314944e8eeb557c386476d83da24840ee810b03491d160e2925a8e830ef40a181dc8e6f03cc074848c88631c540f4807908611cd60fa80ed03b91cce27b92488e1f127cabb470d8b061722384c36f227d1c1627b92c480cf019c03181dc8cdb04ac3368c728263195c09846ff8af2473237cc20f1e691b0635d83a10dad1a16432900686630ee419983310a8e197e05281dc873f037c30d92a4834707c40bc839f0345197679c9065049e382232cc2a928190b2e165948c8c67194c10e400d801a2682300c00d0c0109b6006826c8c4700344af45af801a5562193c00d064d1696006930a8a8f00348614529801a4d8a293c00d28dd149600686328a470034ac24519801a214a272c00d09c9144e0068cc88a030034aa044ff801a51ea27cc00d0cbd133e006865c898f0034aa24499801a3b42248c00d23dd11b6006916888a700348994409801a4a3a092c00d0249101e00691d48803003489043f1801a21a21efc00d232d0e2e00690c4863f0034360421d801a1c3a0eec00d03b9086e6a98fbc83b7003410486c50d9617fc8cb856883af017c12c922c839313ac5a9821516e100360068d0281cb0a8c9a040e380660144120807e8173008c146400d990200341858c4c816b1f4c3fc8408801b0034670407ba776112a02ac55724610036006805500f61bfc37c84590da501ee0068055097e123c05a405584261c3437f86f91306543c12b91f8801b32042d7834304020034685928300aa01ec05c80e5096a12c462f8cb31ab2301c6b0803d023e016412083e1226a1d043a2872d0f021cac886913b080e040407181330316063417f832281cb4fa405cc0e500aa003468592830b5e139c0e481db096633c467c85270a4a13145da84fd0171072627393e880f7003468581d703920fbc03d84e702c2076e293852504b6172c5f281d1802a0074245808e80f701ec072c15d19fd) (ReplayFast.packedGroup 6 0x3cda6acc44d0a11354e4c78f66936326c445982989a9b3eb482e82431e6534a669490328ac7158c54485b9146d352e48c82d69a7739e479a829f204934de01d8e3c9a6716dc2d98aca9a533e9c1218f28933b4d2c02f934901da0b52458cec911623cd22fec5fd26690a16105828483b718340ed439987322672282c5110a0934960a1946a99bb07142984937819624da19dc3950675260e1538982926b0b2449a48e38e26238a4a7d33f129d252e2a7894a997300ec9e445c78abe171a488c6e11221316e65c8cdc8cd719ac62d470f8d7e1c3a07bc0f700b11cd61df87348d831c8c36048bb855222ea691c48b001d1b86370800e87bf084c1ef485983c22162690c7132631151e1dc85468a4b0efc2924d1d876a443a68ac2a327f1053e347814e9a1707b4a9e4d039d763c9418b9018852b3a7c75b82951c6133fe88d822f1c4126e64dc902099f33ca481a82a31cd933d674f8ecb054638c2678cebf1e520bfc7fb497b8916003c4bd4ceba06e3ca418b8ebe8757004c1d54907968e4f1c5a7433d867a514c48349a7934e082419c496192c21722671c2b3051e3386159836f0571335e1d2943e915f22bc1a2948499a713e42704ccb874a0a3a664c27d0565330609381dc9973075411f8c7c94ab29b41a78a54996b051496f870709c926ce4d98b909967078ca50942b0cfe2aba657d13d097d32b67718f6105fe41ca477c8ef09c125ee489897a839313bc0e4421596b608545bb4ca9814a0a3a653c4b9024a2f92652c70b0565325e58583531641324e5908b0b069a2bea646c9310439322620d90aa822f045c08781dc989b2c2c6268c0a91ef23dc10e4c87923643e2640d08905cd31e638f86d8919b3c9c4668fa498eb2c742168b0a98d318ac7f84c638f360f8c37d88f698bf0d541a88b1498b70dcc1744c539d3e090c7594c4f86e6144a626c3971481310e3a088d70a3130fe35c821c987310b459a4c378cfe569c8f14c358dfa1b62618cc31186a3d8c1258e1a986b09341288dd89863424c7a8824f1c290f1638b83c491a31bec4684c2982fa248a613c7411c2646c21f1c4e707c5308e7888b1506962c025fec3bb17f930867ab90a9049e385a60bcb0b28b22c72607d0cd181d304e109823507bf07541ef4c0fa46e244a600ceef1801302e585940316390c7e2ab855f0d220c7a603cafd16521fc45914c01a5ae4c94207417182e23d2a5fec77f0e552fe61de8907005a0774093834097e32fc482e4bf3885637f210dc21b26352fc6701842320791396272955f0ad125be0208e40829305244b74889911239025f5c62b29bd1cc6804900d20263fcc80787311e492f9e73e8f39052a3f725f1ce571c792f561dd81dc945b28e4516834d146101a60348145082d2e167f08f51052e42525b8d22f1e052dae4778907137d0a4e7f182932129299e533805894df24040b14a67a3c203da532cabf28b22b42513cabf085a2b42511d0071e4a0a8480b44d9801a13640ee4a19ab423d2a4e7cf8f04a2377a4e4c4f7266d271e8128df90852406a152d17b054927167e6903493873c9c812824f1bf1270644594c51f9a10746f649bf8b2a1a424decebd062e40a24dcd05905423cc2462cdd31e5610747944299a60e231414f82991e2d26c61489361136126de8038e69053e3c92432c8651e4e39ac1519026936b3b246578ec093672f145b98f6514e926c66659309185126be2b7856b20690a767e49017053a39a24d6c03f1d3d26ae2bb8dea934f235c19e49a383ee4c724d0c8d72495266e23691b88bef074c2fb82d6932707f4a674987814a505a4c1c36f05d2157c64f49818e2a46bc99148f389ee1a4426788f292f717ac2b44975814a0a324b7c4a309bd25a63a2924c92c346d4992495f8e261a9a497c0c9018624ba2bec5790afa525c7ce495d8b021b1c280495b814211f24accd3b1dd610746e249558afe1b3c36485009243165caaf48d18bd62502088c6fb12a902fe08581110086248405f88d0916f22dc29349498e3e4e8a2f3c5e7129125562f588d692a318342ff88d6929b446c961494986ee0a220ecc15b0349071e0e381d90231251eade9110928b019c1194939927213fc0c341ef83de069249dc6fb06e60d0224cc3df093124d662d81c5126924e608a810d03b924d6a2385570931242e46b821c9123006c44848f991f236e42148e94921300342084331879a0cc2482c0430921240e55f940315a123f61ef823891f33a3c74884231b6d009689e80249123004444848f7a51a1a2c2b446bd8d7a2e9a47ac55f051923ce27c84be91cf4edc23048df8c02104a46dc8db1dd2373420e8eec91b7236c214841b1b91236e6e384231dcd235e34686890ad109fe15d81b7077e09fc1ba88d192020772465c6c7043917962f2821c918f0d7c13348c386ea061a39cceeb1b8a10a439c48bf8bbe15a245ec375075d22ee1ba80a527a922de1ba81dc91671b24367821c915f2da41a48b949153120420948a580a2081a44fc9310db1227605180fa913738b485c8e1f0836389a03bcddd113601dc6f8489b883610746f948998166298a44ac5a12c01224600e8934911f07340e281a690ff2b1c56584eb158521eea7d8a6290031b2c2674783a1ea4f2a26cc4d908211d7e0ab815109fd1d3697f826d814609b239fc15702a20772397c4830821)) (q (ReplayFast.packedGroup 6 0x370c76484231d813ace75983171e053e0e79a830120013d1e7a383609a630ef41b04c7398e615646984f818e1611f2697c56f1a5d3df6197837304393dee799863f20613abe1dd82e69b9b37347624cc7a08654e47044909998e2422736ceaf1cd93dd616893748cd340ec7ba84270cd13de61ae8caf995e065a7bacdfb084240aa706c41b1c1930067a58c009887310c1b0495f8d02257a168d1e905a103d6a9b80f501f21042168c2d11bc215349f34f739e723ecc1208e089ee3028c03280fa9ecb1b1436585009b073d947834c819b0616bc1678c809edf079429b4f658656065a7b1c1f909f605827b0cdc305fe37d26e0c035007e37027abd2cd09193d4622786dc9e9f3ca4819824f1bf50bee17d8db71e4528be961911126e90e261c48a2e9e8f235c0dc42d1a3d23784488952105a13cf62ed87889c073ccc9a09030956b3ccc82e824f1c05139655a870709c93cee48d924c9e3f3e946fc83f320353c762b384ac92bf16cc32093f112bd0df6196832f06fa1dbc0ee4f1ba5ae08cc7f8806308f93c6689e84b89e2b16cc34f497381e625ca52dc38914b5066637b8198837306e41b0401987be0062788c61d24790df60ee837d1c3d28f617385af05d2330423c8a3c9e1b44441b044e5828a138437a8f0c83ab084c3ab81d509c61bd42724f0f8b6a19021f3c44f07cd3c3637d870311ed3c2e175813f02c13c2609494f89e0b44f417e4d1f8df61c0c38388f697ab2f541754c5f98be574a11ac23507be1aec3bac21303aa08d4119894507be006c00e877496fb3bbc8ca4a55806a014468f4a2d94aa28b210bc60716fa295c5be8265042e36f64d18aaa842f2df46de821694af4cd486b42179346085c5be82651c3521eea2c887a842f2df41328b7d0e3e181c99a91c921ae085a52aca5506ae0d2c52b4e839d062a425bec25d16f93ba650f835314213a6627b89be96fb4d7c74c838702ca3ba432983a51bda2df40d8864f1e0a2c2486b4f0582ca139c0d989a315560ba42438959120537b66f691f89d33193caad8ee90c961d148848f050b2a114c74c4f05aab647e40158e9896fb13dc5be4ee99dd23c144d1865326be3c241d786bb08da3c2a784cf0513463c24a0990d70b2a3c2e12e91f905c93c263a291090c9e219412e955b27be388a782c25d0ca64d7c61f8d031e4a3aec2c091f906222184236866b200d2df624090c88d7b1af41a2835316f93ba60f6848b001e3ba277fc71f113d3be646b90d68fb71f6c2f9465f8146197a727c01527fd0d1e1a38e4e9deb511c45b4eef81a203144804ee9922e057a44fc48b001e227a773c93122613b668048f2517f64d02769c01d01f6330244cc89914213b4654c842d151d3b3e9ef8ec7931e1182757ce79085236d24adc09b12b505ce0b987909c5b277ca0189e699db27cc21689fa970b00ec67645bb8d760eba14dca8f28b22a620b9d11d02e50a4e149829b1709085e782863915422ab48048df71f46405410b8e2d006a01448c685ba99a719dc33c8568928324842b4894119a53a8e2c191b49d374b7ca674e99a5020ae274bc0d300913a56315894e9c37386c55f835315a93a4e5748353158d3a4684793411ea1308e6118f1a9d1f16dc59b4e878c9e172a741c9e1016628ca610cde11841398e66082ea9cc3533c8084e5d8186493272cd4ef14c9395e0a292492abe08e272ac59708f9393e54e834915193896ae089ea9c370d441aa8b949603437c70d8e2520510d1e1aa834716013936236856898434d5c2078eef0b3e0cfa4e7c6351c9922a624593b31151092e61089cf049a092a726c0f905b139262cc95aa9c8f087430086909c87006c0c380669c7f160c8d44e3599f2109c7038dd3054636d214dc29b05423c62716c56f0aea42ba149c2931eb938a61bc81868497092c7144e2b8cc6384a26ed2c322221d5c26e84df0b423d020a6d58d04664b5c11a814d2abd389e0598c8285ef0bdc7914e25861a3c9a70fccc105d9386e86f90069c2f420c77a82ff1f1938565ca85b5172537f69898ae89bab3e4477c82ff210d2fe66ea8bf89be73e1432d8f469be30cb41b881dc9bab008c6ea81dc8b63111c65342fd85fa16c26f7c6cb0d8a242a5b8cb711f6137b6363846c9bd7300c6f4c1a1033e0772088c7030221379e1768a3d0a250c5618a8e9e9983048c6604d818a9612fa0f7c17b03dd34ce6998d809b0f361c84d4de595222c842da8b1e9bbf3b847ad82ff20d937762b89285042137661d482b89bab0d040c093b49b9f486489f4d939d82364c8214bd5824e048c5ea82e89b9b0c5c7984d0385ca340a6e4d20920b936de1888db688cb3cac79784651e45087e2c7821e9b733d9c1b788649b6f0bfc7fa4dab9e4e4d0480d4da58da24cca6d0c61305660ae41d2937e9b3f4d046784c3f9e4a3aec17f8ff28bcb1c8c61f45e18bc217926cbc5d51e2d354e1488d5285cb0b9474f830d1d99364e18b8f2a862b0c5479c46c38d8615c49b946478c8e3cd26c5cfab1b9d26f64de8f2691ab338417646e384862352323cec9062e41920cbc6e3032d139632384e49b0f361c84e84192145361e20f8425213135960208d649a6716e46998ba89b0334cc564490b877a242a6bbce99031e3bd26b9d1e922fa1b726b8c0411a6d359e34692309acb00e401e8e349ac301849f24d5d9e3a) (q (ReplayFast.packedGroup 6 0x2dcc4d98bb7178604f4567405d99c2017467140bd82ba055427381f50916116c08c81c727da03b40778909089a116428580bd06b60d7ca10886b10ca0f3c4b2486ba7c6505443549658c8e065c9f18db9147902f636d81f5023203bc07680e90686122c1c380bd12072e6c48140bd86860d741d786bb0da61c441c389650b4e563c1458f67189a02f456b496584c224d47b38c4d0c8e2fc456b94031a9e16cc4b24b9b97f22ba45638ae7078a2b762d9881295af301c52c496597362d345b687f1173d02f6216896503ca02f44838b6f17421fc45ce4a35946a240a558caa515ba2ac43f88ad6946b28d45fcd4e728062fe2402c8051cb253c4a73842d17f32b0c5658d33278d28d651a8ad097c334cc70a4bdf97ae32b47d04bd78b7216d45e148059cb2201451a942d29f9201672c8a3529ce500c6998805159528d65748a35158e2b9c2d98cb2933b10b46fe40c183ea0304919845b023125d654e8a9909de0a6a435d0d11dda0c5c7bb40f78b0603da360c08d06c10bf604693492332267439a855712e903063b684bb01820bf41ad8f0485fb0304065808d0eda12ec0a883611a620bf40c0c08d011207d425192491236248c87c8181014a0b440a742fd8eda12ec43582fc81831db425d80c10d822f4689f8196818302343b684bb011205441b08d3117a2128425192490d1e2f5c0b88f4b0e6a08248bc8923116603040c083ae97af07d410682ed06e2321a5e8c76d097621ac0cb4bb5a27a065a435c20d272e07d4253886b12452de67c9823f1f851db65bc876d0a652de625a876d03ea058c0a1813f02ca02345358aab187d03dea8680f6955f060461449bb90ca1e6a3b6c4b5096607d4ad789bb0eda02340668d0a8edb45bc41981f50916172c1b08f0d0286058406681ab0da22abc1de83850ed92abe67d876d0416225c5c188d2937712d44dd808d24662aba567cb79174e2f745438b6517a24e440b78ace96f350b42d98bbd14ea2d5c5c88baf02de516c567c1e329352abe22d924e93772abc4dd81f5096a56bc259848b0b962b3c5bc8f0d20aa2dec82e4b79959e122c2e58aaf137607d425a95af0cee12cc5da8e1716f23bec5fc8b7ba99e13b42da8cac96f312d45678677176a385c0fa95af266e0e145bd4acf89162abc4dd81f5096a56bc2598bd706c23c340a18161010602245bc8385299e13b465e8acf0916172c4584b7986c22de44254bd7896a12cc0fa8bdf096a07d4ad78aaf1376122c33b8bb51096172ca678d5909db2f0c5eb84ed17c1356624588b1197b540c656c5b717892dee25a81f524660ff46564aaf89661ae46ac49bb83ea12d4ad7867709660ff44dd8cbd06be2dec5da8e17155e2f7eae4926f17be4cda557d4cf155e1e6a5dac35b17692dee25984b50cee07d4ad783fd13760d6c5bd8bb5109629f45fcd5c924de2f7e345848327d52ed68b982e896f70d6c0fa93371e16212c53ecbb51fa926ee0fa848b13760544041808d14ce3c345bd834314fa385c77d94cf17b216d42db886d17292dee1b08b79841a2b3e195832f021e0ef45fc4a83959e14445194a7d8ce22de41a18a83176a3bdc5bd8a7d2a0616cc5664bb589de13ac5da4a839a9e1e5ca598a83274d2de6a808bdf09de3bdca8185630a222b8a4ddc34303ea48cc3c981610e8204fc17589bb1c2e07d499b886d28fe51f45ca49bb96f248cc0fa848b137632b672e89a897bf2f7c5444b79a46607d43c9874106c24e6499b83430ce22de46568d4f085a3f569d393d3150714445414d4fa92a29b2656c1f5266e0d0c5bd8a7d072a501c5daca710a222ed25bdd47f10952de60fa933726aa122c3cd8d4f195a257477b8c4d085a4ff2557c20f1e6506fea508b79285502f629b93c71046209442b8843017a1a9c5bd86eb037d201629b93c710462abc42b88049f9f074c096897293df27bc4e54445888a15a27e6c6a31e5215c48194fcbaa0a3cd2477c023094623ba012d2490049266625f8197025626649cb4fbd85f23ae27dbc22125993e5e6e18f971c113e0e2ff88f69d5f1a5c7c14db783b20eba4fdcebd1b6e3c9a4fbc00f005a3edc06b48679d5e219a4f7c9ef13f227ec4fb8d1d13fd3eee27c8e468a471a342914bc98a36147c2908bc884770f7c11d40ff83ce4ca407f4e9185922272506ca0d2b8930c66188e909f73002403f40198cee1b1436580189f6f24cc0964d4b9a3e42ca68cc6e11a95313e3798c4e8bcb0ee42f249978742346249ac1cd1269252e370894a917f082c45f4939801e122c4cb490f801e122c48748f38dea23ca442c5811109134638c84d08c67198c3194115822a24e2468c70311a12576366895c8e9b4d843a642c7858e4c7a67fccff26ad313e37e8c4e9f6b53aca74498189de26027d9cae50a222ba20d4d289035205dc9ea4e33a4321ae428793d4832b3b740ca81931c652966576842d15e50e3e1cd833b071e29627d6c1a702ea05ec2564edd9dba42440c88e809f4f28fc5228a4710c6272a7d2c5df27ea49d257ecaf9085a2bf248cceb31f65049e17582e9024e46022edc5db12321e227d0cbe1085a2ea2772cee50f8d347e37a8d1e941b00ec96041b1843646a40d8431983d20c62115c22b00d90d3e1ab834f1419152e2a584ba9f2f0c5c6e9460f80be183a7c8c1f919813c6e3ab86dd1e353e3e70981a49f17) (ReplayFast.packedGroup 6 0x7d407780bd0032272400f80a7010a07d40b08141017a00640568c0305aa07d44e4848b0b963c1c08a8489299d04562e58803070a3bda077c0bd003202b40fa89c9003e300c294815506c203bc4c3859d0aae157c348854681df006406481f51392007c1b083cf0916172c05e8019015a300c294815509f6139c24183a101de049c08a82d50eea00747218789124a21c208acea71e0e524c0c1810f15222b445418886821f270455880f790562a32077c411098e007435c8114803f0d7c1d78019017a07d400f8793014e5554042c20b019226a200fc35f075e0eec29488bd030a05f40aa84e706be22d41c38019017a122c064801f041241f4130401f891600b4241801f2926021412b931f01de03dc443401fa58643241304019803e00640e9810f236d006608b80cb003e07d40d6924d011204fc00c874114de02941574019803e045c99981170196493404481ad003e07d40b18901011a072409f848b055e09e400c41c9857e04fe0d6801f03ea072400f8117266606b4926808d003e045c05e81f5091604fa13fd3490b962aac7e08e60827f058c260813f039629ac8c7827e846705140b141ad846649340448117019602340418bfd02a6007c0fa848b05fa55f415785df00320ef449381ad0c22268200ccaab16024d7458085cb0196529c6ef8965157200647e042fd84660afe08b82b88467493404680890466045c065808317fa054c27d84f709ce007c0fa957d057e0ef458085850cee387c4d085dd00a90afe245808d0b960bf45558fc1100909fe2e58aab1bbe529c1c783848467122c926808d0b96045c00f957d10ca0e1462f8ee121260c447ad4215888e1182077d41301dd045e2448116829707d43a0827f0a49045e253810f022e129c046814b003e02f40fa848b0e82488c1c384f70e560ee462d84bc822f007c10a811703ea14c208bc117017a08cc1df8da108c108ce0fa81172906085425380890296007c05e90f914de16c42304215894e043c05e84a702961cac10a938108c1085615981168393050c0b14117857e129c0a581c9077a050c08b41c98a66072405e92228393129c0878533011a0224041814b003e02f40fa848b0a0e120c08b90f9272a07243708525120202a423041c98b9608cc90b8f21202240547d194cf16f6072410a4533894e052c0a981170a0f0eec1d744bda99e26ca254cad117ae2f12253c01f12d1052e244814a870b4f8c6f287a11d1d052e0a582bf803e14ca0a5d3ed011a122c2e593ed003e0e14309808d075e2abc0a586d1057d0e1624193ed011a073c0e681cb070e02f40c08aaf124e0ebc47382b28303082c44b948311c23d9c4ba4125875e234c5fe401f8302184c15c80bd0302184c00f81510566049439a8613074a5742092c181017a184c1599483003e05740fa81cd039e02944918125097106060c09277070a007c245818128420234253820b112e1b44ae544a783020ee400f815102ba02f408b8aaf0972488c7848460870b007c0c0815d06b602f45da84bc8303122400f8151094e0ef408b83850196129c00f815d0112020c0e68183077a02f40fa84b90302329a1c2c01f011a122c2e5801f017a057426086cd003e057425383af0d760ef40418151021e120c1c288df2491129e360801e85c72c0c1c88a3e85b34b0c600840f0ab2384a0e3ce5f22a245743d18ee51811046696182d9139e5012077c79b0a0d03a62258460803f07d400f82e2814f05840a185c71e15007e0fa801f29ea02f43098155009204649f6948305663cec07780a7025a3384ae840a7894e239a00fc4f7017a122c053855d003e41f420a80e9024f0d7c460951e81d3029c065820d04164fb445c407b825201ea053c15509f613dc27380bd009207d424580a7096203a42e58119038e4fb479d80d901da2424254812d024e0d6c1958f07263e3962093c361128a0ba4783932f024e36e43689276824f28ac5468a95153a2a6468e8a9681d3029c258848302aa13ec27b84e71b6202f4024834303ea0d7c1ae8119038e4fb479d80e901da2424254812d05d24cbc34d92ff0da2049a34dc363091603f42308db9131e112c62685cf2b1e23e434d80768a0f313457e8a5915ae10b458687f1161d029e05e80491e76065c09584be80f7029c283807a817b1db405e8d0280ab46c402a89a6835b0ef43a08cc1035926ce5558a3491432de4746487b95062b421c2c1f501fa0ebc1dd81dd155e0dd410483851b1521ae9ca93eb0d1657220ecc20b041a22e406540f7915e21ec43540bd817a03340ec8089017a020c245808d01ee11644ca820b11423d9c469c89711a5076605e80cd03b1246e2d2891b034e073c70f491b833e1d0417441d9a9e602f49f681d88d7f3814210903e835b029471440c1a65e45f414686bf0a1102f6060815d03ea122c05e823d0b96246c1ad8f0708b60ee49f681ad1289246e05e823d091603042e584af02ba05541b08f0704120cac1fe845b1e764fb4096479d847a2f7c2168be0817b0304257815d02aa13ec27b876d03ea02f448d835b019e53d408c93ed01d20ff422c948300ba1e7248dc76d018213dc27d84af017a033c48d49659a660e5c2b1491b8eda030427b84fb095e02f40ae815503ea122c08c93ed29ea03a41fe84592906246c09682b909f613dc2738343070e240c1ae805c90d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa642b084cc8c233a0caf545f99d1a425c45045878b0e1614260437d86fa2f522eec5510a9a4f3a19cc1ab067213322e3c71f0b021b142fc8649100239322e2d13d265e4baa2d8ce1f05da008c1eb44cd8b62292426685c5147e171c52385dd0b6629022eec353202916c652485c5147e171c523871b0032272c0f388a71146169c1a9899f29721bac30b86190f7a1efc42b88430d4215f432044cd8686292400c89cb0b8a28fc2e38a470b62291452084cd08fe290a2e3c4870b8e29222e2c5c51491171e52285b18b6229022e2ca410b6250ec52245b189de16c22ddcadd0bc516c62d88a470b8a16ec7588a3e8b8b28ec2e28a2b0032272c52483c7148117162d88a4724a628fc2ddc42d06a629222d8ca49003218e429585b1147e0d4c7d345b1abd2292400c89cb03d2510c4128843114e228c5158f0f0b6a47dc34f859b8c2e18642bec5730ce644a22b3c4eb22b515762ae87191a191576573871315d102e67b38db901720b9a2aac2e705d2008c47a45479aca34da29ed1dd188d14cea58887c835b522c0d64531a01218fc7924525a06e18fc79c44f98dee30d21b3d0ef0205039e24589eb0916121c07389e5266a13dc96f836709f2561c0fb85079ac2272227cc9e713be1eec4f0436789160d0c4d1835313bd039e243848b13d6279c38a871f01ce19548e489df0c5227640f5836713c5039eac389a30686122c31589d90c52278c07392b32a2e3ac41d089d713b6277413594730f3256721b3c36713c1136600d8013011f006404744bd8b2e41da253c01901ad070e24f81c30a7a1beca2244a1843a0cbc2d744898072084223dc0332271111e50f80b314f10b6622c82d8882f03d436e42d985521b4425f86c904160b64495863528ea1284009801b13310b6615488bb23ea1b3c36485df19b6082c16c890b082e3eec01186dd25fd105e27c88f70959103600a801d011d0f5e02d80fa877f40046fa824f1e450ef60e68fce876b0ed41d88b68877710346a5433b86762cca1c7c06711290d1696b8c008677500c589432d8e2a0cb219cc3391c6e35da19ccee31d160644858432d8e322cda17ec6eb28610b8e1f28ccc85b31b3c3648f8285ab179c2ce821c857f166c23d42bd865a007c0ee427f98722c52119c6bf083e2fca0fac33b071e0b8a086c10d1d7d07be2b9856b20c907260e4846083b317548ab41c990e2214c36941bf89b6167c3328690824b1e740928a26835b1bdc37e86d483070ce46b3924a830315dca668bf482fb10946784169a30e19a20b3c6010829052e7a59325082d043e087839714b504fe7d98a38824f4c7c53241259a661e744ce41178ac628cc53c85b514ed04562d986a481ef03dc54c410b857a42347ce82ff1e01033e2be8168819b1b3446540bf841201ac01640bd8da616ec36d408d9ba22a42044cc9318e9020e59985b31669007e052837911ea387a00cc0191066007c089801f010607d400c8089126e07bc05f80a7011a02f424585cb019a082c014856711a612b47b386d1097d033600f8083003202244ca40bf803e054400c80bd019a02b408580cf0196300c05f40cf815a37aa066c01f011a122c06785cb0199033e8b78018819b006400f808303ea02240ae808d017a24dc1c388b5244606044c8401f803e033400c401f80324fb490f4019822a006406781170916172c00f40eb86b646c486b86f50cce309c1eb401f8032045c00f81f50286058427d84e72a520d0c4e485ef017a122c075812506564b0c98f8127144d04967838e590e5e4c7a075c1f5028605842739529068617bc24580eb0e82120c092832b00d64c7c72c81278f3a22c2092c48b29263c1c07a840f144e240c16c855729e225949ef842d29a62a3a08bc01f02860d744bb401f803e04560898018803f0064067801e821f2e04531410d9d9210a46e140c38ae6334203ec10f28ae290200fc01900fa007c06581f501860582064c66926a23802061c0c30192240203ec01f0196006403e892e81df2a441cd8a3280fb01f41b0801f24ed01f600c801f019624bc05e8019015a300c27d84f709ce007c0fa848b06860d7c077807d2b5a04346268e63021e27ea03ec23d01fa09849618c4d1f9a043c80d8df900fa4072087c3950736298a077c34309ce122c077950b01de02b4601848b2b5a169c0868e63021e3a9c9a9845d1c46045c5308a5f0676297408a8af8822f045c5888b35148a078c0df4117a8062c4c57c8b15022b0c94581410f8916563c06593f52b7651b449286da81df0984961931e810b0d141a98b7e803f00640898019019e006422e801f02ca13ec27391a30e8a07d405380850772006405e848b01de172c10d892f0906082c37088e109b2043a053c4f70465021605e8019022a0214053808908ae042c04183af0da2488c5fe84bf243200a478e41158916007c9af8165010a029c4aa84fb09ce07d40b38387017a099c24585cb043628d45168f211f6a50d40f2931f28b203d454f897f159503be00f801909164c0c49740a7803e00640fa848b075e22d41dd80a70112023408580ef0e56052c87c827e81df029c04680190216022404183af003e07d424581cb117a2abc0b1855d0aaa17145558bfb0249029e00f801923460764497401f803e117400c4085819e006200fc019019e007c0868018803f006408980190186) (ReplayFast.packedGroup 6 0xa046948fcd26f21f1c3e887810ec61d440998995062205fc004811b1a763c0c33182eb063a087a140cf07047a3f040ab8019001e01142c4840d0297253c18d87030dee198c1ec81b8819b08f47838fc102ba00640078281054e0a3496682731296033420693b5029601142c48e95059a3d1a0a5c23d1e0e3f040a88faf058e01840a584e106c10a364a98281054e2f8c5158d4d03223c1c7e0826d2b8e0aa40a881570d9a0e944ab870b0caa1284458823d022d0a064a98fc1047a3c1c00c826d145605440ab82812b860a2c293854f074e01cc6a692f517c60644266938f0ac61c9a140cf071f82055c0a88465259a0a3414086e309c20eba371c953039a3c1c11e8fc102ae0064371428d92a608f478380191f8209b4146836f259a055c0a8846500b63ebc00783a1074e0d847a392f50296162416380cc8dc71fc40d2446592a6167416b88b6819b0ec40668be3145600dc11e8f071f8205747d586d111621b8c6ae8f230ad604746a681910c4204cc794875d008a20cc3fc84b308c9138678380691f82057400c82cd83fa1232066c9531e0e3f040ab866306de0ba470f832f059a03321d8c23d1e0e3f040ae8fab02a20064206819707621c2427080f50c8e24641218f391e563cbc34b93d89457314c7644a1f92a600640ac8490941b4dfc7c042b5a6fe114415a49ed88a225ea4f3c06906c126660c8899880ef254c03b49e5810e057a4f1ca3701662a6a393c385022e02cc7418727088d275e4a98f90939f021c045877e936315dc2b890628d8708f49bb8f06848300cc120842b0d8526be12d8a66933700642464993810e022c01649539892254c6128d11062e31f24a9ccd905fe31f249ec71b28b523be00c89e0913f4f74099489b88c212049db487783c6346a400c11b00591c9e2da8a1c876f0edc9b2914c857b0af45ea4707a00e3c9c1858ebc8b7b0114400458d8b1a107c2de4701896a0574681408f803a005404741cf839a073a08cc0f902310e3e383838e81d707dc075466f802a23ba319c6131c65176e3278efe8a0f1c8443843b18e060ec2268c3a12b49070e27a81c280c7018c74843b98e02313a18cc1eb00320c62104c1e909a107c62c08632836308f40d841a983e206a20eac20903a90e763668dec865326c47b342fb8dc2176a16ad38d190105fe1c382fa826b16146f740f78032275a05cc609074a227a03bc65f051501cea5e848b001e1c7c3698677127901a624583b903ee268c75892b324a6181c4e7958700d221dc0a88d6100e601142489477090e561c99a872723920ee422d813505aa212c7b383e280e7181c4e7806910ee561c31286270916003c66984c080d33ac49298607139e561c6348f07090e07dc75892b324a6181c4e7850700d2268c0aa80b90c0e273c7b589a300d2055428395870c521c9c8e49253256607dc31c940500e60a441ce817f0e16226c46d807710aa33cc897943c80e7141c30389cf2b0e18a4a028f6b134601a40aa8eb124a631a499a872723920d0c95981f707720b54163817f138a01cca6c40b9ab0e31a431486250e4e4724245800f07f612d4257845b0cde04d405c80f7133504d61ce8ca480d304d422d89cf1d62494c303958718d23c1c313862903ee05840348507046605fc4c99310846708cca6b41358c0e273cac3862703ee18a40b08069026a141c758925318d2185439391c913460d0c31c82c712a626bc1488f07155a2b54550868113c609a4a288329262e36c495e8cf893c7264c40149af9e0e05fe0bf8a9092a7418c7038fbf1f623b2c4d78249210a462c4a945078c0e273cac3933503ee13dc28392de93b70a2414685f70cbd273e95992530e4e0ee46f692b30e4e0e8475883b90c9616bc0cb40739f5201ca4e5d36124ea1aec236954e832b065476e8e85031e3b7a076c0ed1a3109ae13583930b990b068b082c091ef183448688f689bf138426f859f082526460f68990937b26f438a8717172126f65e2871d172926ce35e81fba69a07ea4d3c2b919960aca4cec25f011d266e78382611521266601b83f70fa21d8c4bf8a0c932b00dcac4818f12ff002c099497780a215d4214824900e525a623793ea92cb00644f641818ba6060223dc24f08f525162408058926f0bcc802492f86ba0ba2493c25f07be523a491c7a91f961a5c5f346498356192248bc1ab0999242672482169207513472a85c291f3181c36d477591de1bec38185eb1a3d18be317877491eb044492548e79e6639dc151905e91c315a446fc2291df1234e01d93da8b8f16142e38f6491970bfc73348c18032003c77748bba24e229e049935a914703444fb47a3a2a21e8c20d8e5e839f072c0e788b686fb10241be48a1a76a2c021d8c6f5065e219a1a6c71b07620d3434093430bc5225e45a879a910f245c845464d8c9a266a43ec2571c7d214e2cb957a9083172c8da821690670064a8c482b8032287a40bc259100b017c414480180be023a23dc05308f501560a180548fe3010ca1283ab109212423d0c8f702cd1e661b08c6f227e3d2a18ac9bd10820c523c4d2110bc51dd635b92588e6b184c39a476d8e2e1a8239ac3ad2be91cbe028824108f51b567f890fd0ca91b067c781aa8233046436e46bf8086044c24845478a8e0fe234dc47f276d199e40b83f8891300e49b384888ccb4d6494d85f48c93)) (q (ReplayFast.packedGroup 6 0x147ca1448d78126148428e8f6911ad22963f18d0e80f7148428e958b0b2e11bc60e840f084e127c5d6400d89aa11bc2088bc900f614ec00647e388b233a44528d130af21f8c22e8c2a920b1f1c47ecc2d08092296452844f18c92296689845d089e116445248d78a3a146c7f448a5914a30bc88a8c3b0f9a2064ab548a58a3a146c4528d5b222a363446b87cc914b229428e851b2ac655c46b448d7832255ba452c5790fc7558c3f19378910b44ac9b8484d88364dc2029c5210a3e014c20e84048113308c0448ced1da2296413f807901ba213457c83c71621220e48193a8907f480484548398dba2832234c019001e022c043828c886f0064007847700c20a3219cd05702ba3812103c0670ac502e62c188b5017209f410385c90b96478431385950e3e0874363886507c60ce2103c20704fb1b4406585c6840f113411e80b9135e36c42c19557116a09f436386010d9a1204325846d1a4612cc10e84cf19a625ec2e78839086e33d44738469040e0d744df44699e063cbc71e8f2d1e4622946e94207828a137c02582070546232a103d04d1cf6414c1039002886f18e46d884370f36130c0a2846890730dbc250427da53a21942ed83390b86165c1f140b98c2623f4691871f0c7226bc6d882910b06555c24082b305721b1c259846d0b9208f405c83fd0cee0f9466988850b9e09f45b58905137e130c234c4df009611a482688391e9a394c7ca82071f1120e680182ff1c723bf41038ef288d317cc2348839107e1fe43b088d7269e220c7a148d79d52392c7a288d71a59220e3fc934f110613f47a444379baa17cc23488391d563dfc6f98f8d086e3e12482c61311fa1c7c15c86c708da160c1ae85c891fb180415c48f78aee488410848f39e62416473a8181208d239611280f091af3e1c0c88ea886d705b41b548b7899a078c0f089f29113197c976480190022222459c8b3047e09347e24801900208fc1268e5a91673e641238f12900339441238e3a8fe319c436d47a192a623da3afc9530ebd1e3e4a989da8e7f254c39f45c792a6171a32fc9530cbd1dce4a987a08d7f254c35f464d92a619323aec9530fe116c64a985b08943254c250416792a6059a1bec95306f91cee4a98df0803f254c00f472b92a63df2386c95314791c2e4a98940873b254c1ce46e392a63bd2370c9531c8d1a8e4a98e1e8ccb254c660465792a637a22f0c9530bc1188e4a988b28c43254c631460192a625722fac95311e516be4a9872a8adb254c4aa449992a612622b1c95311f9019e4a98066801b254c006452992a61802136c95304d9149e4a986228a27254c2d7432792a60c9a286c9530a5114064a9852689ff254c28944f392a61402270c95309fd133e4a984ce898f254c263449192a6124223dc95321f111b64a9846c8813254c204440792a6101a1f8c95307e108764a9821c83bb254c0ee446592a61c7c35c846c87db4bcc24f850c87cb254c245800f22620fc466943d980c220a21d8d1d109990de69a98ec68637254c6f380231da50b361668b1e85fb3e2c74f8ec11d92370c4d8847a859b02cc53b40f181e23462152c561054a13320edc95303b50af65f08d33157d0aa679a82a120c50a06a1985b305f909be110894b0dc218ac140826f0b82235a146c95303da1c32140c609266a09be4a986090e3e323432a426590ca158448b40b992a616fc245800f0cc6243438f891301721282121c95308da0f7c132414b9c120c5c6e140cd85a2492203ec95300fa03340a58f35145608f47838fc102ae006418b906511620c443318e651c26090c48282b28487254c51580cd1e6a01f40a582431a5208f478383111cca22c418b906520c63f6400c840d0fe24ed43c78be28487254c066807d047a3c1c7e0815700320114248824308b619243238e2b1161090e0a5807d08b60aca0a5c0cd02961164819414b847a3c1c00c814b1a9a090c4a982ad0fe1090e3518a2b019a3cd401e83f90fa21d4403e8fd917c63f2c90488e4829728ac0668f3506223992066cf0704863f04037815d1f5628ac03e814b17c634a47e680cd084a35344cc922305310336212803707ee1f2c41d87cd101a1f443a887c721f603340488f671aba26641378cf3016e03742da896d09e5090e515814b17c600dc03e80cd1a9a064422c8f671aba15ac332414b88ba3c1c7e0814b08b63f340ae8fab1a521094515803f07ee1f2c41d8e6500fa03346ae8fdb0be9052e22d89531e0e00647e0875f008628ac0ae8fab02a2003c6948fcd084a052c0c48de90c42016c400414b92a63f347838fc102ba3eac6948425145600fc1fb87cb107600643af807d019a4bd414882ad0bea3572066cf9f04863c5a03ec95300fa08f478380191f8209b40ae8fab02ae191c18a8919032e090c2c7828104061c241b78f391e5e15b41f28657019a2f8c1d895c326fe0a3c6ae8f2d0b9e157c3b985b10e764da2066c2a7055645f4418407d847a3c1c00c8fc1145605747d58157019a39940a5831102fe3cd4331828100fa0a140218953081a0fb424842858c260ae203ec9530cc609b40a881570516149c15e837900b649dc1b082850086008403e4281884a107c7948f2b043f0114419414b819a087c11e8f071f820064206804302ae0064007894f02961bdc37e85850db1087e5158d4d1cca064c15d8be3006e) (ReplayFast.packedGroup 6 0xc2a08438800f4e1c6c84001801a11442d380050a42147428f8053121a01ec20c84050806001c000853f07ee1f1c3e9843b181a205c65b4005815212c422281bd000a00340548d5f083610746cd8c1102f648146ce8cbb121a1f5c3f395670905111600281c3001a1114241c4511b09111600281c3037a357c006844508ba3672222c5210a3e15d4ab380030fa62412210c7d70fce0fb6006845d08a21ff46b6409d813602742d741c3896202a20ddc7c7264d0026402807c800b003422d800518ba00240028d631fce1fec3ea890d196214840e18d6b22ce30140ae81ba838702a42c09557037734e41858c8a8013001428f851b00121fec3ea880b121a06f465881bb09e106f622d800c83770034210841f180a205c6b54009800a3f9c00441b59a2e3112004c00d08b63172002c5210a3a147c0da84190376125c24a8005001106ee290851f0ff61ffc3ea87cd0806101429f8c2c836b06d43e3872d0ff23f9c0dd41b58a3a147c0da8497092a00142a183f8836b1fec3ea81b50377213448680a90376120c63641bb80a62fa20dac7fb0faa243402980a9012e01ec0da8c1917de1604aab8bff06162fb20dac03f012e1fec3ea81b502ba32841858d44836b2434006881702f61e44662417b88ba003203dc00d182a32fc40b8da6801300242a181bb080900360de87e9001a01ec635817b084a10642138c6d18c2562c5f4417b82f61f8c0da417b801a01ec63581bd0fd2113c638857502f60c4c630417b815201ec0bd8c6d0b0200340de846f28ba43242cb84ab088905ee3f4807b001a31ac0de81b50a42147c21283ed18c2070c2378baa80f706d4006807b038606d403d817b090e11fc00681fd0fd230ac37785210a3e29ec5d58b970a2a2f2a03dc1b5090e11fc03d800d03fa06f43f48c2b0dde148428e869b175a2e645e784f50a2b063c0c88fe5084a368a27ac7e918561f3c3e688190a3a146c28a8cb919a901ee0de807b089e003461587e90076147428d8dad1b5236bc41e95830ccd01ee00681bd0fd2147428d844f1b5a36a441e8515102a20643fc87cd1fce1f146ce841900f635fa006c1bd18561fa428e851b1a02152427a81910a2a205440c87f90f9a3f9c3e7844f037a35fc0068d9c89eb06d40de87e918c211bcab2844f0cc231146388be912ee31b427a90c88a9330ac3f481bd01520fb43728c6d089e31c43e785490f8d1b9661587e90076148428e851f0a36064428a88151036206439687630f9a4de429f8d49081519860da81bd08de13d49ca45498e5a014c4868be90907481462243ed8fd215bc615803b083622141fb41bd985606f4ab187d30f8e1fa4623880d188106f63f48c2b0a3a146c6c68c650322145440c87cd188e32420dac51d0a3615245de83ed150a14845e687e918561bbc0da81bd0dca120c2408a2517b602cc952863f0cc222940c88c408cc31fa42a4851d0a360fb45428c2b0a422f342418a25016606d40de86ef177a1b942408bdb254a18fc3308c40914b147428d85210a922f3423787e90a3a146c28f8bd31af2106427b8da28cc3147428d83ed0a922a14615818f032202a433086d11aa119863f483ef08c117a61808c908a931984245863907da1fa461585210a3a147c28d848114fe28840598b230c1620f42f487cf170a1f1c2a487f9092a319c0c88d988bd3198424085e88cc31fa41f780a9114a11042418461001e161436291f50a120734330892b08fa235e2c286cb0bfe14a42b448a5914a0fb461585210a3629fc05980191441229600c87e907de02a428f851b091a110423088a516521b1491348a5891a1fa41f784410c26118241ecc2b18e206446d643ed81520fb4376c6d103550fb64528483001e12043f483ef01521bbc28e81b5037a1b9428d8ed708c211cc2378441107a110c5de8bdb144a4a9457083ed09c6347c2c084691c390fb628e88a50a3611042408bdb177a02a433886ef0dda1b9427383ed17b9229628e851b0a4249ac5e6486f857213321f6c5b329c1070e0e186f507d920f628e851f0a362f242208bd28fd330ac67480a9089a12cc3f4851d0a36363463290dd1b091fa6ab187e90ffe312c46b8fe71b31203664e88d719210fb637983ec9013161436585ff0d8a1dca3fac5810ca607ce23685c882f705ec0f947e38a42147423f8bac8cb712d4054449d8a7e560440441218cb6048424e4667884a15bc1fb40978836221404b40a98cce02a43f187f5187a113461d8f3f18651fd622d86668fb3147c28d84210fb2148428f87f48ffb559c6ad466781521f8c3338c2f1ada35a479f84511ab5199e3fe87e30cce36b464e804106022032333cd13107a00fc333483d9882344c02086668ffb02a43fe8041183d20362288d8c8ccf15e433347fd9a2615e40548c3b0ccf199cab543138a42147c28d841909e22024406872d0f9a23f2180d3c52acd02a668988a50ae602a401d956907f21f3440c956b1b3202a468988a5007615cc1fc87cd103255ac3e390fb193a0c4c1808d511a5644fc384836304e23352054cd13122e02a42268c91062e3192054cd130ffa245c6ad88a50fc6344c6b4956b103220f44378ccf0152141c34d40a9815211042f4c49f179102a605485e90fc6147428f851b23a62f4c58492ce8ffb357c3fe8d68922f229429092630fd22064ab6490d8a42))) (q (q (ReplayFast.packedGroup 6 0x1b341d381ed0032003c08d821d0136195c3a0847b0342027c05091630bd6249c2ca800283431b1c366821d099e240402189bf04cd026e36386cd043a133c00781d301361d140b189e5011612d401681a1035e097c2ca80030c02173c31c81b5037606f48048173202d06f60de81c386163afa0dec17306163b2a0ddcf3702e63ca20dac1b5135a3ca20dac041007a3afa0d7c3df04421a4416a84d7017506864f281630d8e1b3419384810c02097c4938335096202ea08dc17f02ea067c02581ed0032046c0e989e5034211e419341a18c560b3ca45825e823705fc08d817583da069c0ba804b02f24ed4054417f80a606bc0ae81ed034a05dc0e6804b03561b1c366835d1dae49ac00c800f0cee272425a8049132205fc3b786e1045617d20bfc4b522321182054c9fb02fe3ef474f404b8096340a029c1ed034a3b5c0e684692345012e0d0804b00a60d7405441af9dae07b40b081a5039a11a20d0c1ab0097012c1d38197227e116c25f411b8032003c77786568227006400789508123229c88140538122014c066c71f0b95014e089873500a60c54369811b0e6a0c540668019001e1d745be411b9dae3d9c0f688888227024418a86cf0d9211b48e28091062a1b2432640cd81220c541d38019001e45bc06686cf0d9215fca6a955b094246d47a340cd81220c541d38b09019a2f4425f40cd83da45bc2c191b5037206cc22d86c08123340c8b78019062a014c048871f0d9e1cd4066811321b247441a1875d107e139c0924113862a03340d08735074e024438f801923a24d4c64f855f032e1a8c07c848c819b024402987350dea1bdc19481ed034a073400f8196812302440898315074e1cd40f681431112197c9ea86d2812306bc08d811300a60c541d391d117ce3f2c14a8091061e26940ae87a9299e03340a74091862a014c14a8be7063a0e9c6d8819702f60c5c759913f1c7a3c5c6e982030b1e3cbc048805105c64bc20d7c11302f601f208dd1d10032014c18a811322de0e9c0d0811b02f7065c1958d02823702b41c3807d0236326c36986550d561ae41f482d3032e340c17282db06fa03640bd89df156e2b245628365153d05ee0bd8ae315ce2aec9068aa682f74e443dc87ad02f64d144ee417b835e4504551411b832e44fc22f4113a2de0d8468140a983da0694a3b819680a70c541d383870e6a00648b78c5f00a627fc4f989f1078a065c3dc82db227e1eb4872914113f1014e18a83a7070e1cd48b791d100a62c445828b3503ce1c5c1e481970f720b6c89f87ad21ca45045974053a2de1cd462f8315074e014c58a8a8f1a060d8403d8197227e0cacae4807d161e169ca1b8b0a80f70cbc0cb4053a2de1cd418a83a718be065c89f84bb09ce10b2025c45d0db500363878d1e800f12045d7400589be1042001c581099e15a2000c00319fa000408d80a90b02165c2e181c30002122c007811b0b2e02a42c0800d0a42147428d8451090e12041f08bcc800300040068005000e116c6ab4007800600040028d75015212c400080051afa001c0898c8e800b014c02580051a8a0c2c6364005809601ec00280070227093c21480350a3a147c67b8c090f8e1f443fc87491f72125a025c07b000a001c6508c950096310203dc00500a6001c03780030a3e01ec64c8ca1190a13543d8842904a2044a03dc003000e01bc029807b04961ec4190407b800a014c003806f0006147c03d8d411a8a13543d884290227098c566407b800602a42588112800b001432d8c8b036a014e03d80070006014c6d38c9902f6000c6ca804b18d505ee0018c6b000630243e382ff0f02349c89e866d063a345c65f40538152014c636817b0962366a0bdcca10a7a3f9a029c007038633dc0258052800f000c054817b000e06ec60a8bed17d2311c3e387f91fce12c460841bb8006057467e400782f6000c00680a90a3a001c6a084511a7a315c22e84b11a8e34fc9e18fe6800f001c5f6830b17d1001e00180071932044e1858c6a800f05ec006809d0152114422e84b1000e00fc1858c910602328a003c00d0226003c0218c41000e319a0bdc0a9000a05ec25a8c8b02ba06d662e830b1a7105ee00280a9096a3012090c94d1ee9012eab08c08800b000c006845b1ac5000e0018d090152046c2cb8581000a05ec625807b007e147c28d8bed1956109c2e4812109e208f4025937b101d00160bd8bf700f6109c002417b82f60034625807b007e11440da8003989601ec01f8002836b363c180845d1b5d05ee08d800d0086312c419825b18fe0c2c66f41218236312c03d803f194612f42f4411b800233ba04bc1f7266d01ee0de8ce880a702a428e851f18121f1c3c087f9092e048408d8c5114d60c7419581b4800f000400685210a3a147c2288c470f8e1f4c3fc84970016046c21d802d00c235ba002c51f0a360012001c4250ade147c28d8002800b1f2499340038f920fda000c00100a631b4003884d000a1064003800d02f611440014005800e00040028da70836213439681bb1931014e0038001000a014c04b8da680a7001c290851f0a361064278849d0625001e0008005037a35ac6b1841f08424dc2000c005037a00340008d6307da1f943ea890d19621f6440b8c0480030034228817b000a00043eb87e7000610646d495671b11000e39687c7000e1f5c3f385210a3a) (ReplayFast.packedGroup 6 0x50fc1b7811105be1b34363832f0092083448581650116021c44040498da203ec00a943f07420dbc053812b01360cd419b832f011a19c44308165116a573c0248d87053a27d458c8b0b16421e6ca54412b811a005436686d10d8e198c106801901f601540958679122613cc49580a7287e131c1b783a1009236e490b8b16825719e411e86d10032015407d808d002a1b343638663041a244c279892b098e029ca1f83a11b72485c64b835d0a61029e00a8cd6811b005488886cd0d8e4924294868f01360834368892509660f9415f801901f6118200ac0190029012662f87a31c350056368808d002a4c3c07d805508c2029c3318e130d9a1b1c0a1812b038a11cca3c817702c605740244177866a1002095c5af0091029e00c866305d60054368808d8cf2083433186c70d9a03ec02a8461011a029c0958913087d04ae3318e130962441c07d805508c2083436386cd011a029c9db81f10096026c485832f02ee06ec246943b0a7604ac1d741bb842e05648a485b082ef03ec02a84610d9a023410686c71216112404d832f0cc6384c05381f105be00b421f821702b2101a046c05501f611843318e130d9a1b1c106935d05d617141d2836f0046446404d817708c6110c239846f0902334c332850d0c020f7c0ac931f04c6071c046417788c2008c88c844b0aae17d2095c94b0635015625a805502ee1b3436384a102ca198c02a82e902ee026c19a86cd0d8e128409582ed003a00544ce4177824605da095c1230b121b3436384f28247198c02a85890d9a1b1c106891301360ba43468335041a244c25086550b92251412e405583760b7c02a86630b120834489809b0256048c00e836f0d9a1b1c25a83dd08da000c4df824312f501560bb86631c2606ec095910705be0e941d0836f0b1203ec36686c7070e012c1068671096a0152121c44309bd015600e8015116a113424685eb0eea1dcc23e8f6701b222dc310941313de302c13f833b0b7601520bbc6630b1208340bb41bb8486198c2c4820d02ee198c175836f0b1208340dd42438cc60bac1b78589041a244c0ddc09b089a044207dc0fb06de06ec36686c70cc619e4039846d13d907ce01988f683e31b34363820d07be0cd42f08cd2837719e4331804b01f60e9472782eb06de08342288111013605de495843e824f2714a6c83f316e103ee45a80fb0096198c176845108b6393c153812682c757fc19f41278752198c17486cd0d8e0e1c1068163024e12840bb8663041a19e448941638d9a1b1c331820d05a218bc29186dd0ad2473c24641278cc60bb420682e9028e007407f821703e20cfc6e893570d1a533c20a812681ff0f7c11b40fb8096198c176845108b6393c15382e9003a008c89f8e130d9a1b1c07f848104de03ec1ae84b90b5e19e4121897a81ff198c17682e9003a008c07f8163066a088404d81bb08fe03ec4eb41bb8cc608340bbc48d0cf224aa0b1c35d04bd03fe025866305da114472782a705d2051c00e8e130d9a1b1c106858108da04442b4809b0c5e24ac19381f9091903369a08f36814f24ac221890a80ab2c3c58887e11629012e02581ed0cee263402a86c7111e1a8c054405583da2634025867700aa06ec39a916f23a203340f982450496026c07f80a7243e07fc360817706c20ccc968868f109d03fe02580cd03e607b44c682450496026c36681bb22de015433c80730032003c8e88eef03da20fc0cf8407008602b4037800f09c2058c32b802d06860d84250838f01b23db403e884b0aba1fac07f887e849706ec8b7804b107e07b44c6867700aa0064007929d0356223c8cf8043051a1a8c0b1942706c109160668055009613dc33c80730e6a00648e8824501ea35cc246424583da1cd412293531dae1402122c4e7019a07cc02a804b0cf201cc0dd87350032003c8b791d1048a317c1c28ed119da31d480a8079067109167b38e2321b2114404d812502222aaa0f9c055009619e403986770032003c8e8892b091903360f981bb019907ce0258679037607ca053c1cd0349015602a824503da012c36881bb0032003c8b78677233e223c48d85850bfe076c7a34055848a07b402585850da206ec8b78677014e4a848cf888f2342058c7d684570b4a1a8c02184b505560bec398805515550916376804a84573a7c76582a11d7906ee0dd804b0dda019a101d1a1233e06f6447846883771174033400180020eda0d7c0010699068600090fe82ff0004953417580021dc208dc0010e79028600086f081371b34363821c80cf0284033809b06ba05fc0ba819f03da046c31a824504c211e439f411b80960284033809b02fe05d40cf81ed0032003c492835d048a09840438151064d0286033804b2916012c0ba80670b261c0c36383e480cf026c1ae817500961b1c36681ed099e087405080671d323152033c1ed02fe05d40cf804b0e6a026c36684cf0d8e087405081dd09c20e9c1ae935d0032046c0d0923304c2135c03388a2834307b4270835d26ba003c0458087005a128c4fb411b83da067c02586cd099e1b1c10e80a103ba036427083a706ba4d741c380ad047a1cd400c800f22de474437086910cf2155c2c585a111ca09841eb806f011605747e7884b0966530c43481b5116233c44de8837245651fc5c840a186ba05440a289bf0d221684130409b82fe05d40cf804b0d8e)) (q (ReplayFast.packedGroup 6 0xbc72243b7888611f21dac01b0022212400c9425080d0e9e0b692e2871f0bfc6e1438982f62462154c2a920490e0622c845b063d0df600c889286e73e6c33243678222172a1b2c2b91375019e0308066869f042430f404f8b2e0b8a026c04d009e05fa1a6c44f0dba1b2c052845d0da219221a5c4cf03b50a4e3628292867f0c642ad8a68841308246aa43218642553a19ccd030b32098a19bc59905c50cce2c182e2865301046e0414b807e00f4a0d40f18aae153c171408988b2116c04482b90b06192c3298327056603c4ae38023096a07c40cb40f18b0600548da89450576116422d8089052236c4171858b089a12d42578831135624640a580511a0e1cbc03c852c811300540d9955b0b0646d43258653064e116422d82650112179c1bb80f08113116c22c82650b06192c32983270df612d404480230602065a044c58308b6005422c82651ece0ff48da81b31222192c32983270df6121c691848b09ce01a4480808910c2146449d8db6864f11b41714321aa7e172a18fc2b904c90c6e71e815d1c62232c22689af1cf238f471886431cea39bc7388e7706220c5c7358e7d0966198c0128e131ce6142c9f9400588ee0012189c73b0d450c0610e837309fd0bee36286cb099e235a172c30d126d0656712834f03290b8e2e480150b850b7e3a787610322227a16bd13103a31ae444d407b802a18ac448807b03a2247416a85f70c9e010c0d988d500d20d844b0858114ce13020e8c01503a101ee00a862b0916003c329955b05ae01ecaae8599000605ea03dc2d505ae0054aad8653002a18ac245800f08a608ec03d42d7802a279c16ac2a1098200543158581236a337416b42bfa042109480d419593d6285c1a58a0e816b15dc15184888123116c7348091203212cc807845901224064259845b089a0afc75d8493006e047c0ca9013016a40320cacebb05fe06540c8804920d50afe15f8f54812319c422d84590926113422c90191d76024418b8f5c812340642b9845b1d7639a4809900d006e064404842cf806e064405a42bf9d76047c2498f591c821f747a9803701690aae2de807c854300545338164853b00640074295803227d2149c6cb043909be00c800f0a9a155c46f4263aaf600548fc4251802a1fd211dc0030fea166435d955c846b08d43ab83a11ae508d60258234840f19aca3b8206845300ec01a80411b65082e00a81fb8c0e0f74866807281df070448f40a583f603bc2ef82890d764bfc00d92f9014a03fc03e820b2666012c2b084cd146228e41a989b6841703bc3688d02814b4bfc0fd80ef0bbe0a2435d80a5288e082c133825f124e08a422c8cd30dae16bc91141fb8c9e15fc2ef9447131e00644e58721110503be97f85df288e029428680ef0d96116426040ef8bbe511c97f80a50a1a161c077873f1c5e0a2435d801b047609440fd84f281df00642ef82890d764bfc05280230036511c97c820b0e9a14342c3917301de196436780ff1e8d03be35d804b070231cc22c8e8700fa380474180ef1cd5094697f80a50bbe511c12f873f04c1088e0fb814318ed08562c894f683f7005413041df80323d5a0ddc1e90b660a0479a830d0d3d058e8fb8b110a662bca093c36722b503261498ed081731c540fd406d9daa461c32a406780b611f200ac0150c9e08f4929806d017240bc798863f0522536c4dc884b00ce4eb205cc06d08b6005473a864f20b2192c32985c10b7e122c0078639047a3b147988d1505fe173c0dd8ffc80db193c036848b001e24c438f894508b600540b280b90da501b624385c10b7e0054327806d028a0324043808b18aa07b4245800f1a96058c0168449024e120420992df11a2029c2304163829212049f54127818e3322064c06d0b8216fc00a864f1c5e122c0078d4b0b9e3c6431c816280db494c2df80150c9e122c007823d04a2221c71781652466095c884806d0f36077c10a93b30192049c143828b0e3e0c7a10acd5308c1077e00d80c9024e263c04f846080db01b401180c7042a2f92036ce9702ca0d0c919848b001e221c4d4890103be3a5c884848b00da1204207406d801e19a40368869076a26f401692ef04de0a545c88b7314ea2edc5ab8bbd04c6088a14aca7d10da51fa137c3b5178a2ddc5ca8bbb16b629e45e0914504c704f406e816f02361ee2128c25904b60054327825123624c0432984c10df6012436c42518916003c498864f0b7e3b9c1f28677137d090e226904e802b090c128864f0b7e122c0078639002a194c32580030b9e058a128c2430ca6192c18a8d03032e32bc25f872b227d092e83382971fb909166e98f371e7200d42f9911d0255005600a85da806700cca6540b5816a1d2c9b542438c9e122c00784b51dcd08367659067062e3cda0f8c40911a9071e24083d6837710242b4417792660c9a0b9cea10cd1058e0da8cf102e618da088c1630bb604420b1d20502ba058c02491b082c7160424581110b7e12d40078cd30cee149c31285f4822305742c08159240a21848fc85950c4e122c00785c7073a119422993331556012c245840d0756061c088849100860654437412b8af20fe2088c2910d0a0a4c053c09f25e902360468a3107222ada046c3970711015601182df051d012602480150da2015478c40498cf21b44024805580320152024c0190256026c368820d002a) (ReplayFast.packedGroup 6 0x1bc45a8b33082613dc00c89fd121e0df41fd92d32b922c7c59884b3166e4aec0b7829309de063c0934413836e243c2888b3107f60034a2441b7836e22d459941b7882613dc1be81b709810a4e27b814506fa138c295801913fa243c210890f0aae17fc26286db0e221c8c1c38859162506de27b814509c60ffc20986a90032243c33c8b37036e107c14984390d6e1a0c5898353081d10e633c852b0032243c210c3bb0919107e8cd90da836f0cb433c89fd03d2243c04d81b70c2a24ac57a8b2501ba44da1bec90f0dea1bec381868f0d160df457f8b37253a1b4c0248349081e2c4c268888d160d104e27b890f009613342888b3128921c3c25b868b19a5104657f83c7163d103e30280cf8096033a201d13f143106fe9a481bf030506de15d81b7124a026a0eac5510abe15647a081d487cf098c2ca859301350f8600c83e082ef003c0bb437f8dba0dfc23e437782c60eba19dc5b511750bae97390d6848b07ac0f48a16835b003c4b9848c82c72c242294101936649a2067c397072a133201ac0ed035a180400c856d2a16172c2d384e7009600d41bb804b070e0d0c24692cd06be22dc19d81630c3a296201ac0ed035a00642b6950b01e200d42c1844d08b622d47b3848d259a511c4814035809603b40d686010032172c11e856d2b5a542c0ae80cf048a3d9c5b88e4f006a1f1c3c08377091a065c70982eb063a1434080847711150dde29c943b0179091607681ad0ada180464d80192a1603c411d853b0a721e3c1bb86d2847712349668ece835b03b400a839d002a02240ae834309ce08ec12281ad1bf509160ae86390c9e005411d824506520d0c27383e7035a38221f3c31702561f2c41d85f31d9508ee07680f104760f9c4c38403080b0b24286440381da08ec1f380f12aba10061b7819687cf005432582d304260e2472443a784963ce211dc64f0112033c0ae823b006a1f1c39683a6806b53644e2803507f10e9e11d815d002a06cc044804b002a193c7b386530916393c9d9922d09022dc48c3888b138244ec261887125b508ee07680f1130e511c28640ed847603b400a864f01e205741a184e7063e4f7c7118265035b126c0d642659ba637e41888dc2847703b400a86530c96032c078823b01da193c36d41ad891601a463a8ced00f23b42076c31504fa06b4ad6950b01e21b6c2c0826527be327c96680ed253212320d6d50b074e06b416943a79c46172c1af84e70686169c02584cd07ce100458a87f1074d100649e81e31026140c30e8af687cf012c26685cb0b4e0d0c2738b3706be2c4c0f187f1295d0e9e02584cd0d4a1c4c409885d10b624f441388431ede191430e8aed28762bca1a5c391074d0b66365834a825f04bc16c4033808200ca0e7c1c1039d007e0e6801e805300a4337426f86ba09ba1c9c4e724650e0e6c1821a86fb17fc3d0433587de151a157c2af0c910c062958a7c85b30d74470429b916622aa126c47105b1060e0a18182848f2f64276423f80321d7200fc1c1003d06fe43383350601065675d8195049a091c74e41959d5a08fc75a417f82ba340c0bf858509ce00640ae83670756003c14d805b032a1944884807d243a0df422e860b0bf64bfc77c81be86fb121c0cac4fb0536018400c848d069a161400c829b00c2016c1f386f706ce05740bf84b50ce2139c0ca429b8032003c14d8613069a11d44044195801e0a448dd86031df201f409b8531286a3c847da8f1503290a6e303837c837f19241c3829b155626920bfc61300be201436286cb0ac60f7c36880cb0b0a05740bf88bf0c9105fe2af8663134104fea5b8e68826f04dc45a8ae8826f14ac1c98acb02fe06fc54e804b074a04dc1c1813f14720fce1cb92ba826f10040bf81bf153a00642958aeb13d60e940258a3911da23a4554813722d604fc90c84510ac10e4e0bf81bf153a0e3635d94a2837f05fc295840115d6012c51c81bf027e486490d843515b60fcc0f2c0b323fa47ac95b41bf88022bac0258a39003227ac1cd920682ff012c51c8abd071a2a741c9817f08062b2a0bfc723009628e455e838d153a1004575852b11d6101409f86b9241600644f5925f155205fc56d9225088218d407c847d0ede142400681bf06b61eac2f7417f88022bac0258a39071a2a7492f8aa901661c8c2958405027e1ae4905816d0766079447580df233a4adc0bf85ed0ea643b434186d30fde209449287291aaa026c264800d15bd10160258a39153a0e4c2008aeb240e0fca1c6c38d2a2e2b2a1c6c04b14720e34201c3f30a561004025920328b204fc35c840308821014284440381fa4afa200c04b147214ac475848b0e3e27ac201860900d22b2c38e840f157a0e3460792fb08021f0409f88270d72482c10e800d299e4c8a207c4030813182435d83a518f1101e30483dc8807122c4f5804b14722a74059848115b64adc3aa876708062b941cd8e268807122c4f5804b14722a74059848115b64adc87687bf0c0e1c7c35c86d9070e4bec2014405893e533a201c06915951006200804b072e28e2200d2bb15d10fce00c89ea87db027c02343e182ca010c00780c4878b012c1d7430586160c1475e40c5818a080217bc015129102160428b6d06922ea2172cf291ba610a479a409981320b9417b8f388453005413340959c7a3cb479480950f9d00be1148c591bb6)))) (q (q (q (ReplayFast.packedGroup 6 0xe74065821680731204044804b0c9e192c245871f002a23e443881630da62c241f482d30072085c01a83a903720ee40ad837280730eac2068043030e287a009c00301120054025859904c600e401a8013100a22a466388c5061a531a009c003002a166413180890c9e192c38f848110e2072444d80130036008c79e922c8073193c01c82b300061664131808905ad00e6001859904c600ac00a91b50112193c32588050902114406980c711f22c246f082a71c9200e4177895880730cf44b18d8080070054001845b007220140b940398072000c22d804b091605040d493b3090205a20d4c039035206ce12886c7019506a632786db002a192c00182a705a600ac01c89e7029e050422d8481219219a20a0c0f10096193c325848b001e1c7c00a83ab081a20a4110804302ae01a402d849101960e9462181870b0221c201cc00308b6122c00a8039042e10344148141035211944908be48353122c00a83d9081a116c327871f04c621c458492df17c900e6001845b05aa005440292d70cd1000e00a800305aa00e42cc923102c900e60d4800305aa03c43278015091618e410b83ab134e01a41458f6718be405c73490091e4a00e43ed4003800606a4327871f03660acc0e886d2836706a43278639036640bc98890591ae21f6a0d9c0cb035203c432781b31c6a3d9c03d815102ae1b8a0d9c01513ce06a4327864b0e3e225c924868f08a608740a786b911360b42001c2510d8e032c12886c70e3e192c078848b001e000c2cb8595002a16048da864f2666250c65a90d715560d9480841a98c9e192c38f8583064e1bec0d4809b063d06a600a8ea3128a06a4919887483530054150864f0db61c7c2c183270d761bec75180f10366012c4f381a91bb20acc0dc80551a4906a6327864b00d20dda0b8c4d1074200bc1e9415586be264c0af41358dbe1ba432240a5844a4b32017c607005e22d400c848d0c26029422c8f7882572d142168b56814b006400781fc805f22d401740779d3e093c764402f8c2601dc3038019001e12342278f1b014a47a436e822f0bbe4b0c01785871a9500be03b80190c0e113c24680a50dba4b0c2618f1b23d2177c0078635026a0cac22c845d1d0e05fc3d8802f02aa3d3c1df865d02561f1c3fc934f1e5e37fc127905082ab05fc27386070032123403b844f1e3602948f485df001e18d409a832b08b23a1c39c86070032123403b844f1e3602948f485df001e18d409a80f9065611741a18a270c220cc40d440a58c0e00642468077089e3c6c22c8e8725ae08d405284e702aa02e456889e115422cb4548415589ce0d0c1ad8c750f3a1be2052c0190c0e1164743807725ae08d4246844f1e360cac10983430bda02940b889bd02aa0a64092905685331fb412388691e6a1e542da8b5a82ab533c51340778c0e3a1c00c85ed091a184c22c845d259a01f405c8077014a04dc0aa874d05320abc548838712e90a6614c86d1124505567008d0b15a227845508e83090901de3038e870032184c03e80b9091a4b3422e8459068617b4273817f00ee289c7688e6d05ca0a7c71682f9085a2cb454f40778032181c24692cd08ba0cb41e783d1055e184c2ef815500ed0cb622c91c70da20d6c65742bf857e4092030c06102cd0be65638f11154908d698f817f242d013e2c1804e814b01a405241fd869a11d417d40a5abf600643918613068607f42f6835f22e649dc1ad81f728421b44246823500fa4b3409b80b9014a1c3422c845d124614945488a8d1d5e257a149d2d70eae4b0c67f91108043219415c8021099909961328e0d1c21099620e842920fd049e30b910a81cf039c09b81271f69088e228847c8173012c00c88b5026e2b9c56984ef13d21574991882521da20843b3881f0f5a172c51b81b7159207dc1118265008a278c71380b9024e4adc57180d900de2b649128441094a486c0e593830d46058425784b10e71099630994a32b461344355835b15760d2c559422387220e6c55d838d153506de1cb917e828b003c0a981590116021c280877f113a16ba076c61b0e3211aa031c0630b5d032e07686090b4e0ae447c845b019503b6245800f01da193c0db84870e3e192c11181451e620c44762414581e20512111c0f10916193c38f864b001e40840a2c79b028a1c2c2c086da84431d7c97a41b790ca388c14880f127be00d403d89b908b6194c315848b036e0e4c88441b7801e166400184c0819706dc065871f0db24a7424582630b2e1aec00a81b30b02555c025806906c234942068e4f05220994110808d203618fc7934221919a457c0878311118906de065831f031f1c7c2c086c7064d032e30386130d8a09f436880cb031e198c46b8019069a10fa0c7d02520020be479a416f83064d22077c463256903ae2bb8dd6819f1e0c9e04045916a033c599801913fa2cdc0778b33008a2cac59b84eb065a033c00c89fd03d24c8c41188250f161e9c42b90ed02de2bfc2f7806f020e036406e80eb15ea084c1108a9b070a0d54129416f86923aec98692d4819f2ccc0678b1325f61f04413801913fa01145958567166d033e0b780cf162505be1c381f707a62ccc59b801913fa03be1af835b08222a6a022c04b09ee06dc0a28045162607dc8928223012e43dc54d8a6700f9011626688b51666104c27b840f068603bc0b281b7008a) (ReplayFast.packedGroup 6 0x2f0c0f480fd068600bc369848d178e19c433c867712561f842f2800d1771060e0bb80fd244a12320acc183070e25c40ac4183978651640c184412706127c123418382ee03f42464177803228720acc39714ed03162278f1a80a7031409480870916003c045893300b6494c0f686070902014ca098143045205dc90f405380a604a2062c129010e122c007808b1266016c929801503da1c940488481034e0e1c0ac80d5018a139c605825f1bc20b1a0acc129010e122c007808b132104a60ac81ed0916016c20681290346060c17341a382f2068c02184908307050c245840d02524ed489f82eb0c1e12fa094c05b02b2181c24581a500d22aac06a91b12496446c0c181ff24d654ec30786f50df61a2409491c904a212fa0d2c9a318bd068e0d183a318bd0566245840d075607b439a81a50d7e08fc0bc8158834b120404881ed0c0e0694935846102f2112c2af82ed187d071e9c9900c82b322843d241458c0e0f92031c203144d016e02d81451b7a071a02dc06300b6097a0a9c71f10e10516031805b0c0e295a073c29100c6016c30380e704be08fc71140e78522122c021806300b6071c392800f00de441406284e7015a181c99a807d00d2097c86b80e680c7016c0e382910916003c02f8063008620a4929820302a6056488288c1018a11a424082c90289056602182910c0e122c86c8e23138a5094212841b1006222c2d784771bc1054e22d806380c6181c245860f001e303c17b4063838e016c30382b700d24e3c67c8203084a4c44303805b0522054c43281590b3a0f7202dc1f900b603c4245801507560a44240806283f3016c303886480b7122c00a840d0756071c148800f0086205c11f882901ae24041ea805b0b4a0bac55541c78522098c0e3801504f1071e14882630086122c0fc942504fe0a2c2d7809d050a071a145c29104c6010c245800f018a029c3038bfa850b0a44303822917f624d412f427f8522098c13cc23f03f1098e303849283f3181c511407b811607e4537406380d20f14303848b1ece124c6dc837505162aac03d80632361075e16a81d6846325d4548422f80420592101c8af0686181c70d820304522d141a98b5a8453005496491c8840708c424389bd115e050c1178e1b09160d0c06e822904c6079c1cc827900de438c87688250f7e0f241c3820314f229c453a84eb0f6509e61188487137a08a406e8343091608bc457814304c60e648ca835314f1098e4de8b95171a2e4427581e90a6e20948768107020a01bc8ca8898845308c424389bd115e08bc70d80150c0e0d0c1148b95171a2e4427581e90a6e4cd440f90d722c2084c8f1823b89022e2a114c23101ba121c4de88af1c3600543038343192e4cd486b821304760e1c114806f103a0ac43a98269058108ee0f380dd2a5a1f043ac810700de08a2118c48b1dd108be1a188af1c36005430383dd0c5230843994225a99e2992094c4ad025216ba075c57b01d5017602e82b304f2306a02bc62b080e46d4042805683ab1d5c72b81d525be08c42fe402989ee00a2104c0190be107f6017832083c7012c53641d1a96219020e4c1c5095102ae39b80aa838b16cc2db81368357160c19b41a98a2e35ea0d0c6930d2a1a640d04173861e3b220b4c27f18ea0a0458894b915ba09fa029c0d500a5058e64490a082ab01f4a67412f8d72143a010c0850366172c12d8601116a16041718597289a00bc3c992331336088c2b08020825b3a7c31f8ebe82171c5435091ad0a6904063b6885f1a350366a6e8e9e810b13ec04240a583ce078c4e94085810a098c2ca84b102c600544298019091a1604a26810b044603c400783e7111e5524ad6812f039a036405284b504fa139c228815502e6142c1de8015091a256c06b8291015a03c411e81b505623dec9c5879706f608740d4871104b60404298410b84c6058c00c8015091a029442984b110f2166407884b504fa139c1f38461035615840858a871512275452988cf0522082415a408584fa021405683e7063d042e11d82a4810b12c40b1801510a600640078581289a56b407884b504fa08f427386710b4e05a421a8461091a256c23e81cd038a074c097812d07ce23c40aa80d70522042c12d853124d2021434f86bc821700640b1827d002a003c25884b5086a11842c0944d10a612344ad847d039a074c1f388f1038a055406b8291025a142c36e823d09ce19c42d3815f06861a940da8f7b10b6210c0d4812b021654020d4d4c5118a174c47b4155802a022c06980352a4904b60aa9549009204b20b4c16902e712c425a827d208a40b48248ec3209a047c2ba803f07f21f443b1813303260f9c80f416988a205a4718830b1c7905a62288163002a39a430082850069052e0a58ea482c70d9c2c084b50b9606cc42041419b8e0bfc705410b8c3a1c4c32240e9823e0b3a065c59905c6015e01c82570522032c2bf82b30b96205c12b85dd0b0615fc0018dc500ae042c2b28eea819703a42c1857f054e0b5ca8580398072160c2bf80cb1612492a01cc0390aa20ba404c40e98afe1b6a01cc57f0071032e01c913f097d00e61d286da802744fc0dc400389161c7c00a864f01e2000c04480130072032c24088710222085c1d580e882231c7c32780cb10e2022401a889b0565032e0448015019500e600980030112005401c80cb8222)) (q (ReplayFast.packedGroup 6 0x3fe0fc831901fe0b3a089c06b09f602aa062d43b00d502ae4a1806a8127262c6aa406b8c0e00bc035856d04fa2c02035c02f0126097c0628b01005e024c12f81130c0e266c0358f510bfe183430986c90d9e249c1ef822d02b211e4227845d049a04840e080ab0116089a090c3db078a0abc3a0406b8c0e266c017809304be03142ff860d0096184c961826b00d6188c17885ff0c1a00bc049825f018a168c7108459097d044e0178267012501ae017825f0b46056403592c30dee066416b911b05c246ec1d740c58c26181c01786d103b60b64331899b0c6a0d347d281208127181c30985ff0c1a266c025802f0b96024c03e80c5022604fc22c823508ea0a4c2d18cc3043a188c0bf822902b21c8c17081f5138d04fe04986070b96184c025802f08ba04fc80a8e7906aa0a64590413f8c0e184c22e844f001a024c4cd804b0bda07242da82b5105639dc242879716b618cc8f440938c0e172c309899b009600bc05c813708ba024c1318e69027e39e434e8da51cb1024e22c845d089e118c01781c5046a40546829033209639e423a8093059a4194aba87c70fa610f42eb85d903410b5e31a90c0853b373c1a741e78c0e1b520a5c60700060f7202cc2e705d200749be4015889a016453380150b0626bc481870119b903fe0f380fe80670ca4019814a83ab18e4003805313cd03360da80cd19e24d046cb910a819b033481a40a5853a075203dc29d00f5006600c80a485a70a744c9424580320912110c019044106b600c81ac85a300641f642cf80320cfa166c29d05f5029e00c80a68583006445b42b780323dc2146c29d05190ad600c8726855f0a744e742a5853a23d2023c019008d0a8614e83ba853f00641eb42998032111a145c29d07790a1614e8f4684ff0a744b94279853a1392135c29d1a3d099600c8e4e84c700647414251853a334a11dc019276508b614e890a84530a744d04201853a08020ffc29d135107e600c855a839b006497a41b3853a24520d2c019140100b614e802c834700644ec418f8032277a0c1c01913e505de00c89fe82b30a742b4414f803227320a2c019140504ce00c8a0682570064508412980322812088c0191429043e00c8a0a81ff00644e840fb803228a206bc019141102ce00c8a12813b006450b400b8fa2002c9c2403f807e04cc88687cd0aa61e4483140738032027406b406d8aae10541db4063805e279c99a834080af10949a0405384160032015c35106a604da008c607002244c4a5e820b000600ac00389e68057082c008860716121b6c89886b50d7600ac00183e91936116c00389088057122c20688051a4a279c68140118416012c0298011005601a420481fb0006043c0c787068023014c303801109f20f74009c08502c9004638f86c70022160419340118d8e181c24580fb00a6004c105871f08b6085c07f8c130022006c99a833c80a719e40d9860700e5004e38f860700264722015c48b02520eac97a4013810a06cc16a400f84ca41ec83c84231c15001e2438007041601a470d4007809601a40038b9114c6003c8768825137a00aa007c48100263084003801917222e2c19f800f137a1ccc0038a630056207c8b0882310ae2e541058abf0c0e51fc5c6867f278e569c2d391e3297e2d12009c00714c600645088b9109022e2c95b80b3161602b419f801280572e547b795b909ce51fc9628b8e8027004c01587030dfa189c0a2402b800e2e54105860707ba169c0d993c70056032c5c68111029d004e003862b045a18ac5ca820b0c0e1c7c1ee887300da169c0d993c701961e645c6400f803228448c2823a800f121c00783c1137a006450d8481175e001c27b8158800f003c0258a750032286c02983c1137a2f141a188770f8212045d780df07322c74303871f03ce1d64003820b176e04ac33f81b300c62c24065802b09ce004c25d405380a6082c1e081a31c361c5c0bb800f0032435c0c1821303ce346c3e087b90eb245842438ad114ea001c2408baf01be478c1cc8b57105e2c74105805705a9001e8c280068347003c0d14177801e00640c181770347121c5e24183890e286a0bbc48102ed014e0a1805282ef082c1e08e1b03ce346c38b868f0dea19ec0078487175e22b4037806302e3139c0b240638f7245843de88570e2e082c1e08e1b0c0e1a9c9398062801f05c4216886d0c0e006400781770096303c273871f08a6087435c83012222120420141778c0e4a74584818f025505c61e0820280a7014c8ca415984160f0470d81e707961c7c3038ad102b22d5c8e484d305aa49244f341598f7245843e087b724ae55441ff924916e504ae30386391272303c1ee406384160f0470d842d00c604ac5e28c37176d048e303848b024644c208cc049117103f6303933480c3198c00c835b14d61034785400d80c245cc07e800d116a012ca808a7717120e4481140fd8096006450e811901fa0b3208cc11901fa011208cc8b51786006450e800d177e012c53b838719061da487692b717621d9440887ad00c207dca80817117121acc2e6826b0696450491a826916b22dd416d843506b6446c08c40fd8752018645a8bc3172600340258a772a020fca006c8b502b22e4c39186b9241600340c181cd039607040bb80fd12721234252844112564e0c23e849f00c2057a006c15917261c8c35c893902ee) (ReplayFast.packedGroup 6 0x146818f39005e00f4003400f805e0a44125898306de003a01ec0031e72005443e845b089a3dcc0208e7c800b02d4681802f00160c54832905b08b639f40528f391356065c01e8e09044e2fd43bc88350b1a364c10f835d02ae054489e9477000a077201ec0b51a0600bc832905b08b639f47af80a51d9a3ce401e824f225a10ac67382410eee37746c989190fa615142268de101de413a05acd03005e002c79c8ecd08b639f4830819102ba197405a8242814b02ac22d8e7d1ebe3b3479c800b007a41940f7844d209e41840c0819106750166670805880cf05ec0cb831506c20f3c103405b836a33c403185d51e2e3adc17f8fc6805300a415682a70522002c02d804908b606d467880630baa174c2288fd080b700a402d88b5074a0ea41568387032e2c2489f95c900b2000c2e5807d000602e432381c504490166195805880b7340c01482a7011222d41d482ad052219e436686c700920294033805b100a086a02dc00300ce470c14880b9026e016c152845501923a4c1a9818f03320332064d00b1db1016e555919900b637da033c29100fa46c4555805b00cd02962ab83df045201f45558f250c7e0242044c0030b95016e0058fc91e4a17540f9402981a6000c45a806b09f200a404783d9035a016a014c8b500d6012ca8b929d09f21b6c33c800300d643cc14885cb13360224014845b1c0204b47bd8a33032636aa014c0030b9601f4919802904450226001806b0b96266c87984b50962022403e81b106c200a4195828b0445022600185cb052204b40548f7b08a20a7443d82e50622271a034c0031335018e2ba911f0f21016e111899a8083060482740398b9600d411e8011852218fa003cecb000e3b2c80b830b1e6d002e005820c800f0084003400f86b20f12005cf371d960c4431b8049204d001e18b9066800707ec001864b02960752001c069001e000c105800700164b5c38f81e702f6021425a8234800f18ac38f82930096003c005820b0c0e06ec8da808500720dda001c71f0526002c105808f17d606fc0dd87b50006001a007c06900160a4c392820b001e05940258beb00b60ebc62f871f0d76114c808838b0d1e1e6a007c00b0022082c303800f011e017c0eb95b7046e05bc2ac88d4801f010410d800e8083002c10581ab05aa43f496b824c801f0594105800b0082003c80882030b7a075cadb92d7242d01060b2806f00b603da007c20b0e4a533c0a682d501fa02942408c210081002e031800f0016085c04484b505260684091809881130224007800b042e11340318dd10022181c4794089801e002c0b8404189ce3a6a005c00f041601bc00580410112082c034808f001e004430381528017082c06481370e4a01a4037800f05260e1c0058aab04063a4c3cf823f0e2a12048bf818f0a5e2b02005c00f01120a44037809107de004410586070902118400580e6819301f4044820b00d2023c00780110c0e03240a9caab0286435c8d887430dea07c2064c20b00de003c0204089801e1c94008820b0c0e18e4031808900de016c0a980f7053623243cd9357068e024406487da81ef082c3928137152203dc54c84ef030d054e1058725001e018c044805b0096133403784e702a604dc07b8a99030f1c5429784811525054e008880103ea0652044c00f042e059425a800f1a05018e001820b001e01a41018063042e01bc0204063802a0222007c20b13ce001c001820b00d2003c0258293075e0e1c39280110c0e03f403e81b91b7208c2007c20b13ce001c10595b702a6279c0318481030e0d14007885505fe236a0c3c06306860b1c240820b13ce0cbc03195b702a6004430382b319c2380415b83f119521432031c29300c6068409140638416279c0a1806282a7082c4f3829309b2012c0478151090256dc14f806302ae181c189873b0e7e198c0a9818685270044303831e84c70a84961408982ca022410b424d8cd2001a11fc4e728e204dc92484ef2b7d036e06d81068473116c2604029a58600a405f4235a63e001a0fcc9b506160b1a0e3c5ad0cfa503a0b1d5b50d2e2e0a073c44f08a2124c226844f1ed6114480980911d76266472082ff062e0c4473f8e8900923a02005c04100ce002c04883ef0c0e3dac75d83350fa2039c3ee81f90c7d039e75d8df709b2024403380c90082039c4b493950aae167ca24844a81cf1d443b1846712fe49fa005c09107de181c7b580c91bc23aec073816308ce064419a800b11a5039e6fb805f09b2001c11c85570896171461f40c9807625ba033c041012237dc021883300ce201407381c680cf11441268df7008620cc020823501aa0f842738a1f100a20a44cd823f02f2019c36e933328c601f406442359bee010c4198041046909366fb8043106601046fb91d1046b20a411d8291100a02440e3c3ef00fa402c49f4041893601ac6fb8091046a3c9402085cb0c72039c22881c7202d08d679285cb0c7201ac249809100821f6c80b409181224022113c23d002a0aaa0fcc80103eb06442fc41df89ee251a0edc6eb0a05074e67281df28c501ce02180728073160401c400583a600120e4c8c1014d03160628dd88377181c8e441a18c0e52f2064c06b0191066627781ba80cb00bc46a4037806e0b7a002c065000905f693a837882b30d0c01a82c681eb03d46b9413f82fa22c2090c8c12115))) (q (q (ReplayFast.packedGroup 6 0x2b1c02584ef27362a7c0018a8f00d601fc01fc387007e023203fcabf116a2b1c0c7813701ce01fca4f86e7017213bc8ad8d210112012c51881c70ce619d40018a8f103e1eb446c88dd204a0e9455b816d0d0e0db203fc137031e2afc45a8ac7009628c40398ac309de456c410876715560c24187870515022b12039c0b9026e039c55f88b5158e13bc0c7915b1046215c0f48089278e05cc47140719db601a2036c4ef0b66516434f83870fe1010e03880da807f09cc158402d8ba21ab4894402780d6002a00dd1b121ae012458440178b72045a000c1e3002e05ac0c28b870396070400d86b900022e84a24870f0dea482c1354001813a2d3c06e83b3025e030c45a8ba70e3209140138b6f05ba04f40008323023604dc1a1881f27f606ca013c09d169e0374061861d116a2e9c38c8245172a13a49528093026e01bc1ae815e803722d4035801b1742127ca2484f70e1e09e433c8b08803722d45d3809d0186130c00d8b9525d2105c5ce401b916a2e9c04e80c308822e749748b94802f030c45a8ba70e32091404e8989130a47d48839225086a2e7406f861b01da47f40f287f70fde1fcc00b8b150eb621145a78bb3093e2e1c5d083b302da4ba40ba813b0272132c05081350d5e1ac4082954d230a15ac89480b1015e16ac013400385220534016803f09ee13ec035806900163d9c67a807f000636e4096801b0a1a0bd4249401b805a13ec035803f00d203e46a9800b000636e4096846319ea0c0c17f8f5f096a0252001c03f005a13ec0358f6700d213dc148800301ea0204144801b014601b201fc02d007e0a4427b804300d2027c039814d0802020607a828680ff073c1ba80f480e7010c0168069007e027c22d814d052212c4060807304ca230c0168291029a116c01f804309ee01a4042809f096201cc053845100fe056c1a1823b07d2044c273850d01f211dc0be86c302b2134451386cd04c20d7424c407f84ca4c3c053823b07d2468c3a2837f0d9a059a039c19f03da230406881dd051603e41b7817c807f00b427d8291022600b40a5808521b2116c4e2800b01b206d40a684f7096201a404084630f22047c3e3803f0e5a062411d807329b2459c44586cd0d8e059a021c4fb005b0a4408e81130016025c021814d076a0464090802d013e03645fd82f5061e0e9c024807e8243008c10082648233047404b8291008605440ab84e10096129a04bc291023a05343c9812104ca054c0aa816308a247d45f280970231058e22d811c82ab08e408e4153823a048414882d10982053408e81210f260a44168845104ca4c3c1f4823b2466250c366806906fe4f940b384b909b608720a6c11310ca388c04f8291029a07240e6804308a207b48e881a7111e06f40bc8069106620e20a6c14d0f2623c40a6811310ca0a4422d831502ca00847008265015229ac539835d228601f478f839b072a28c20a6c1130522219402586db010a0aa427d927704ca139c11581250152288c535835d01e5047608e814b8522007208ec11d0156219208ec0ab0296008467a800b0092239c096811d029a33e401f82ff29c90536259803d0546064479781a909fa1134796403d807a39ca0a5c0ab19ea124c00582912bf60f146dc82f5025b3c8c1518e6681033cbc14b8fd280ff3864791404d87ea1f443a4818d03160204026807e824b0bd4183830b1e4e01247914123a3d201a208bc1c50171000e00181d2801b000c0064111800607f200cc003003102e600180b8808b000c02240fd8006549207dc0031205020e001808281ef000cad640f380060492077c003022d039e00182bc81af000c1c240d3800655fa067c003285903360018b4c8193000c08840c380062ea205fc003174902f60018b668177000c07d40b58006035a052c003168101860018b62808f000c528404180062e7a01ec041002a00f473c4041896a00f41178e78807b39dc25a8459007a0c7c71e830b1cd2123c22c800b089a0c6c738886b08c601240678e66807b059422d8459063e0ff422688b51a1601a401e84b30f26142c91985a70b12012405d8041008e0d740308a2f1eea098c14180be80c311f4318862d04a1011e00183430b4e3c3409284dd048e533c11985b50f2e2ad2020c26100fa212c78694ce807b169c0fb835f06b6025c0308f1b02aa212a01cc3170009007645a8003062a012c0358c9b003a0ff46818197007202f41e293ad0de60dc401e817b06ba201c2e581ad0c8e01f42868239070a058c09b403d800603fc034834300d644f425d84e70a1a03cc0238db902d2011201cc9970e460d6c289401d897e340c00e8039272e065a01cc4c1098613542608035000e32bc0bd83891b260c7403e8786803b065c681829d005e141c008c44100d1001e0cb8003000e003c002831519d6340c7cb802f084e10740058d931b9a172c01a95ad01e20a440088e9f003a114415381d901850076017806519c20acc011801d05d20a3c7db91868023000c6758007001e3e5c6818005084e00e46e6400f8006508c6814007800a33ac3238d03085210947cb815d1b9900160038005032e0c54681800f0022057432e4011805e3ce4292824b0e1212fa007c0050981001e0029037032e0c546818f39011208f412d8e09000e003c213905a801f40dc0088034800f08f4017800b01ca39f40079340800b) (ReplayFast.packedGroup 6 0x2419c825c809f00244e38311021900f601d8003001200f40b28085160100f600483051bee3aec188908f204a10a4618403b8092007e6818007000600246758f9700724d0403b823d001200e47cb915f0bba555a004c01f0702017c01d803d0042000c004805b2682007c027405f82ba00f2027c2bf009e0c44764405b803e3afc188901a809f007c15f83111d7e1094762403d803e0c143d7403b862a007e01d845b0076007c02484590012002c01e8e3103021134761403d8966000c17f803d1ff63ffc074844d1ff1007e01d845b003e00ea023c45919c201ca00fc4590012002c01c8e31089a060400f403b809e00ec0ae819719e2212c010813f008d013e08980030012002c0da857704221df43c28049036a001c1fb8cea808f000c00493408077000c004863f0075010661f82f306163ae201dc1c3012100d60728e30803f3b0c18b904e801308f4004801f0082000404783511d760c448038d03261e30fa004c23d001205fc0554009803e08f4020800100060024159803500760d4480a401f808e002400f804f00b308f4a83805f112a016c017805880b700bc15c809b032d007e02f823d009e09b4020937700960b2439f88bd003e02a2027c02f047a000c11380090016011c02780530092016a029c02f063d013e0ab8066808f01f4010800e8083083c11e80412a2e035a020c23d011e022403e805f2bf631cc458403b847a035a00cc3c327220062004c23d001200d611e8088804b22d4023807500762d3c027838700820eb452583a5011a0514066871902da07a4001806b006a00945a285b309de510c1928823103e2ce442b87ad06ba006c0ef8b47120e014c0cd933906d22d2433880cb00d2118c10284411de1014e01d8075019a011c0a281e9169e13bca21882310ae16cc38c8b47120e0c3c99c404f807601d40358041057200ec0278075008202b4023808d00d600d401282b1009643cc134937f14960e442e68b4923ea4e0c36d81090382072c25882d302c1013e03a803b008201ac01a802500a6013c59c40538076011c04080cd028a1a041a48b450b66527a027c2b104f60d7413782511601011e01d8075169500ee45a803b01022d9201dc04b009e0d4c023806d0bc61f04413886300761c6c0348a4d16a656e403f8b54809f012c5ab803b86a60f0407f80470e36000c2d98053072e516c3e08827009e04cc4968929133e07442cd803a80a71eec527404780a6012c0234053817a22d40308035004a0e5c8bf8052811b02945a181a5116a2cfc0f4807516760d4c1408b3c810302040258a52810301d45a7839716b601d45a7806d017a516495d952b09d214445ae8b5f16c201fe220926480eb1c8c01a923b004901b601a802500da000c4b283a92a9101b608780b50e2605141a9804b029e516c3e088270252013e27787b28083000c5764035847a010401a83a924ee00d2020c003004a013c020800312ca01e4577404f92ca07a40f083b115e501060018af712ca0114012919115e2010423f8af28083000c0228af7004a2bbc1aa8280806b00d402088b502650106000804f006a2d5c012804116b616d41ab93a108fe2d42027c041006a000c01280790b6e013c036806b15e60354044807d1c0a48c426c8557290d01b68e8804f808200942db8035000622d45798a4f005202246e44041806a22d403040358002009401a800d07d602f201ac001006a01040258a4d0f76294a020c00106a2009201ac001004a0d4400080350a5601a4012886310da14440208b5508822d6c9328b52808307ac38e80790b6e20b4109807e806b0004094804b029e06dc0874025804a22d45524025804a00040d180b9026e14ac035806d15410096a8b80031515005645a80150082000c0178035089a116c044804f066608f42ca83e311e5005601a8015045e160c00a80fd006a00940cb8073a27e12ea012c02f009e065c01a802519c211542a54035808603dc017803508b60ae40448085074a24bc0cb4035806a010e0428d028083160c00a80fc807f03ac108403b83b60402015c02b0001009e17f8e0e8003039c04488b5007e000c0408001019e0d5401380bf12f225f45c8807900e6084cacb878d0f16216c423803b0c81009e0008081007e039c01381e906aa4f1ca4f8431050219ec1ff92cf0081009e07380810002009c0f4803f06aa4f1c45a8b8d0086004600892648087000c5858b8f0a2200a44ab8a6280770d5432286eb0c2e18642be86a0804f07a401f8355116a033c0018535104620943ef878b21da009c01d8043001a259c4b5939d0dd6185c30c857d0215010e03c84ef0865009e45a8026807707a40218355278e01d40818253020e461401d80dd011a527c21883c70cfa102c880821480eb01e403a808d801a049c9ce4001972a000c0738081116a2e9c01f81e901861c641cf807929822d3c5ce863501f2000439a8b1480032e740008ba301861c645368d4f2b7243c49d291ed104602c437486170fbe141421a847d07fe018c2174081813a04ac45a80b30006060c064803f06aa1cd407f828080ff022403e407380fa00fe09b818f01722afc04480e7116a01ac56384ef2736456c54f8823103e000c42b87ad151e01cc561804b146201fc4c081150dce0d0c555911b05b600fc812836b074a2ada03fc0b9031e04dc55f80e7116a)) (q (ReplayFast.packedGroup 6 0x2c000800500120d74020803b00a610ac001803d0c7615ac0148017001a004c0078023004a06bc2d48011005a001a004c0030116021c0a8804100d200a40048437051a052413f4009800600fc0308032800b000400180050012005401c804100760124213802a8013099c002c001000600e40048027000a00aa004c0030002010401c806f007a01ac005825f00a6084c34e863b004e006c00f819d00b5000600180010686139c01e8045009600d2000c0030086139c0298009006e000400c4037800200da00ec001003901160008168807f0004110403d8002011201ac001058100ce00084cc8063000406b402f8002317a015c001192d00a6000879a804f0004a09402580022bea011c0011641007e0008b14803700040bb4017800223fa009c00111f5003e0008294801b0004585400780022c6a002c0150082012420c8427005e00ecabc825926ad000600783a9000a005c044805300260d0c000883f23a2139c0794001802600141b08089001e006c1c38007001a014c2da882b0226002c31d8343002e00ec12480011a86050c0778061054e3d8c012400f800a02240298113007e007c00782b88037545c1c38005000e23bc01f8017007600c4044805302260034005863d0ad6013c000804b2a5a03bc3e08061015a116c3b5804d0091005e0098113000a022400b807d100a01641594017aa2e001400388ef00de0224029800d00260d0c000804b0f1203bc0568060800f004c002808900a6045c0e28017017601e4003803a8027001401c95170055003e06a80ef032600f2003c15d000a02240298041022e10941138048800b001c002800f002600840428581018e114466e807b01f601a2007c007002a00140078111062a0a9c228801a801f003c003401b852201240da800b03b2018a002c00700360014009c0210025001611e80070036340c12b811101e203dc00a803f009200cc002819700764454028806519c21f1c01182e90f02015c10c401b800e006c13e83e70571006e00d800704b603c407b809902260acc67088d505d2051c02a805f18a9006e003825b01a603dc0428b010132044c670801b05d1001e003803f0522009c0298113008e002c2b58291009206d41fb87cb107600d42289103005100d6024803f047a0a4401a89991c05011e0038053008e00ec033842b096a0102023c007007e0a4402380278966009c01e844d08b600a40748034808f01c40298049084a0574020400780e200fc11e8005062a065c003804700760984336802700e6012422d805d097501ce01886ff0f8e1f443fc87490262130c9619135005d011e0298113000e065c18a800500e208f412a80330b1e057402086971a5e012425d845b0e120aca003c197062a01c4029800708b6011c01d8261085601740204047800e116c0cb807102ba011a038c03f1a06049401c406d809200ec52a8032804b048c012400980121f0a033c00905c9018600494e480ab0aec02a405f90a2009202dcde30049015e15d8ce280a7002479a404f801231ea024c0091e5101060048f30807f002474f403d80123cca01dc0091ba500e60048f24806b002471e403380123c0a017c0091e5500a60048f2c804f0024797401f80123c9a00cc003182d00260898009003e0102004c003004e002406b80348013006401f8021003e002401a83bf049e0e3a00cc02f004e00a400c803f007200cc01a40398042000c00f84fb00e207e46cf401988b60acc004801904ea00fc2c484b500720f341fe81fe80730acc13b827504e6009c00f86c70d9a0d8414282cb045900660048db1056609a400a8387004e0d0c00f80251362065c22684b51a16006406280008033000c108877d0e9e1ddc3e9802701721874004915500321ee48b082c505864a2c01e80e10a5a00ea01bc0450b662c540bb952b28b22c9c23f8082804f0024013805b04cd009e0138035803e065c01088b08067000c004803327ae1df43c285710b4e007c678800b1c02039401a8db4805f007c0544027805e0124001823d006e00e402b8026806f000c004803327ae1df43c2801f181233c201ac01f19e2002c42592e1006900be22d823d0012000c6d893d70eee1df43bd87d3107600dc17f802f000615c40058e31089a22d41048ec2806f007c0018e671d7200dc7ff4049847a0124001800900664f5c3be8785003e33c46048f60809312d401fc01f032d00e600f80090281009e00f8009004e372a00fc039003e4ccc0248d02803f007c22d802f063e012401c803f062a0f341e78003003e00540048f970c8e093c896877d06b61d1c103811701c6246201fc039003e005400488c68073007c22d801f00720c5425a80ab063d00e60248d03005e00e4001801f002a00241b08db1070600fc3bb8781063a007c00a80091f2e191c68b8388807300e422d801e807300e400f80150012014c1334039803e012422d801f002a002413382610cda12ec001801f002a0024133802f047a36c401f877721f60984195805d078a013c1b1800b00723adc1388e3080bb0caca3b802f00ba1014159404f86de155201ec0dd01c202da01dcdbf1a6a36ea00fc0090076000c01e802f003e0084027823d00fa270c8b2831105f9013e01d803d005e007c0108f6b001200cc00182110efa1e14027805f06223b246e18c091d7d017e0018daa80b7) (q (ReplayFast.packedGroup 1 0x57a40008003005e00e400380210039001e0008003000b00c40294001916a08f400080050012001c00a802104ae0124020803b22ee109c036400780d6) (ReplayFast.packedGroup 0 0x1800100e2007401080048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29987 : (runProg 6 (evenMask 217) (s29987,get4 s29987 0) p29987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h74 h76 h82 h88 h90 h100 h102 h104 h106 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u126 (R u106 (R u102 Z2391 102) 106) 126)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R (R Z7498 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4801,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1770,Z5988,Z1770,Z1770⟩,⟨(R u126 Z2788 126),(R (R Z6801 u24 24) u88 88),(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨(R Z167 u12 12),Z3988,Z7604,(R Z167 u12 12)⟩,⟨Z1064,Z5178,Z1064,Z1064⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3025 63),Z6971,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4276 u100 100),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1297 26),(R Z5350 u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2304,(R (R (R Z6387 u24 24) u88 88) u110 110),Z2304,Z2304⟩,⟨(R u127 Z3256 127),(R Z7172 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4542,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,(R Z5653 u100 100),Z1496,Z1496⟩,⟨(R u113 Z2569 113),Z6596,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,(R (R Z7268 u82 82) u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R (R Z7517 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z948,Z4879,Z948,Z948⟩,⟨Z1827,(R Z6036 u82 82),Z1827,Z1827⟩,⟨(R u63 Z2823 63),Z6848,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4044 u124 124),(R Z7656 u110 110),(R u65 Z227 65)⟩,⟨Z1094,(R Z5212 u100 100),Z1094,Z1094⟩,⟨(R u106 Z2112 106),(R Z6223 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3093,(R (R Z7040 u74 74) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z426 1),(R Z4330 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1355,(R (R Z5380 u100 100) u124 124),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6416,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7197 u82 82),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z711,Z4632,Z711,Z711⟩,⟨(R u126 Z1530 126),(R Z5741 u124 124),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2635 113),Z6672,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3564,(R (R Z7307 u24 24) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R (R Z7537 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z973,(R Z5078 u100 100),Z973,Z973⟩,⟨(R u102 Z1899 102),(R (R Z6103 u74 74) u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6905 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z276,Z4168,(R Z7763 u110 110),Z276⟩,⟨(R Z1150 u24 24),Z5260,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z6276,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R u127 Z3165 127),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4448,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1393,Z5451,Z1393,Z1393⟩,⟨(R u49 Z2510 49),Z6475,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,(R Z7218 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z742 79),Z4712,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,(R (R Z5781 u100 100) u124 124),Z1606,Z1606⟩,⟨Z2686,(R (R Z6731 u74 74) u82 82),Z2686,Z2686⟩,⟨Z3618,Z7389,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u65 Z118 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5136 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6135 u74 74),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u113 Z2946 113),Z6936,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4214 u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1274,Z5303,Z1274,Z1274⟩,⟨Z2238,(R (R Z6356 u24 24) u88 88),Z2238,Z2238⟩,⟨(R u63 Z3233 63),(R Z7115 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4502,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5501 u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2535 113),Z6548,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,(R Z7243 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z760 15),(R Z4774 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5869 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6761 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3656,Z7423,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R (R Z7502 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4810,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,⟨(R u126 Z2794 126),(R (R Z6805 u24 24) u88 88),(R u126 Z2794 126),(R u126 Z2794 126)⟩⟩,⟨⟨(R u76 Z178 76),Z4008,(R Z7627 u110 110),(R u76 Z178 76)⟩,⟨Z1071,(R Z5190 u124 124),Z1071,Z1071⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6194 u82 82),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z3057 127),Z6981,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4294,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1301 26),(R Z5361 u124 124),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2342 u110 110),(R (R Z6391 u24 24) u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3260 127),(R Z7180 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R Z4547 u124 124),Z671,Z671⟩,⟨(R u26 Z1501 26),(R Z5669 u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2575 113),Z6611,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,(R Z7281 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R (R Z7521 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z952,(R Z4901 u124 124),Z952,Z952⟩,⟨Z1834,(R (R Z6046 u24 24) u88 88),Z1834,Z1834⟩,⟨(R u127 Z2840 127),Z6875,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4128,Z7679,(R u65 Z239 65)⟩,⟨Z1111,(R Z5220 u124 124),Z1111,Z1111⟩,⟨(R u106 Z2119 106),Z6236,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3097,(R (R Z7047 u74 74) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z450 65),Z4353,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,Z5404,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6432,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4644 u124 124),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u126 Z1541 126),(R Z5750 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2652,Z6683,Z2652,Z2652⟩,⟨Z3577,(R (R Z7311 u24 24) u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3829,(R (R (R Z7542 u24 24) u88 88) u110 110),(R (R Z87 u74 74) u82 82)⟩,⟨Z980,(R Z5086 u124 124),Z980,Z980⟩,⟨(R u102 Z1907 102),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2886,(R Z6909 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u102 Z286 102),Z4176,Z7773,(R u102 Z286 102)⟩,⟨Z1167,Z5265,Z1167,Z1167⟩,⟨Z2198,Z6292,Z2198,Z2198⟩,⟨(R u126 Z3212 126),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4462 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1398 26),Z5459,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2518 49),Z6492,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,(R (R Z7223 u82 82) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),(R Z4724 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1630 u24 24),Z5824,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6739 u74 74),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3633,(R (R Z7399 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,Z7567,(R u65 Z129 65)⟩,⟨Z1023,Z5144,Z1023,Z1023⟩,⟨(R Z1999 u40 40),(R Z6148 u74 74),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2955 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4245 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),(R Z5308 u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2247,(R (R Z6363 u24 24) u88 88),Z2247,Z2247⟩,⟨(R u63 Z3238 63),(R Z7134 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R Z4514 u100 100),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1468,(R Z5598 u100 100),Z1468,Z1468⟩,⟨(R u113 Z2540 113),(R Z6555 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,(R Z7248 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z767 15),Z4781,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5959 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),Z6768,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3666,Z7450,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R (R Z7507 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z887,(R Z4849 u100 100),Z887,Z887⟩,⟨(R Z1813 u100 100),Z6007,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2798 102),Z6815,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z200 1),Z4026,(R Z7639 u110 110),(R u1 Z200 1)⟩,⟨Z1076,(R Z5198 u100 100),Z1076,Z1076⟩,⟨Z2095,(R Z6203 u82 82),Z2095,Z2095⟩,⟨(R Z3068 u124 124),Z6998,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z390,Z4304,Z390,Z390⟩,⟨(R u26 Z1305 26),Z5369,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2352,(R (R Z6398 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3264,(R Z7185 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z689,(R Z4572 u100 100),Z689,Z689⟩,⟨(R u26 Z1506 26),(R Z5713 u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2610 49),Z6623,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,(R Z7285 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u1 Z37 1)⟩,⟨Z962,Z5062,Z962,Z962⟩,⟨(R Z1843 u40 40),Z6068,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u127 Z2849 127),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z258,Z4144,(R Z7723 u110 110),Z258⟩,⟨(R (R Z1124 u82 82) u88 88),Z5243,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u106 Z2165 106),Z6255,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u63 Z3139 63),(R (R Z7052 u74 74) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u26 Z476 26),Z4358,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1375,Z5409,Z1375,Z1375⟩,⟨(R Z2476 u40 40),Z6442,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3320,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),Z4684,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5765 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2659,(R Z6713 u74 74),Z2659,Z2659⟩,⟨Z3593,(R (R Z7318 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R (R Z7554 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z990,Z5099,Z990,Z990⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6119 u74 74),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u104 Z2899 104),(R Z6914 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4184 u124 124),Z7795,(R u102 Z291 102)⟩,⟨(R Z1176 u88 88),(R Z5273 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2210,Z6314,Z2210,Z2210⟩,⟨(R u126 Z3221 126),(R Z7097 u74 74),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4474 u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u26 Z1405 26),(R Z5465 u100 100),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2527 113),(R Z6519 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R Z7227 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),Z4764,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1651,(R Z5833 u124 124),Z1651,Z1651⟩,⟨(R u49 Z2705 49),(R Z6748 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3641,(R (R Z7403 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z147,Z3886,Z7577,Z147⟩,⟨Z1048,(R Z5151 u100 100),Z1048,Z1048⟩,⟨(R u104 Z2006 104),(R Z6163 u74 74),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2965,(R (R Z6951 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z4254,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1289 26),Z5319,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6368 u24 24) u88 88),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3247 63),(R Z7149 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4524,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1479,(R Z5611 u100 100),Z1479,Z1479⟩,⟨(R u49 Z2545 49),Z6572,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3464,(R Z7257 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z787 79),Z4787,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5968,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2776 u38 38),Z6784,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3683,Z7481,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R (R Z7511 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z938,(R Z4862 u100 100),Z938,Z938⟩,⟨Z1820,Z6019,Z1820,Z1820⟩,⟨(R u63 Z2811 63),Z6826,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4034,Z7643,(R u1 Z213 1)⟩,⟨Z1084,Z5204,Z1084,Z1084⟩,⟨(R Z2107 u42 42),(R Z6215 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3086,(R Z7027 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R Z400 u88 88),Z4322,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1310 26),(R Z5376 u100 100),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2401,Z6406,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7190 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z693,(R Z4580 u100 100),Z693,Z693⟩,⟨Z1514,Z5727,Z1514,Z1514⟩,⟨(R u113 Z2624 113),(R Z6659 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3540,(R Z7290 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,(R (R Z7533 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z967,(R Z5071 u124 124),Z967,Z967⟩,⟨(R Z1892 u38 38),Z6084,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,(R Z6899 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R Z271 u38 38),(R Z4152 u100 100),Z7739,(R Z271 u38 38)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5248 u100 100),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z6264,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4426,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1388,Z5432,Z1388,Z1388⟩,⟨(R u104 Z2497 104),Z6455,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3325,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),Z4696,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5776 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2667,Z6722,Z2667,Z2667⟩,⟨Z3614,Z7340,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R (R Z7559 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1006,Z5127,Z1006,Z1006⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6126 u74 74),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2929 49),Z6920,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z300,Z4209,Z300,Z300⟩,⟨Z1181,Z5289,Z1181,Z1181⟩,⟨Z2224,(R (R Z6350 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u126 (R Z3227 u110 110) 126),(R Z7105 u74 74),(R u126 (R Z3227 u110 110) 126),(R u126 (R Z3227 u110 110) 126)⟩⟩,⟨⟨(R u76 Z609 76),Z4490,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1425,(R Z5470 u100 100),Z1425,Z1425⟩,⟨(R u113 Z2531 113),Z6536,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R (R Z7234 u82 82) u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z754 79),Z4769,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1656 u88 88),(R Z5860 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2717 49),(R Z6753 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3647,(R (R Z7408 u24 24) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z160,Z3980,Z7588,Z160⟩,⟨Z1057,(R (R Z5155 u100 100) u124 124),Z1057,Z1057⟩,⟨(R u104 Z2013 104),(R Z6176 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u126 (R u106 Z3008 106) 126),(R (R Z6956 u24 24) u88 88),(R u126 (R u106 Z3008 106) 126),(R u126 (R u106 Z3008 106) 126)⟩⟩,⟨⟨(R u79 Z346 79),Z4272,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1293 26),Z5341,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u76 Z2275 76),(R (R Z6380 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3251 127),(R Z7165 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4537,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,Z5639,Z1490,Z1490⟩,⟨(R u49 Z2549 49),(R Z6587 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R Z7263 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4794,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5976 u24 24) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u126 Z2781 126),(R (R Z6795 u24 24) u88 88),(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3697,(R (R Z7493 u24 24) u88 88),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R (R Z7499 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4802,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1786,Z5990,Z1786,Z1786⟩,⟨(R u102 Z2789 102),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u76 Z172 76),Z4002,(R Z7623 u110 110),(R u76 Z172 76)⟩,⟨Z1065,(R Z5181 u124 124),Z1065,Z1065⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6184 u82 82),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z3031 63),Z6973,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4282,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1298 26),Z5352,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2312,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2312,Z2312⟩,⟨(R u127 Z3257 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4544,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,Z5659,Z1497,Z1497⟩,⟨(R u113 Z2570 113),Z6598,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3500,(R Z7271 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u65 Z28 65)⟩,⟨Z949,(R Z4881 u124 124),Z949,Z949⟩,⟨Z1828,Z6040,Z1828,Z1828⟩,⟨(R u63 Z2826 63),Z6851,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4125,Z7657,(R u65 Z232 65)⟩,⟨Z1095,Z5217,Z1095,Z1095⟩,⟨(R u106 Z2113 106),(R Z6227 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3094,(R (R Z7041 u74 74) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),(R Z4332 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z5393,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6420,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4634,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1534,(R Z5745 u124 124),Z1534,Z1534⟩,⟨(R u113 Z2636 113),(R Z6675 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,(R (R Z7308 u24 24) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R (R Z7538 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z974,Z5080,Z974,Z974⟩,⟨(R u102 Z1900 102),(R (R Z6104 u74 74) u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6906 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z277 102),Z4170,Z7766,(R u102 Z277 102)⟩,⟨(R Z1151 u24 24),Z5262,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2189,(R Z6280 u110 110),Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4452,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R Z5452 u124 124),Z1394,Z1394⟩,⟨(R u49 Z2511 49),Z6476,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z7219 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),(R Z4714 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1627 u24 24),(R Z5783 u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R (R Z6734 u24 24) u74 74) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3619,(R Z7392 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R (R Z7564 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R Z1020 u82 82),(R Z5138 u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1977,(R Z6136 u74 74),Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6937,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4232,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1277,Z5304,Z1277,Z1277⟩,⟨Z2240,(R (R Z6359 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u63 Z3234 63),(R Z7123 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z4506 u124 124),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1447,Z5503,Z1447,Z1447⟩,⟨(R u113 Z2536 113),Z6551,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,(R Z7245 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z761 15),Z4776,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5874,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6763 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,Z7432,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R (R Z7503 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4811 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1791,Z5996,Z1791,Z1791⟩,⟨(R u102 Z2795 102),Z6808,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4010 u100 100),Z7631,(R u76 Z181 76)⟩,⟨Z1072,Z5193,Z1072,Z1072⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6195 u82 82),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3061 127),Z6987,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z380,Z4298,Z380,Z380⟩,⟨(R u26 Z1302 26),(R Z5363 u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2343 u110 110),(R (R Z6392 u24 24) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3261 127),(R Z7182 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z678,(R Z4548 u124 124),Z678,Z678⟩,⟨Z1502,(R Z5709 u100 100),Z1502,Z1502⟩,⟨Z2594,Z6612,Z2594,Z2594⟩,⟨Z3510,(R Z7282 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R (R Z7522 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z953,Z5057,Z953,Z953⟩,⟨Z1838,(R (R Z6047 u24 24) u88 88),Z1838,Z1838⟩,⟨(R u127 Z2841 127),(R Z6878 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z4130,(R Z7682 u110 110),Z244⟩,⟨Z1112,Z5236,Z1112,Z1112⟩,⟨Z2121,(R (R Z6238 u24 24) u88 88),Z2121,Z2121⟩,⟨Z3124,(R (R Z7048 u74 74) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),Z4354,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,Z5405,Z1369,Z1369⟩,⟨Z2454,(R Z6435 u110 110),Z2454,Z2454⟩,⟨Z3317,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z4676,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R u126 Z1542 126),(R Z5762 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2654,Z6684,Z2654,Z2654⟩,⟨Z3578,(R (R Z7315 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R (R Z7543 u24 24) u88 88),Z88⟩,⟨Z984,Z5091,Z984,Z984⟩,⟨Z1923,(R (R (R Z6115 u24 24) u74 74) u88 88),Z1923,Z1923⟩,⟨(R u104 Z2891 104),(R Z6911 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z287,Z4178,Z7788,Z287⟩,⟨Z1168,(R Z5266 u124 124),Z1168,Z1168⟩,⟨Z2199,(R (R Z6294 u24 24) u88 88),Z2199,Z2199⟩,⟨(R u126 Z3214 126),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4464 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1399,Z5460,Z1399,Z1399⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R Z7224 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),Z4752,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1631 u24 24),Z5825,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6743 u74 74),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3635,(R (R Z7400 u24 24) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R Z7574 u110 110),(R u65 Z130 65)⟩,⟨Z1025,Z5145,Z1025,Z1025⟩,⟨(R Z2001 u40 40),(R Z6151 u74 74),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4246 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R Z5310 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2248,(R (R Z6364 u24 24) u88 88),Z2248,Z2248⟩,⟨(R u63 Z3241 63),(R Z7136 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z618,(R Z4515 u100 100),Z618,Z618⟩,⟨Z1470,Z5604,Z1470,Z1470⟩,⟨(R u49 Z2542 49),Z6559,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z7254 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z768 15),(R Z4782 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5960 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,Z6776,Z2750,Z2750⟩,⟨Z3668,Z7451,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R (R (R Z7508 u24 24) u88 88) u110 110),(R u65 Z20 65)⟩,⟨Z917,Z4855,Z917,Z917⟩,⟨(R Z1814 u100 100),Z6008,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 (R u102 Z2799 102) 126),Z6817,(R u126 (R u102 Z2799 102) 126),(R u126 (R u102 Z2799 102) 126)⟩⟩,⟨⟨(R u1 Z201 1),Z4028,Z7640,(R u1 Z201 1)⟩,⟨Z1081,Z5200,Z1081,Z1081⟩,⟨Z2102,(R Z6204 u82 82),Z2102,Z2102⟩,⟨Z3075,Z6999,Z3075,Z3075⟩⟩,⟨⟨(R u104 Z392 104),(R Z4306 u124 124),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 Z1306 26),Z5370,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R (R Z2369 u38 38) u42 42) u62 62),(R (R Z6399 u24 24) u88 88),(R (R (R Z2369 u38 38) u42 42) u62 62),(R (R (R Z2369 u38 38) u42 42) u62 62)⟩,⟨(R u63 Z3269 63),(R Z7186 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z690,(R Z4574 u100 100),Z690,Z690⟩,⟨Z1508,(R Z5714 u100 100),Z1508,Z1508⟩,⟨(R u113 Z2621 113),Z6624,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,(R (R Z7287 u82 82) u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R (R Z7528 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z964,(R Z5063 u100 100),Z964,Z964⟩,⟨(R Z1844 u40 40),Z6071,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u127 Z2850 127),(R Z6889 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z261,Z4146,Z7733,Z261⟩,⟨(R (R Z1125 u82 82) u88 88),Z5244,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u106 Z2170 106),Z6256,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3140 63),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4362 u124 124),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1376,Z5412,Z1376,Z1376⟩,⟨Z2477,Z6444,Z2477,Z2477⟩,⟨Z3321,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z728 15),(R Z4686 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5766 u100 100) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2664,(R Z6714 u82 82),Z2664,Z2664⟩,⟨Z3595,(R (R Z7319 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R (R Z7555 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z995 u24 24),(R Z5100 u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1956 102),(R Z6120 u74 74),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u104 Z2902 104),(R Z6915 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u102 Z292 102),Z4190,(R Z7812 u110 110),(R u102 Z292 102)⟩,⟨(R Z1177 u88 88),(R Z5274 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2214,Z6316,Z2214,Z2214⟩,⟨(R u126 (R Z3224 u110 110) 126),(R Z7098 u74 74),(R u126 (R Z3224 u110 110) 126),(R u126 (R Z3224 u110 110) 126)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4476 u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u26 Z1407 26),(R Z5467 u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2528 113),Z6532,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,(R Z7230 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),Z4765,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1653 u88 88),Z5853,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2706 49),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R (R Z7405 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z148,Z3922,Z7583,Z148⟩,⟨Z1051,(R Z5152 u100 100),Z1051,Z1051⟩,⟨(R u104 Z2007 104),(R Z6166 u74 74),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u26 Z2969 26),(R (R Z6953 u24 24) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4262,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1290 26),Z5323,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z6370 u24 24) u88 88),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u127 Z3248 127),(R Z7161 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4532,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,(R Z5613 u100 100),Z1480,Z1480⟩,⟨(R u49 Z2546 49),Z6580,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,(R Z7259 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z788 79),Z4788,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5970,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2777 u38 38) u62 62),Z6790,(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩,⟨Z3684,(R (R Z7489 u24 24) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3749,(R (R Z7512 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z940,(R Z4864 u100 100),Z940,Z940⟩,⟨Z1821,Z6022,Z1821,Z1821⟩,⟨(R u63 Z2814 63),Z6836,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4036,Z7647,(R u65 Z221 65)⟩,⟨Z1085,Z5205,Z1085,Z1085⟩,⟨(R Z2108 u42 42),(R Z6216 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3087,Z7029,Z3087,Z3087⟩⟩,⟨⟨Z406,Z4324,Z406,Z406⟩,⟨(R u26 Z1314 26),(R Z5377 u100 100),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6410,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7191 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z694,(R (R Z4582 u100 100) u124 124),Z694,Z694⟩,⟨(R u26 Z1517 26),Z5729,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2632 113),Z6663,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R Z7291 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R (R Z7534 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z969,Z5075,Z969,Z969⟩,⟨(R Z1893 u38 38),(R Z6087 u110 110),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2860,(R Z6901 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R Z272 u38 38),Z4158,(R Z7744 u110 110),(R Z272 u38 38)⟩,⟨Z1129,Z5255,Z1129,Z1129⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z6271,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4430 u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1389,Z5443,Z1389,Z1389⟩,⟨(R u104 Z2498 104),Z6456,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3326,(R Z7215 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),Z4698,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5777 u100 100) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2670,Z6723,Z2670,Z2670⟩,⟨Z3615,Z7341,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3862,(R (R Z7560 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1016,(R Z5128 u100 100),Z1016,Z1016⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6130 u74 74),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2932 49),Z6929,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4210,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1235,(R Z5290 u124 124),Z1235,Z1235⟩,⟨Z2229,(R (R Z6352 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u126 (R Z3228 u110 110) 126),(R Z7106 u74 74),(R u126 (R Z3228 u110 110) 126),(R u126 (R Z3228 u110 110) 126)⟩⟩,⟨⟨(R u76 Z610 76),Z4494,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u76 Z1426 76),(R (R Z5471 u100 100) u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2532 113),Z6539,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z7235 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z755 79),Z4771,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1657 u88 88),Z5863,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2719 49),(R Z6754 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,(R (R Z7409 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3982,Z7594,(R Z162 u12 12)⟩,⟨Z1058,Z5166,Z1058,Z1058⟩,⟨Z2015,(R (R (R Z6177 u24 24) u82 82) u88 88),Z2015,Z2015⟩,⟨Z3018,(R (R Z6957 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z349,(R Z4273 u100 100),Z349,Z349⟩,⟨(R u26 Z1294 26),(R Z5342 u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z6382 u24 24) u88 88),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u127 Z3253 127),(R (R Z7167 u74 74) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4538,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,Z5640,Z1491,Z1491⟩,⟨(R u49 Z2550 49),Z6590,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3491,(R Z7264 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z792 79),Z4795,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5978,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u102 Z2782 102),(R (R Z6796 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3699,(R (R Z7495 u24 24) u88 88),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R (R Z7500 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4803 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1787,Z5991,Z1787,Z1787⟩,⟨Z2792,(R (R Z6803 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z173,Z4004,Z7624,Z173⟩,⟨Z1069,Z5183,Z1069,Z1069⟩,⟨(R u104 Z2066 104),(R Z6187 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3037 63),(R Z6978 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4290,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1299 26),Z5359,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2319,(R (R Z6389 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u127 Z3258 127),(R Z7176 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4545 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,Z5660,Z1499,Z1499⟩,⟨(R u113 Z2572 113),Z6607,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3501,(R Z7278 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R (R Z7519 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z950,Z4894,Z950,Z950⟩,⟨Z1832,Z6042,Z1832,Z1832⟩,⟨(R u127 Z2834 127),(R Z6852 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4126,(R Z7674 u110 110),(R u65 Z237 65)⟩,⟨Z1096,Z5218,Z1096,Z1096⟩,⟨(R u106 Z2115 106),(R Z6228 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3095,(R (R Z7043 u74 74) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z447 65),Z4348,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1361,Z5394,Z1361,Z1361⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6428,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4636,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u126 Z1535 126),Z5747,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2645,(R Z6676 u110 110),Z2645,Z2645⟩,⟨Z3572,(R (R Z7309 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R (R Z7540 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z978,Z5084,Z978,Z978⟩,⟨(R u102 Z1905 102),(R Z6107 u74 74),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6907 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z282 102),Z4172,Z7768,(R u102 Z282 102)⟩,⟨(R Z1153 u24 24),Z5263,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,Z6287,Z2191,Z2191⟩,⟨(R u126 Z3208 126),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4454,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1395 26),(R Z5454 u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2514 49),Z6483,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3355,(R Z7221 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z744 79),(R Z4716 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1628 u24 24),(R (R Z5784 u100 100) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2695 u124 124),(R Z6735 u74 74),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3620,Z7395,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R (R Z7565 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R Z1021 u88 88),Z5140,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1989,(R Z6139 u74 74),Z1989,Z1989⟩,⟨(R u113 Z2952 113),Z6941,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4240,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1280,(R Z5305 u124 124),Z1280,Z1280⟩,⟨Z2241,(R (R Z6360 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u63 Z3235 63),(R Z7127 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z4508 u124 124),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1464,(R Z5504 u124 124),Z1464,Z1464⟩,⟨(R u113 Z2537 113),Z6552,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R Z7246 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z762 15),Z4778,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5890,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3663,Z7442,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R (R Z7504 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4827,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,Z5999,Z1808,Z1808⟩,⟨(R u126 (R u102 Z2796 102) 126),Z6809,(R u126 (R u102 Z2796 102) 126),(R u126 (R u102 Z2796 102) 126)⟩⟩,⟨⟨(R u76 Z184 76),(R Z4012 u100 100),Z7632,(R u76 Z184 76)⟩,⟨Z1074,Z5195,Z1074,Z1074⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6196 u82 82),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z3062 127),Z6990,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4300,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u26 Z1303 26),Z5365,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2344 u110 110),(R (R Z6394 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3262 127),(R Z7183 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z684,(R Z4566 u100 100),Z684,Z684⟩,⟨Z1503,(R Z5711 u100 100),Z1503,Z1503⟩,⟨(R u49 Z2597 49),(R Z6615 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3512,(R (R Z7283 u82 82) u110 110),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R (R Z7523 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z960,Z5060,Z960,Z960⟩,⟨(R Z1839 u40 40),Z6052,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u127 Z2846 127),Z6881,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z4132,(R Z7683 u110 110),Z247⟩,⟨Z1122,(R Z5237 u100 100),Z1122,Z1122⟩,⟨Z2135,(R (R Z6240 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u63 Z3136 63),(R (R Z7050 u74 74) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4355,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1370,(R Z5406 u124 124),Z1370,Z1370⟩,⟨Z2466,(R Z6436 u110 110),Z2466,Z2466⟩,⟨Z3318,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4678,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u126 Z1546 126),(R Z5763 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2655,(R Z6695 u110 110),Z2655,Z2655⟩,⟨Z3589,(R (R (R Z7316 u24 24) u88 88) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R (R Z7544 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z985,(R Z5092 u100 100),Z985,Z985⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2896,(R Z6912 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u102 Z288 102),Z4180,(R Z7791 u110 110),(R u102 Z288 102)⟩,⟨Z1171,(R Z5271 u100 100),Z1171,Z1171⟩,⟨Z2203,Z6298,Z2203,Z2203⟩,⟨(R u126 Z3216 126),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4470,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1401,Z5461,Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6500,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R Z7225 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),Z4753,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1644,Z5828,Z1644,Z1644⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6745 u74 74),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3637,(R (R Z7401 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z3884,Z7575,Z139⟩,⟨Z1037,(R Z5146 u124 124),Z1037,Z1037⟩,⟨(R Z2002 u40 40),(R Z6159 u74 74),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4247 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),Z5316,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2250,(R (R Z6366 u24 24) u88 88),Z2250,Z2250⟩,⟨(R u63 Z3242 63),(R Z7142 u74 74),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4516 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,Z5605,Z1471,Z1471⟩,⟨(R u49 Z2543 49),Z6563,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z7255 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4784,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5963 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,(R (R Z6779 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3670,Z7458,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R (R Z7509 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z922,Z4856,Z922,Z922⟩,⟨(R Z1815 u100 100),Z6011,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2806,Z6818,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z207 1),Z4030,Z7641,(R u1 Z207 1)⟩,⟨Z1082,Z5202,Z1082,Z1082⟩,⟨(R Z2104 u42 42),(R Z6211 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3084,Z7006,Z3084,Z3084⟩⟩,⟨⟨(R u104 Z394 104),(R Z4308 u124 124),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u26 Z1307 26),(R Z5371 u124 124),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6400 u24 24) u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3270 63),(R Z7187 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z691,(R Z4576 u100 100),Z691,Z691⟩,⟨(R u26 Z1511 26),(R (R Z5715 u100 100) u124 124),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2622 113),Z6655,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3536,(R (R Z7288 u82 82) u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R (R Z7529 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z965,Z5069,Z965,Z965⟩,⟨Z1871,Z6072,Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z6891 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z268,Z4148,Z7736,Z268⟩,⟨(R Z1126 u88 88),(R Z5245 u124 124),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u106 Z2176 106),Z6260,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7065 u74 74),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z512,(R Z4364 u124 124),Z512,Z512⟩,⟨Z1382,(R Z5413 u124 124),Z1382,Z1382⟩,⟨(R Z2478 u40 40),Z6446,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3323,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z730 15),(R Z4688 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5774 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R (R Z6717 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3596,Z7338,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u1 Z101 1)⟩,⟨Z1004,Z5116,Z1004,Z1004⟩,⟨(R u102 Z1957 102),(R Z6122 u74 74),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2907 u88 88),(R Z6916 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 Z293 102),Z4194,Z7852,(R u102 Z293 102)⟩,⟨(R Z1179 u88 88),(R (R Z5275 u100 100) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2217,(R Z6335 u110 110),Z2217,Z2217⟩,⟨(R u126 Z3225 126),(R Z7102 u74 74),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u76 Z601 76),Z4482,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u26 Z1409 26),(R Z5468 u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2529 113),Z6534,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3393,(R Z7232 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z752 79),(R Z4766 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1654 u88 88),(R Z5855 u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2707 49),(R Z6751 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R (R Z7406 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z153,Z3931,Z7585,Z153⟩,⟨Z1052,(R Z5153 u100 100),Z1052,Z1052⟩,⟨(R u104 Z2009 104),(R Z6168 u74 74),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u26 Z2980 26),(R (R Z6954 u24 24) u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4266,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1291 26),Z5324,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u106 Z2269 106),(R (R Z6372 u24 24) u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3249 127),(R (R Z7163 u74 74) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4534,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,(R Z5614 u100 100),Z1481,Z1481⟩,⟨(R u49 Z2547 49),Z6583,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,(R (R Z7261 u82 82) u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4789 u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1735 u38 38),(R (R Z5974 u24 24) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2778 u38 38) u62 62),(R (R Z6793 u24 24) u88 88),(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩,⟨Z3686,(R (R Z7490 u24 24) u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R (R Z7513 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z941,(R Z4865 u100 100),Z941,Z941⟩,⟨Z1822,Z6023,Z1822,Z1822⟩,⟨(R u63 Z2815 63),Z6843,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4038,Z7649,(R u65 Z225 65)⟩,⟨Z1086,(R Z5206 u124 124),Z1086,Z1086⟩,⟨Z2109,(R (R Z6219 u82 82) u110 110),Z2109,Z2109⟩,⟨Z3091,(R (R Z7037 u74 74) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z414 1),Z4326,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R Z5378 u100 100),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6412,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7192 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z695,(R (R Z4584 u100 100) u124 124),Z695,Z695⟩,⟨Z1528,(R Z5730 u124 124),Z1528,Z1528⟩,⟨(R u113 Z2633 113),Z6667,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,(R Z7292 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u1 Z43 1)⟩,⟨Z970,Z5076,Z970,Z970⟩,⟨(R Z1894 u38 38),Z6095,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2870,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R Z273 u38 38),Z4160,(R Z7755 u110 110),(R Z273 u38 38)⟩,⟨Z1141,(R Z5256 u124 124),Z1141,Z1141⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6272,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u127 Z3162 127),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4432 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1390,(R Z5444 u100 100),Z1390,Z1390⟩,⟨(R Z2503 u110 110),Z6463,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3327,(R Z7216 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z739 15),(R Z4704 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5779 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2671,Z6728,Z2671,Z2671⟩,⟨Z3616,Z7350,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u65 Z116 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5134,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6131 u74 74),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2940 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4211,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1236 26),Z5299,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2236,(R (R Z6354 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u126 (R Z3229 u110 110) 126),(R Z7107 u74 74),(R u126 (R Z3229 u110 110) 126),(R u126 (R Z3229 u110 110) 126)⟩⟩,⟨⟨(R u76 Z611 76),Z4498,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u76 Z1428 76),(R Z5486 u124 124),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2533 113),Z6540,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,(R Z7236 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z757 79),Z4772,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1659,(R Z5864 u124 124),Z1659,Z1659⟩,⟨(R u113 Z2727 113),(R Z6755 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3651,(R (R Z7410 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z164,Z3984,Z7596,Z164⟩,⟨Z1059,Z5167,Z1059,Z1059⟩,⟨Z2029,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2029,Z2029⟩,⟨(R u63 Z3023 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,(R Z4274 u100 100),Z353,Z353⟩,⟨(R u26 Z1295 26),Z5348,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2300,(R (R Z6383 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3254 127),(R (R Z7168 u74 74) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4539,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1492,(R Z5648 u124 124),Z1492,Z1492⟩,⟨(R u49 Z2551 49),Z6591,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,(R Z7266 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z794 79),Z4796,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5980,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2783,(R (R Z6797 u24 24) u88 88),Z2783,Z2783⟩,⟨Z3701,(R (R Z7496 u24 24) u88 88),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,(R (R Z7501 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4809,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1788,Z5992,Z1788,Z1788⟩,⟨(R u126 (R u102 Z2793 102) 126),(R (R Z6804 u24 24) u88 88),(R u126 (R u102 Z2793 102) 126),(R u126 (R u102 Z2793 102) 126)⟩⟩,⟨⟨(R u76 Z175 76),Z4006,Z7625,(R u76 Z175 76)⟩,⟨Z1070,(R Z5188 u124 124),Z1070,Z1070⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6188 u82 82),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z3056 127),Z6979,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4292,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1300 26),Z5360,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2339,(R (R Z6390 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3259 127),(R Z7177 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,(R Z4546 u124 124),Z669,Z669⟩,⟨Z1500,(R Z5661 u124 124),Z1500,Z1500⟩,⟨(R u113 Z2573 113),Z6608,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3505,(R (R Z7279 u82 82) u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R (R Z7520 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z951,(R Z4899 u124 124),Z951,Z951⟩,⟨Z1833,Z6044,Z1833,Z1833⟩,⟨(R u127 Z2837 127),Z6854,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4127,Z7676,(R u65 Z238 65)⟩,⟨Z1110,Z5219,Z1110,Z1110⟩,⟨(R u106 Z2116 106),(R Z6232 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3096,(R (R Z7044 u74 74) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z449 65),Z4352,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,(R Z5395 u124 124),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6431,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4638,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u126 Z1536 126),(R Z5748 u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2647,Z6679,Z2647,Z2647⟩,⟨Z3575,(R (R Z7310 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R (R Z7541 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z979,Z5085,Z979,Z979⟩,⟨(R u102 Z1906 102),(R Z6110 u74 74),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6908 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z283 102),Z4174,(R Z7772 u110 110),(R u102 Z283 102)⟩,⟨(R Z1154 u24 24),Z5264,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2197,Z6288,Z2197,Z2197⟩,⟨(R u126 Z3210 126),(R (R (R (R Z7091 u24 24) u74 74) u88 88) u110 110),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4458,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1396 26),Z5458,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2515 49),Z6487,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,(R Z7222 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),(R Z4722 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,(R (R Z5786 u100 100) u124 124),Z1629,Z1629⟩,⟨(R Z2696 u100 100),(R Z6738 u74 74),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3632,(R (R Z7398 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R (R Z7566 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5142,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1990,(R Z6147 u74 74),Z1990,Z1990⟩,⟨(R u113 Z2953 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4242,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),Z5307,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2242,(R (R Z6362 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u63 Z3237 63),(R Z7128 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4513 u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1465,(R Z5506 u124 124),Z1465,Z1465⟩,⟨(R u113 Z2538 113),(R Z6553 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z7247 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z766 15),Z4780,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5930,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z6767,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,Z7444,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R (R Z7506 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u26 Z875 26),(R Z4836 u124 124),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1812 u100 100),Z6000,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u126 Z2797 126),Z6813,(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨(R Z190 u100 100),Z4018,Z7633,(R Z190 u100 100)⟩,⟨Z1075,Z5197,Z1075,Z1075⟩,⟨Z2083,(R Z6199 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z6992,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4302,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u26 Z1304 26),Z5367,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2345 u110 110),(R (R Z6395 u24 24) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3263 127),(R (R Z7184 u82 82) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z688,(R Z4568 u100 100),Z688,Z688⟩,⟨(R u26 Z1505 26),(R Z5712 u100 100),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2598 49),Z6619,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,(R Z7284 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R (R Z7526 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z961,Z5061,Z961,Z961⟩,⟨(R Z1841 u40 40),Z6063,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u127 Z2847 127),(R (R Z6884 u74 74) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z249,Z4142,Z7685,Z249⟩,⟨(R (R Z1123 u82 82) u88 88),Z5241,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u106 Z2164 106),Z6244,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3137 63),(R (R Z7051 u74 74) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u26 Z465 26),Z4356,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1371,Z5408,Z1371,Z1371⟩,⟨Z2467,Z6438,Z2467,Z2467⟩,⟨Z3319,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z726 15),Z4680,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1547 u90 90),(R Z5764 u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2658,Z6703,Z2658,Z2658⟩,⟨Z3591,(R (R Z7317 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R (R Z7545 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z986,Z5098,Z986,Z986⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6118 u74 74),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u104 Z2897 104),(R (R Z6913 u82 82) u110 110),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4181 u124 124),Z7794,(R u102 Z289 102)⟩,⟨Z1174,(R Z5272 u100 100),Z1174,Z1174⟩,⟨Z2204,Z6311,Z2204,Z2204⟩,⟨(R u126 Z3218 126),(R Z7096 u74 74),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4472,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1403,(R Z5462 u124 124),Z1403,Z1403⟩,⟨(R u113 Z2526 113),Z6516,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R Z7226 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),Z4757,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1645,Z5829,Z1645,Z1645⟩,⟨Z2700,(R Z6747 u74 74),Z2700,Z2700⟩,⟨Z3639,(R (R Z7402 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z7576,Z141⟩,⟨Z1046,(R Z5149 u100 100),Z1046,Z1046⟩,⟨(R u104 Z2004 104),(R Z6162 u74 74),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2961,(R (R Z6950 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),(R Z4248 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,(R Z5317 u100 100),Z1287,Z1287⟩,⟨Z2259,(R (R Z6367 u24 24) u88 88),Z2259,Z2259⟩,⟨(R u63 Z3244 63),(R Z7144 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4522,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,(R Z5606 u124 124),Z1478,Z1478⟩,⟨(R u49 Z2544 49),Z6571,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,(R Z7256 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z786 79),Z4786,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1712,Z5967,Z1712,Z1712⟩,⟨(R (R Z2774 u38 38) u62 62),Z6783,(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩,⟨Z3680,Z7459,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3745,(R (R Z7510 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z935,(R Z4857 u124 124),Z935,Z935⟩,⟨Z1817,Z6012,Z1817,Z1817⟩,⟨(R u63 Z2808 63),Z6824,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z212 1),Z4032,Z7642,(R u1 Z212 1)⟩,⟨Z1083,Z5203,Z1083,Z1083⟩,⟨(R Z2105 u42 42),(R Z6212 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3085,Z7007,Z3085,Z3085⟩⟩,⟨⟨(R u104 Z397 104),Z4318,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u26 Z1308 26),(R Z5374 u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R (R Z2373 u38 38) u42 42) u62 62),Z6402,(R (R (R Z2373 u38 38) u42 42) u62 62),(R (R (R Z2373 u38 38) u42 42) u62 62)⟩,⟨(R u63 Z3271 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z692,(R Z4578 u100 100),Z692,Z692⟩,⟨(R u26 Z1512 26),Z5726,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2623 113),Z6656,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3538,(R (R Z7289 u82 82) u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R (R Z7530 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z966,Z5070,Z966,Z966⟩,⟨Z1886,Z6080,Z1886,Z1886⟩,⟨Z2855,(R Z6896 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R Z270 u38 38),(R Z4150 u100 100),(R Z7737 u110 110),(R Z270 u38 38)⟩,⟨(R Z1127 u82 82),Z5247,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6263,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4422,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1383,(R Z5415 u124 124),Z1383,Z1383⟩,⟨(R Z2479 u40 40),Z6448,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3324,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),Z4694,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5775 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2666,Z6721,Z2666,Z2666⟩,⟨Z3613,(R Z7339 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3860,(R (R Z7558 u24 24) u88 88),(R u1 Z102 1)⟩,⟨Z1005,(R Z5125 u124 124),Z1005,Z1005⟩,⟨(R u102 Z1960 102),(R Z6123 u74 74),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2920 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z294,Z4202,Z294,Z294⟩,⟨(R Z1180 u88 88),Z5288,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2218,Z6344,Z2218,Z2218⟩,⟨(R u126 (R Z3226 u110 110) 126),(R Z7104 u74 74),(R u126 (R Z3226 u110 110) 126),(R u126 (R Z3226 u110 110) 126)⟩⟩,⟨⟨(R u76 Z608 76),Z4484,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1412,(R Z5469 u100 100),Z1412,Z1412⟩,⟨(R u113 Z2530 113),Z6535,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R Z7233 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z753 79),Z4768,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1655,Z5857,Z1655,Z1655⟩,⟨(R u49 Z2712 49),(R Z6752 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3645,(R (R (R Z7407 u24 24) u88 88) u110 110),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z154,Z3978,Z7587,Z154⟩,⟨Z1053,(R Z5154 u100 100),Z1053,Z1053⟩,⟨(R u104 Z2010 104),(R Z6172 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u126 (R u106 Z2997 106) 126),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R u79 Z344 79),Z4270,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1292 26),(R Z5325 u124 124),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u106 (R u76 Z2272 76) 106),(R (R Z6379 u24 24) u88 88),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u127 Z3250 127),(R Z7164 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4536,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,(R (R Z5615 u100 100) u124 124),Z1482,Z1482⟩,⟨(R u49 Z2548 49),Z6584,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,(R Z7262 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4793,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1736 u42 42),(R (R Z5975 u24 24) u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2779 u38 38) u62 62),(R (R Z6794 u24 24) u88 88),(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩,⟨Z3688,(R (R Z7491 u24 24) u88 88),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R (R Z7514 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z943,(R (R Z4866 u100 100) u124 124),Z943,Z943⟩,⟨Z1826,(R Z6035 u82 82),Z1826,Z1826⟩,⟨(R u63 Z2820 63),Z6846,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4042 u124 124),Z7655,(R u65 Z226 65)⟩,⟨Z1093,Z5211,Z1093,Z1093⟩,⟨(R u106 Z2110 106),(R (R Z6220 u82 82) u110 110),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3092,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z415 1),Z4328,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R Z5379 u100 100),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6414,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7193 u82 82),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z705,Z4628,Z705,Z705⟩,⟨Z1529,Z5740,Z1529,Z1529⟩,⟨(R u113 Z2634 113),Z6668,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3563,(R (R Z7293 u24 24) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R (R Z7536 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z972,Z5077,Z972,Z972⟩,⟨(R Z1896 u38 38),Z6096,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2880 u40 40),(R Z6904 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z275,Z4166,Z7760,Z275⟩,⟨Z1142,(R Z5258 u100 100),Z1142,Z1142⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z6275,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u127 Z3164 127),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4440,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1392,Z5450,Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z6471,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,(R Z7217 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),Z4710,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5780 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2680,Z6729,Z2680,Z2680⟩,⟨Z3617,Z7368,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u65 Z117 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5135,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1969 102),(R Z6132 u74 74),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2943 113),Z6935,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4212,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,(R Z5301 u124 124),Z1273,Z1273⟩,⟨Z2237,(R (R Z6355 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u63 Z3232 63),(R (R Z7114 u74 74) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4500,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u76 Z1437 76),(R Z5497 u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2534 113),Z6547,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,(R Z7237 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z758,Z4773,Z758,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5866 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6759 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3654,Z7411,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3986,Z7602,(R Z165 u12 12)⟩,⟨Z1063,Z5168,Z1063,Z1063⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z3024 63),Z6959,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4275 u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1296 26),Z5349,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2303,(R (R Z6384 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u127 Z3255 127),(R Z7171 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4540,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,(R Z5650 u124 124),Z1495,Z1495⟩,⟨(R u113 Z2568 113),Z6595,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3496,(R Z7267 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z811,(R Z4797 u124 124),Z811,Z811⟩,⟨Z1765,Z5983,Z1765,Z1765⟩,⟨(R u126 (R u102 Z2787 102) 126),(R (R Z6800 u24 24) u88 88),(R u126 (R u102 Z2787 102) 126),(R u126 (R u102 Z2787 102) 126)⟩,⟨Z3703,(R (R (R Z7497 u24 24) u88 88) u110 110),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29987 ok29987)
