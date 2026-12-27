import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s17752 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 120952655151140) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499191) (lf 945837292856688660) (lf 1499191) (lf 1499191)) (lf 15638257831) (lf 89620398735384)) (node (node (lf 9887797112474035109892) (lf 666607512983797768) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8486466157489704943750) (lf 1099005860212703268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712114419) (lf 9663905808)) (node (node (lf 119307280507029) (lf 7453367386077380771848) (lf 119307280507029) (lf 119307280507029)) (node (lf 7852498965) (lf 8560199078488010473528) (lf 7852498965) (lf 7852498965)) (lf 8658067553) (lf 123153624596508)) (node (node (lf 15100813457) (lf 1044942872669356044) (lf 15100813457) (lf 15100813457)) (node (lf 15034196186) (lf 9003056061838852423768) (lf 15034196186) (lf 15034196186)) (lf 3506497) (lf 1080987063388209228))) (node (node (node (lf 1409359877) (lf 105014501408806) (lf 1409359877) (lf 1409359877)) (node (lf 4362543129) (lf 990883183660941348) (lf 4362543129) (lf 4362543129)) (lf 136355549880550) (lf 123156241842204)) (node (node (lf 1224988445433233416) (lf 7231790284410349322248) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 51132458688525) (lf 7748515307749944885286) (lf 51132458688525) (lf 51132458688525)) (lf 66528306077785) (lf 119856431841296)) (node (node (lf 7969822186296669536392) (lf 9002956938666584981512) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8120901719) (lf 7969885260326791331908) (lf 8120901719) (lf 8120901719)) (lf 3293443) (lf 136351656640566)) (node (node (lf 1035923583015338118) (lf 1044953867785797644) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12987084341976450662432) (lf 3359067) (lf 909832137216704520))) (node (node (node (lf 9597689991) (lf 945863680263340100) (lf 9597689991) (lf 9597689991)) (node (lf 516143) (lf 909828284765110308) (lf 516143) (lf 516143)) (lf 16175194343) (lf 123156241842240)) (node (node (lf 12013756563) (lf 990866690986508296) (lf 12013756563) (lf 12013756563)) (node (lf 16174932113) (lf 972878680487821354) (lf 16174932113) (lf 16174932113)) (lf 136904835801273) (lf 113259898847256)) (node (node (lf 10478164980977407000588) (lf 990873288056143884) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1117015867454570648) (lf 9002983993249698086980) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3408153) (lf 15033172032)) (node (node (lf 10994736881380318601250) (lf 1098959680723779604) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1925351) (lf 3285391) (lf 107764957872140))) (node (node (node (lf 684626317392527492) (lf 1098989367538212938) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11953940561512599404548) (lf 1098987168514752548) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2105585) (lf 119859854393420)) (node (node (lf 14429659287) (lf 1098953083654062088) (lf 14429659287) (lf 14429659287)) (node (lf 7852466259) (lf 8560199075189475590194) (lf 7852466259) (lf 7852466259)) (lf 14020088513050675347548) (lf 113254932676636)) (node (node (lf 1826971) (lf 1098969576328445964) (lf 1826971) (lf 1826971)) (node (lf 6510321755) (lf 990902975944425546) (lf 6510321755) (lf 6510321755)) (lf 3309867) (lf 1015884)) (node (node (lf 1466419) (lf 7969822183543728963604) (lf 1466419) (lf 1466419)) (lf 7852630117) (lf 3539325) (lf 972858889748545556)))) (node (node (node (node (lf 1335429) (lf 134153237332004) (lf 1335429) (lf 1335429)) (node (lf 135802102669463) (lf 972858890620960788) (lf 135802102669463) (lf 135802102669463)) (lf 16577781927) (lf 963859940656201752)) (node (node (lf 9731956875) (lf 882780298318807048) (lf 9731956875) (lf 9731956875)) (node (lf 129207314800843) (lf 1044926379994726438) (lf 129207314800843) (lf 129207314800843)) (lf 8121147447) (lf 95667175669776)) (node (node (lf 88520954912905) (lf 8560172030501967134728) (lf 88520954912905) (lf 88520954912905)) (node (lf 47834326425623) (lf 8560235107285029503032) (lf 47834326425623) (lf 47834326425623)) (lf 8658034753) (lf 95665833639982)) (node (node (lf 319523) (lf 1044943972181000204) (lf 319523) (lf 319523)) (node (lf 794719) (lf 1099005860212736104) (lf 794719) (lf 794719)) (lf 3293509) (lf 9150666042126304673878))) (node (node (node (lf 2483134469) (lf 108864469516330) (lf 2483134469) (lf 2483134469)) (node (lf 12416639129) (lf 101158828195876) (lf 12416639129) (lf 12416639129)) (lf 7181262891) (lf 13087653934)) (node (node (lf 9731956873) (lf 8117233999950018412552) (lf 9731956873) (lf 9731956873)) (node (lf 59928551661581) (lf 7748542329347709157414) (lf 59928551661581) (lf 59928551661581)) (lf 136905775554745) (lf 9664692240)) (node (node (lf 3959660571) (lf 9002983960264349253640) (lf 3959660571) (lf 3959660571)) (node (lf 66526426882073) (lf 8117477227315245695044) (lf 66526426882073) (lf 66526426882073)) (lf 3326217) (lf 9150593966940080570422)) (node (node (lf 2617548809) (lf 120953527566348) (lf 2617548809) (lf 2617548809)) (lf 15101304993) (lf 3440993) (lf 990896930509520904))) (node (node (node (lf 11208351879) (lf 1044942872669577284) (lf 11208351879) (lf 11208351879)) (node (lf 1441222253865320504) (lf 1044936275599491108) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16040943791) (lf 1335372)) (node (node (lf 1946361877) (lf 747672307753074696) (lf 1946361877) (lf 1946361877)) (node (lf 16107815056) (lf 1044953867785797674) (lf 16107815056) (lf 16107815056)) (lf 9187586568371679461560) (lf 136349643374616)) (node (node (lf 270351) (lf 97859890610188) (lf 270351) (lf 270351)) (node (lf 138003542139091) (lf 1044942872938086468) (lf 138003542139091) (lf 138003542139091)) (lf 3391773) (lf 123151745384512)) (node (node (lf 25841409253391) (lf 7453232284685629177876) (lf 25841409253391) (lf 25841409253391)) (lf 1990891) (lf 3539313) (lf 118753631862796))) (node (node (node (lf 83572548509828) (lf 990910671653404760) (lf 83572548509828) (lf 83572548509828)) (node (lf 125357547602052) (lf 1098989367538040868) (lf 125357547602052) (lf 125357547602052)) (lf 16577896691) (lf 1080977171206242382)) (node (node (lf 14429642887) (lf 7748434226463977652232) (lf 14429642887) (lf 14429642887)) (node (lf 6241804309) (lf 9003056040948131495986) (lf 6241804309) (lf 6241804309)) (lf 2105595) (lf 622620)) (node (node (lf 2214830105) (lf 882806686598234124) (lf 2214830105) (lf 2214830105)) (node (lf 6241869853) (lf 1098989367538319434) (lf 6241869853) (lf 6241869853)) (lf 3506479) (lf 123159664394326)) (node (node (lf 63225878437907) (lf 9002839851673342902292) (lf 63225878437907) (lf 63225878437907)) (lf 7852564517) (lf 10939293760) (lf 81371108990996)))) (node (node (node (node (lf 1335431) (lf 860288695038050342) (lf 1335431) (lf 1335431)) (node (lf 9076653869361651925142) (lf 1044916484659019796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7584161893) (lf 89620399226904)) (node (node (lf 11745222795) (lf 990866690986311688) (lf 11745222795) (lf 11745222795)) (node (lf 981897982089117834) (lf 9002812839971183280166) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712130775) (lf 1080943082922786832)) (node (node (lf 119309428007061) (lf 7748542312855034740744) (lf 119309428007061) (lf 119309428007061)) (node (lf 119311441748119) (lf 972878681830260792) (lf 119311441748119) (lf 119311441748119)) (lf 17249018097) (lf 11677958190)) (node (node (lf 1466531) (lf 1044946171204288524) (lf 1466531) (lf 1466531)) (lf 1843423) (lf 3293511) (lf 105012487553032))) (node (node (node (lf 4630814725) (lf 1044940128856637490) (lf 4630814725) (lf 4630814725)) (node (lf 136351858475160) (lf 882803388063301668) (lf 136351858475160) (lf 136351858475160)) (lf 13429788193594314408036) (lf 13087719478)) (node (node (lf 1204243) (lf 747672307484622856) (lf 1204243) (lf 1204243)) (node (lf 12322920488879339913230) (lf 9002983976757023670310) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 141303956283625) (lf 1008889885857382424)) (node (node (lf 14698111115) (lf 1044909887589253128) (lf 14698111115) (lf 14698111115)) (node (lf 66526963769369) (lf 7969939303522319876164) (lf 66526963769369) (lf 66526963769369)) (lf 3326221) (lf 622650)) (node (node (lf 7046750217) (lf 747678904554389524) (lf 7046750217) (lf 7046750217)) (lf 9445746397716005191840) (lf 3162467) (lf 74774039224328))) (node (node (node (lf 13356032135) (lf 1098986069003329604) (lf 13356032135) (lf 13356032135)) (node (lf 581699) (lf 945863679390810148) (lf 581699) (lf 581699)) (lf 1974385) (lf 15033983072)) (node (node (lf 83572884127876) (lf 8117315064743311228936) (lf 83572884127876) (lf 83572884127876)) (node (lf 63227757748243) (lf 9002839868166017318962) (lf 63227757748243) (lf 63227757748243)) (lf 8389615707) (lf 95661806960668)) (node (node (lf 86441664369572614215221262) (lf 115454224138252) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138003542139035) (lf 909835983628353606) (lf 138003542139035) (lf 138003542139035)) (lf 3522847) (lf 1117015860944044096)) (node (node (lf 11745419407) (lf 747678909252026388) (lf 11745419407) (lf 11745419407)) (lf 1990819) (lf 3424633) (lf 134148203995148))) (node (node (node (lf 5033517067) (lf 118754504335448) (lf 5033517067) (lf 5033517067)) (node (lf 12027736546106338197510) (lf 1098993765584617508) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16577880243) (lf 1117015863829921888)) (node (node (lf 48929945329673) (lf 7305739390291907379208) (lf 48929945329673) (lf 48929945329673)) (node (lf 6241853509) (lf 7748515317645549535288) (lf 6241853509) (lf 6241853509)) (lf 2105535) (lf 15033171996)) (node (node (lf 2214797329) (lf 990893079265738764) (lf 2214797329) (lf 2214797329)) (node (lf 68725987057741) (lf 990907373990936658) (lf 68725987057741) (lf 68725987057741)) (lf 3359035) (lf 131956428636256)) (node (node (lf 1515699) (lf 8560172037099036901396) (lf 1515699) (lf 1515699)) (lf 16443547845) (lf 10939924496) (lf 105015708942372)))) (node (node (node (node (lf 1597579) (lf 945860936248999974) (lf 1597579) (lf 1597579)) (node (lf 4362543159) (lf 828753594659684388) (lf 4362543159) (lf 4362543159)) (lf 1117024664621465828) (lf 1597468)) (node (node (lf 13892968591) (lf 666607514057605128) (lf 13892968591) (lf 13892968591)) (node (lf 51132458688581) (lf 8560118003799113007142) (lf 51132458688581) (lf 51132458688581)) (lf 16577781975) (lf 1008885487811166224)) (node (node (lf 119309428007049) (lf 9002920909869565952008) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076798002144061472918) (lf 9003002001051137835064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371) (lf 100060658925622)) (node (node (lf 100617059360903) (lf 990907372917112844) (lf 100617059360903) (lf 100617059360903)) (lf 1843297) (lf 3359055) (lf 860288693024784392))) (node (node (node (lf 107762072748165) (lf 1044940129259290680) (lf 107762072748165) (lf 107762072748165)) (node (lf 11585104751532957843482) (lf 990889780730806308) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7584211023) (lf 1597498)) (node (node (lf 10134659219) (lf 882780298319003656) (lf 10134659219) (lf 10134659219)) (node (lf 16040714439) (lf 1098969576329019430) (lf 16040714439) (lf 16040714439)) (lf 136905641107641) (lf 10201071640)) (node (node (lf 51129237020685) (lf 747678904554258444) (lf 51129237020685) (lf 51129237020685)) (node (lf 136904298930329) (lf 9002956971651933814852) (lf 136904298930329) (lf 136904298930329)) (lf 3490065) (lf 16643981370)) (node (node (lf 7046897673) (lf 972858889278357524) (lf 7046897673) (lf 7046897673)) (lf 1925349) (lf 3178861) (lf 12818087948))) (node (node (node (lf 1677860873) (lf 972888576562495562) (lf 1677860873) (lf 1677860873)) (node (lf 1630403) (lf 107759387836452) (lf 1630403) (lf 1630403)) (lf 16175194345) (lf 16644595832)) (node (node (lf 5838921751) (lf 828737101985300488) (lf 5838921751) (lf 5838921751)) (node (lf 1089990970752647314) (lf 7969876243231931924530) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 70926889558125) (lf 12214255644)) (node (node (lf 1564833) (lf 134148203511820) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029675210) (lf 945866979670638666) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309861) (lf 14630469708)) (node (node (lf 1974447) (lf 7231925398996240449556) (lf 1974447) (lf 1974447)) (lf 7315726437) (lf 3375485) (lf 882786897200971796))) (node (node (node (lf 42333143932939) (lf 127550597431391) (lf 42333143932939) (lf 42333143932939)) (node (lf 1035945575865442498) (lf 1098997064119549988) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 9224480056519836713138) (lf 684626312492679184)) (node (node (lf 84628054252200188107210760) (lf 8117396129536604045320) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5973254165) (lf 882806689282687032) (lf 5973254165) (lf 5973254165)) (lf 2023615) (lf 119852807847964)) (node (node (lf 6509830161) (lf 909834881834975244) (lf 6509830161) (lf 6509830161)) (node (lf 6241755165) (lf 1098993765584830546) (lf 6241755165) (lf 6241755165)) (lf 3375425) (lf 16107143280)) (node (node (lf 1515669) (lf 9002920916466635718676) (lf 1515669) (lf 1515669)) (lf 6912794663) (lf 1116982327450206224) (lf 111063492804644))))) (node (node (node (node (node (lf 1106053) (lf 127556167467044) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123407757334) (lf 9002956945263654748180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040911047) (lf 10939990040)) (node (node (lf 3154255887) (lf 74769206706184) (lf 3154255887) (lf 3154255887)) (node (lf 1663051) (lf 134148204101668) (lf 1663051) (lf 1663051)) (lf 16712114405) (lf 1008885487810871312)) (node (node (lf 101715094462601) (lf 7748515291257270468616) (lf 101715094462601) (lf 101715094462601)) (node (lf 7852302357) (lf 909828287046959160) (lf 7852302357) (lf 7852302357)) (lf 8658067521) (lf 136347764326428)) (node (node (lf 123156108083344) (lf 107759387836428) (lf 123156108083344) (lf 123156108083344)) (node (lf 15034196186) (lf 1098997064119713880) (lf 15034196186) (lf 15034196186)) (lf 3522881) (lf 1117015860944044108))) (node (node (node (lf 2483101701) (lf 1098983323579875366) (lf 2483101701) (lf 2483101701)) (node (lf 8120705081) (lf 1044926379994693668) (lf 8120705081) (lf 8120705081)) (lf 136355549880548) (lf 136350381572124)) (node (node (lf 1224996691971784716) (lf 7453151213295266594824) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 59928551710733) (lf 7969876236634862157862) (lf 59928551710733) (lf 59928551710733)) (lf 113643749955258445950812216) (lf 123154966773776)) (node (node (lf 7969822190145161576584) (lf 8117540244724680163336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5973401625) (lf 891820485607211076) (lf 5973401625) (lf 5973401625)) (lf 3318163) (lf 12214829110)) (node (node (lf 1035927981061849222) (lf 118754504278028) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15101305049) (lf 3318163) (lf 945860934235734024))) (node (node (node (lf 10134560903) (lf 972885278027612228) (lf 10134560903) (lf 10134560903)) (node (lf 1564855) (lf 945857082320945188) (lf 1564855) (lf 1564855)) (lf 16175194319) (lf 131952334995520)) (node (node (lf 14161240211) (lf 1044909887320260616) (lf 14161240211) (lf 14161240211)) (node (lf 16175079569) (lf 1044936275599491114) (lf 16175079569) (lf 16175079569)) (lf 9445854497302812360920) (lf 117657945423896)) (node (node (lf 10478164982626875768844) (lf 1044916484389896204) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 136354476007576) (lf 8560280149878373056580) (lf 136354476007576) (lf 136354476007576)) (lf 3424537) (lf 16107044928)) (node (node (lf 10994736874783047434250) (lf 747678904822841364) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1990887) (lf 3457393) (lf 107758515421196))) (node (node (node (lf 79174032212100) (lf 972892974609006674) (lf 79174032212100) (lf 79174032212100)) (node (lf 15302435010) (lf 972888576092618788) (lf 15302435010) (lf 15302435010)) (lf 7852679251) (lf 123158389325900)) (node (node (lf 12282159251) (lf 6789203534629336137736) (lf 12282159251) (lf 12282159251)) (node (lf 5973368853) (lf 8560235103986494619698) (lf 5973368853) (lf 5973368853)) (lf 1007727) (lf 123151745286172)) (node (node (lf 1237135) (lf 101158828195852) (lf 1237135) (lf 1237135)) (node (lf 68725987057755) (lf 9003002010946742485066) (lf 68725987057755) (lf 68725987057755)) (lf 3326251) (lf 117661569302606)) (node (node (lf 32439284424723) (lf 8117396136133673811988) (lf 32439284424723) (lf 32439284424723)) (lf 7315693637) (lf 3359103) (lf 990873288258060308)))) (node (node (node (node (lf 1597573) (lf 134148203995172) (lf 1597573) (lf 1597573)) (node (lf 135801968418983) (lf 9002983966861419020308) (lf 135801968418983) (lf 135801968418983)) (lf 15503777959) (lf 963877532842246168)) (node (node (lf 9731956871) (lf 909801896485683208) (lf 9731956871) (lf 9731956871)) (node (lf 120410416439435) (lf 1098969576328478758) (lf 120410416439435) (lf 120410416439435)) (lf 7986667575) (lf 819734301314039824)) (node (node (lf 119307817394325) (lf 882780301003620360) (lf 119307817394325) (lf 119307817394325)) (node (lf 103367511432038939215151126) (lf 9002956965054864048184) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8657969249) (lf 11677564974)) (node (node (lf 352291) (lf 945866977925742604) (lf 352291) (lf 352291)) (lf 778331) (lf 3342661) (lf 105012487356424))) (node (node (node (lf 4630618117) (lf 882803388063408178) (lf 4630618117) (lf 4630618117)) (node (lf 16711622839) (lf 118753161723940) (lf 16711622839) (lf 16711622839)) (lf 16040943819) (lf 100066497347638)) (node (node (lf 1187983) (lf 8559955857719852957704) (lf 1187983) (lf 1187983)) (node (lf 59929625468941) (lf 8560199068592405823526) (lf 59929625468941) (lf 59929625468941)) (lf 136905775456473) (lf 1008885487811264528)) (node (node (lf 6107144219) (lf 8560280116893024223240) (lf 6107144219) (lf 6107144219)) (node (lf 8120967257) (lf 8560199085085080240196) (lf 8120967257) (lf 8120967257)) (lf 3178765) (lf 9150666024534118629430)) (node (node (lf 7046750245) (lf 127550597431308) (lf 7046750245) (lf 7046750245)) (lf 141302345474209) (lf 3473761) (lf 990866691188293640))) (node (node (node (lf 13355835527) (lf 107764958199876) (lf 13355835527) (lf 13355835527)) (node (lf 11806492703664705568800) (lf 101162317971492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16040911055) (lf 1597516)) (node (node (lf 10182728842672787832836) (lf 6789149491433807593480) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16107962512) (lf 1099005860212703274) (lf 16107962512) (lf 16107962512)) (lf 9445854497302006923448) (lf 10201563160)) (node (node (lf 221207) (lf 101158828146700) (lf 221207) (lf 221207)) (node (lf 121510733439131) (lf 9003056050843736145988) (lf 121510733439131) (lf 121510733439131)) (lf 3490077) (lf 131948912148544)) (node (node (lf 61026049810471) (lf 7748380189865518874644) (lf 61026049810471) (lf 61026049810471)) (lf 1925315) (lf 3277173) (lf 120952655151116))) (node (node (node (lf 2885787659) (lf 1044953873624399960) (lf 2885787659) (lf 2885787659)) (node (lf 125357547602052) (lf 972892974139195428) (lf 125357547602052) (lf 125357547602052)) (lf 16846332147) (lf 1008923975214694486)) (node (node (lf 14429905047) (lf 8117369107938839773192) (lf 14429905047) (lf 14429905047)) (node (lf 7852417093) (lf 1098976173398786098) (lf 7852417093) (lf 7852417093)) (lf 2105591) (lf 13825064988)) (node (node (lf 2214830097) (lf 909828284765110284) (lf 2214830097) (lf 2214830097)) (node (lf 6510321741) (lf 972892975481421906) (lf 6510321741) (lf 6510321741)) (lf 3162419) (lf 136353804124246)) (node (node (lf 11289920813158002606098) (lf 7748515297854340235284) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 6778560549) (lf 89619861569552) (lf 105014500835364)))) (node (node (node (node (lf 1597575) (lf 882810541465698342) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651826838) (lf 9003056024455457079316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8121098345) (lf 100066497314844)) (node (node (lf 13892706443) (lf 1044909887320064008) (lf 13892706443) (lf 13892706443)) (node (lf 1053955576127045770) (lf 7231952430489609371686) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712130743) (lf 9664200720)) (node (node (lf 101715631349897) (lf 7969903241739952013320) (lf 101715631349897) (lf 101715631349897)) (node (lf 118211661586583) (lf 9002983986652628320312) (lf 118211661586583) (lf 118211661586583)) (lf 17249018081) (lf 1008901980485681198)) (node (node (lf 1315106069256880132) (lf 111057922768908) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1827035) (lf 3342663) (lf 860278797419986952))) (node (node (node (lf 10000343173) (lf 882810542673657912) (lf 10000343173) (lf 10000343173)) (node (lf 32439015923739) (lf 909824986230177828) (lf 32439015923739) (lf 32439015923739)) (lf 13429734148749317144652) (lf 1080963977066709046)) (node (node (lf 1543675923) (lf 74769609555976) (lf 1543675923) (lf 1543675923)) (node (lf 13893198023) (lf 8560280133385698639910) (lf 13893198023) (lf 13893198023)) (lf 141303956283577) (lf 783709902341521432)) (node (node (lf 119857170497674) (lf 9003056017858387312648) (lf 119857170497674) (lf 119857170497674)) (node (lf 136904298930391) (lf 8117513256112264724548) (lf 136904298930391) (lf 136904298930391)) (lf 3375377) (lf 14362001466)) (node (node (lf 3825508361) (lf 828743699055018004) (lf 3825508361) (lf 3825508361)) (lf 876647) (lf 3195235) (lf 1098983321566609416))) (node (node (node (lf 7305658333200028598407) (lf 990900776048754758) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 614467) (lf 972885277557686308) (lf 614467) (lf 614467)) (lf 1657395039200723052) (lf 16107462768)) (node (node (lf 1237015) (lf 8560036922513145774088) (lf 1237015) (lf 1237015)) (node (lf 1089990970954113218) (lf 7305793456577180106802) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8389615675) (lf 11677319196)) (node (node (lf 1319067) (lf 118753161674764) (lf 1319067) (lf 1319067)) (node (lf 120410684874907) (lf 7969939306820854759498) (lf 120410684874907) (lf 120410684874907)) (lf 3178789) (lf 136347764326464)) (node (node (lf 16040452263) (lf 9002758786880050085908) (lf 16040452263) (lf 16040452263)) (lf 1597603) (lf 3449251) (lf 81370236092436))) (node (node (node (lf 13624270987) (lf 1044956066809110620) (lf 13624270987) (lf 13624270987)) (node (lf 12027736550504384708614) (lf 990910671452045348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846315731) (lf 1117024659922944112)) (node (node (lf 84626873552489231146975240) (lf 7453313342881852227592) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7852499033) (lf 7969876246530466807864) (lf 7852499033) (lf 7852499033)) (lf 2056439) (lf 16107044892)) (node (node (lf 4362346521) (lf 1044936275599491084) (lf 4362346521) (lf 4362346521)) (node (lf 53332555702301) (lf 9003002015344788996178) (lf 53332555702301) (lf 53332555702301)) (lf 3391803) (lf 136354475212896)) (node (node (lf 1466517) (lf 882786898073387028) (lf 1466517) (lf 1466517)) (lf 134155989721284) (lf 13087408144) (lf 107764957872164)))) (node (node (node (node (lf 1597587) (lf 972882534013272102) (lf 1597587) (lf 1597587)) (node (lf 66524816023607) (lf 882796790993436708) (lf 66524816023607) (lf 66524816023607)) (lf 1117024664621465828) (lf 113260637044764)) (node (node (lf 7600842263877932630150) (lf 6124985639985762959368) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 59928551710789) (lf 828753598149492774) (lf 59928551710789) (lf 59928551710789)) (lf 16577781943) (lf 9664299024)) (node (node (lf 6789122479188201341064) (lf 7969939270536971042824) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076798001593970114710) (lf 1044936275868319800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075) (lf 1008906378532094006)) (node (node (lf 127005875364007) (lf 1044950569250865164) (lf 127005875364007) (lf 127005875364007)) (lf 12986944728738600517664) (lf 3490127) (lf 882810539452432392))) (node (node (node (lf 1105927) (lf 891820484734795844) (lf 1105927) (lf 1105927)) (node (lf 532543) (lf 1044932977064558628) (lf 532543) (lf 532543)) (lf 7584210991) (lf 1335360)) (node (node (lf 10403094675) (lf 891787497707962376) (lf 10403094675) (lf 10403094675)) (node (lf 8781650092016033906830) (lf 882803388063301674) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303956185305) (lf 83567984508952)) (node (node (lf 85837127537679366701088780) (lf 828743699054886924) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 136354476007638) (lf 8117540277710028996676) (lf 136354476007638) (lf 136354476007638)) (lf 3522833) (lf 622656)) (node (node (lf 1333096278577676296) (lf 990873288056274964) (lf 1333096278577676296) (lf 1333096278577676296)) (lf 1990885) (lf 3244397) (lf 6375637004))) (node (node (node (lf 9739988966106397196292) (lf 990902975072010314) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1663171) (lf 1098986069003108388) (lf 1663171) (lf 1663171)) (lf 1974511) (lf 1335420)) (node (node (lf 10268893331) (lf 882780298319052808) (lf 10268893331) (lf 10268893331)) (node (lf 8929206034056095482002) (lf 8117450195821876772914) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727329366109) (lf 1116992771199516700)) (node (node (lf 1269911) (lf 801731996492808204) (lf 1269911) (lf 1269911)) (node (lf 9224371956933029675162) (lf 8560262138778398425162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326245) (lf 15033172044)) (node (node (lf 16174669969) (lf 9002812830075578630164) (lf 16174669969) (lf 16174669969)) (lf 7852597349) (lf 3391869) (lf 891794096455729172))) (node (node (node (lf 42333143965709) (lf 1099005865245966440) (lf 42333143965709) (lf 42333143965709)) (node (lf 963883583311200390) (lf 1044956066809085988) (lf 963883583311200390) (lf 963883583311200390)) (lf 2007157) (lf 83572547584016)) (node (node (lf 84628054252200188107194376) (lf 8560117987306438590472) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7852466197) (lf 9002893914660080746552) (lf 7852466197) (lf 7852466197)) (lf 9445859000902036996286) (lf 123151745384476)) (node (node (lf 6510092321) (lf 945863679390810124) (lf 6510092321) (lf 6510092321)) (node (lf 8389369885) (lf 8560280160873489334360) (lf 8389369885) (lf 8389369885)) (lf 3408193) (lf 16644014200)) (node (node (lf 2007225) (lf 7969939277134040809492) (lf 2007225) (lf 2007225)) (lf 16040927463) (lf 89620398440472) (lf 118760074313764))))) (node (node (node (node (node (lf 1138821) (lf 12818677796) (lf 1138821) (lf 1138821)) (node (lf 101717107859607) (lf 8117540251321749930004) (lf 101717107859607) (lf 101717107859607)) (lf 16040911015) (lf 13087473688)) (node (node (lf 5301739535) (lf 747672307484426248) (lf 5301739535) (lf 5301739535)) (node (lf 99739700883462732043010058) (lf 801731996492840998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 136355885498596) (lf 1080943082922541072)) (node (node (lf 119307280507017) (lf 7969876220142187741192) (lf 119307280507017) (lf 119307280507017)) (node (lf 1761367) (lf 7969939296925250109496) (lf 1761367) (lf 1761367)) (lf 8658034801) (lf 95661807058990)) (node (node (lf 1335331) (lf 1098986069003108364) (lf 1335331) (lf 1335331)) (node (lf 1810650) (lf 1044956067077619804) (lf 1810650) (lf 1810650)) (lf 3547567) (lf 136347764326476))) (node (node (node (lf 4630585349) (lf 1098969576328912934) (lf 4630585349) (lf 4630585349)) (node (lf 66524816023577) (lf 91266713174052) (lf 66524816023577) (lf 66524816023577)) (lf 7315742795) (lf 10939760668)) (node (node (lf 1224996691971784712) (lf 7748299118475156291592) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 59929625468997) (lf 8560172046994641551398) (lf 59929625468997) (lf 59929625468997)) (lf 113643749955258445145505848) (lf 131951059927056)) (node (node (lf 7969822190145161560200) (lf 8560262102494514708488) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66526963769431) (lf 7748542345840383574084) (lf 66526963769431) (lf 66526963769431)) (lf 3178761) (lf 1116992771199696950)) (node (node (lf 8486322024707295297670) (lf 1098997064119549964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141302345474265) (lf 3375457) (lf 972882532000006152))) (node (node (node (lf 11208302727) (lf 990899676537126980) (lf 11208302727) (lf 11208302727)) (node (lf 1564847) (lf 972878680487821348) (lf 1564847) (lf 1564847)) (lf 16175194287) (lf 136350381572160)) (node (node (lf 14161436819) (lf 74774038741000) (lf 14161436819) (lf 14161436819)) (node (lf 16107962574) (lf 1044942872669356074) (lf 16107962574) (lf 16107962574)) (lf 9445854497302812360888) (lf 123155503644696)) (node (node (lf 270363) (lf 1098959680723648524) (lf 270363) (lf 270363)) (node (lf 104576584825608357357961242) (lf 990899677409542212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473689) (lf 16643981376)) (node (node (lf 10994736881380117200906) (lf 6567788569145960087572) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1892547) (lf 3482023) (lf 115455096930316))) (node (node (node (lf 83572078723204) (lf 990907373118521426) (lf 83572078723204) (lf 83572078723204)) (node (lf 13222035588) (lf 1044946171204288548) (lf 13222035588) (lf 13222035588)) (lf 7852679219) (lf 13087244364)) (node (node (lf 14429642899) (lf 7231925392399170682888) (lf 14429642899) (lf 14429642899)) (node (lf 6241804357) (lf 9002983983354093436978) (lf 6241804357) (lf 6241804357)) (lf 974959) (lf 136347495432220)) (node (node (lf 1564823) (lf 1044932977064558604) (lf 1564823) (lf 1564823)) (node (lf 6241869901) (lf 1044946171472969802) (lf 6241869901) (lf 6241869901)) (lf 3359023) (lf 136353267253326)) (node (node (lf 63225878470707) (lf 8560117993903508357140) (lf 63225878470707) (lf 63225878470707)) (lf 7315693605) (lf 3383707) (lf 1044940126843371540)))) (node (node (node (node (lf 1138823) (lf 105014500868134) (lf 1138823) (lf 1138823)) (node (lf 7010591510958326464662) (lf 8560280123490093989908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076870068535266164902) (lf 1008895936929988632)) (node (node (lf 11745239183) (lf 945830694041518088) (lf 11745239183) (lf 11745239183)) (node (lf 129206509461643) (lf 7231925408891845099558) (lf 129206509461643) (lf 129206509461643)) (lf 16712130803) (lf 100065222246416)) (node (node (lf 101715094446217) (lf 9002893888271801679880) (lf 101715094446217) (lf 101715094446217)) (node (lf 119311441748167) (lf 8117540271112959230008) (lf 119311441748167) (lf 119311441748167)) (lf 8657969217) (lf 113261375242286)) (node (node (lf 417827) (lf 972888576092618764) (lf 417827) (lf 417827)) (lf 778327) (lf 3162439) (lf 74773166129160))) (node (node (node (lf 2483200005) (lf 882810542271004722) (lf 2483200005) (lf 2483200005)) (node (lf 136901614297241) (lf 127550328487972) (lf 136901614297241) (lf 136901614297241)) (lf 16846250187) (lf 100066497396790)) (node (node (lf 1187977) (lf 666607518889443336) (lf 1187977) (lf 1187977)) (node (lf 1695823) (lf 9002956955159259398182) (lf 1695823) (lf 1695823)) (lf 136905775456441) (lf 83567178907672)) (node (node (lf 3959644179) (lf 990866692060708872) (lf 3959644179) (lf 3959644179)) (node (lf 6510288921) (lf 909834884116725828) (lf 6510288921) (lf 6510288921)) (lf 3244301) (lf 524346)) (node (node (lf 3825524745) (lf 1099005860212703244) (lf 3825524745) (lf 3825524745)) (lf 17248821465) (lf 3490145) (lf 1044940126038065160))) (node (node (node (lf 11208417415) (lf 107759388057668) (lf 11208417415) (lf 11208417415)) (node (lf 1441222253865320480) (lf 1098979471933243428) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16040714415) (lf 13826023502)) (node (node (lf 10268876947) (lf 7231871349203642138632) (lf 10268876947) (lf 10268876947)) (node (lf 1728595) (lf 7231952437086679138354) (lf 1728595) (lf 1728595)) (lf 9445854496202495295672) (lf 963853888912982040)) (node (node (lf 221199) (lf 107756703219724) (lf 221199) (lf 221199)) (node (lf 138003542139083) (lf 1098986069003436100) (lf 138003542139083) (lf 138003542139083)) (lf 3522845) (lf 136347495530560)) (node (node (lf 11142328850567594852366) (lf 7969741118750436147220) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1925283) (lf 3252619) (lf 127556167467020))) (node (node (node (lf 5033271307) (lf 1044953867785855064) (lf 5033271307) (lf 5033271307)) (node (lf 12027736550504854511682) (lf 990907372917112868) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16443662547) (lf 1117010366271782998)) (node (node (lf 7896026202252887867526) (lf 9002812823478508863496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 5570600981) (lf 7305793459875714990136) (lf 5570600981) (lf 5570600981)) (lf 2105583) (lf 14362001436)) (node (node (lf 4362346525) (lf 945857082320945164) (lf 4362346525) (lf 4362346525)) (node (lf 8389402717) (lf 9002984000946279481426) (lf 8389402717) (lf 8389402717)) (lf 3359031) (lf 14362312790)) (node (node (lf 12282388627) (lf 7969876226739257507860) (lf 12282388627) (lf 12282388627)) (lf 16443580645) (lf 819744752043212816) (lf 12818137124)))) (node (node (node (node (lf 1204363) (lf 882796792805621798) (lf 1204363) (lf 1204363)) (node (lf 9076653868811560468630) (lf 1098959680724369428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 136905372803303) (lf 10939269148)) (node (node (lf 11745222791) (lf 74774038544392) (lf 11745222791) (lf 11745222791)) (node (lf 1053962173196812426) (lf 7969822193439333613606) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577880279) (lf 79169937997840)) (node (node (lf 119307817394313) (lf 8560199052099731406856) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076798002144061571270) (lf 8560280143281303289912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17248952545) (lf 100060658876470)) (node (node (lf 1368103) (lf 1098989367538040844) (lf 1368103) (lf 1368103)) (lf 1827031) (lf 3162443) (lf 105012487602184))) (node (node (node (lf 13221568645) (lf 882806688410271800) (lf 13221568645) (lf 13221568645)) (node (lf 67623924949035) (lf 945853783786012708) (lf 67623924949035) (lf 67623924949035)) (lf 13429788191944845590604) (lf 100066497888310)) (node (node (lf 3422724115) (lf 801715503818375176) (lf 3422724115) (lf 3422724115)) (node (lf 16040714443) (lf 1044926380263669798) (lf 16040714443) (lf 16040714443)) (lf 136905641238745) (lf 100065759117336)) (node (node (lf 15944730714125) (lf 1098953083654602760) (lf 15944730714125) (lf 15944730714125)) (node (lf 123709622509721) (lf 8560235113882099269700) (lf 123709622509721) (lf 123709622509721)) (lf 3408145) (lf 15033172026)) (node (node (lf 7046897701) (lf 882786895388770324) (lf 7046897701) (lf 7046897701)) (lf 106994141370981130044981282) (lf 3309923) (lf 1098953083654496264))) (node (node (node (lf 1122313) (lf 108864469827654) (lf 1122313) (lf 1122313)) (node (lf 680003) (lf 990899676335603748) (lf 680003) (lf 680003)) (lf 1657395039200723048) (lf 16107724912)) (node (node (lf 3691192343) (lf 747672312182259720) (lf 3691192343) (lf 3691192343)) (node (lf 981902380672499858) (lf 7453367409167124955186) (lf 981902380672499858) (lf 981902380672499858)) (lf 16846315739) (lf 1008901980485435420)) (node (node (lf 1319063) (lf 127550328438796) (lf 1319063) (lf 1319063)) (node (lf 138003407855771) (lf 8117513259410799607882) (lf 138003407855771) (lf 138003407855771)) (lf 3227941) (lf 13825065036)) (node (node (lf 1071961176664227982) (lf 1044916484390076436) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8929278100447367282850) (lf 3539321) (lf 860278798225293332))) (node (node (node (lf 13624369291) (lf 120953527591004) (lf 13624369291) (lf 13624369291)) (node (lf 98531217821735768159698950) (lf 1044953867785797668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16846315699) (lf 136350381604984)) (node (node (lf 84628054252200188107210772) (lf 7748461248061741924360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 6241853461) (lf 8117450199120411656248) (lf 6241853461) (lf 6241853461)) (lf 2056431) (lf 16643981340)) (node (node (lf 6509830169) (lf 101162317971468) (lf 6509830169) (lf 6509830169)) (node (lf 68725987057693) (lf 1044950569519480914) (lf 68725987057693) (lf 68725987057693)) (lf 3506491) (lf 15033401440)) (node (node (lf 2007219) (lf 9002893894868871446548) (lf 2007219) (lf 2007219)) (lf 1892455) (lf 963859940119330832) (lf 107758515421220)))) (node (node (node (node (lf 7158066364012550996100) (lf 990896932522786854) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825655833) (lf 909818389160312868) (lf 3825655833) (lf 3825655833)) (lf 131957033582820) (lf 117658683621404)) (node (node (lf 1187857) (lf 666607514460258312) (lf 1187857) (lf 1187857)) (node (lf 42336231399437) (lf 9002839861568947552294) (lf 42336231399437) (lf 42336231399437)) (lf 16577650871) (lf 113259361976336)) (node (node (lf 7969714099905612644488) (lf 8117513223126915891208) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1777753) (lf 9003056044246666379320) (lf 1777753) (lf 1777753)) (lf 3195139) (lf 12214435894)) (node (node (lf 819750800901554310) (lf 115455969345548) (lf 819750800901554310) (lf 819750800901554310)) (lf 106390194929471084095537184) (lf 3539279) (lf 882780300131205128))) (node (node (node (lf 4764803079) (lf 909834883244310596) (lf 4764803079) (lf 4764803079)) (node (lf 516155) (lf 1098976173398310948) (lf 516155) (lf 516155)) (lf 7449927727) (lf 1597504)) (node (node (lf 14161191059) (lf 909801896485879816) (lf 14161191059) (lf 14161191059)) (node (lf 16175079631) (lf 1098976173398310954) (lf 16175079631) (lf 16175079631)) (lf 141303956185273) (lf 1008889885857677336)) (node (node (lf 10478164982626875818004) (lf 882786895388639244) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 123159866687640) (lf 8560262135479863541828) (lf 123159866687640) (lf 123159866687640)) (lf 3277077) (lf 13825065024)) (node (node (lf 1333122668064718884) (lf 1044916484390027284) (lf 1333122668064718884) (lf 1333122668064718884)) (lf 1876163) (lf 3309933) (lf 105014500835340))) (node (node (node (lf 84122371432583) (lf 1044946177043005514) (lf 84122371432583) (lf 84122371432583)) (node (lf 1728707) (lf 972886377069330468) (lf 1728707) (lf 1728707)) (lf 17248952553) (lf 1597564)) (node (node (lf 10268893319) (lf 972852292208640008) (lf 10268893319) (lf 10268893319)) (node (lf 6241853523) (lf 8560172053591711318066) (lf 6241853523) (lf 6241853523)) (lf 14020102025499227619420) (lf 524316)) (node (node (lf 1269903) (lf 828753594659684364) (lf 1269903) (lf 1269903)) (node (lf 9224371956382669815962) (lf 972888577434910794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424553) (lf 16107044940)) (node (node (lf 1974417) (lf 7231952420594004721684) (lf 1974417) (lf 1974417)) (lf 7047258181) (lf 3416479) (lf 909808494965243924))) (node (node (node (lf 9887580933094851559428) (lf 1099005860212703327) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1035941177349128326) (lf 1098999263142838308) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8389599349) (lf 684626313297985552)) (node (node (lf 84122774184073) (lf 828737105475076104) (lf 84122774184073) (lf 84122774184073)) (node (lf 7852499013) (lf 7969885253729721565240) (lf 7852499013) (lf 7852499013)) (lf 8658067577) (lf 8322121756)) (node (node (lf 10805780625) (lf 972885277557686284) (lf 10805780625) (lf 10805780625)) (node (lf 68725718491165) (lf 9003002018643323879512) (lf 68725718491165) (lf 68725718491165)) (lf 3440961) (lf 117656066375756)) (node (node (lf 2007189) (lf 8117513229723985657876) (lf 2007189) (lf 2007189)) (lf 16577798375) (lf 819744752580083736) (lf 118753631862820))))) (node (node (node (node (node (lf 1204357) (lf 7248535588) (lf 1204357) (lf 1204357)) (node (lf 135802102669479) (lf 8560262109091584475156) (lf 135802102669479) (lf 135802102669479)) (lf 16577781959) (lf 927831143637172248)) (node (node (lf 5301985295) (lf 828737101985054728) (lf 5301985295) (lf 5301985295)) (node (lf 99740291179273090748661770) (lf 828753594659717158) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121147479) (lf 783705504295010320)) (node (node (lf 119309428007063) (lf 8117450172732132589576) (lf 119309428007063) (lf 119309428007063)) (node (lf 48934106587207) (lf 8117513249515194957880) (lf 48934106587207) (lf 48934106587207)) (lf 8658034785) (lf 11677466670)) (node (node (lf 303139) (lf 909835981346619404) (lf 303139) (lf 303139)) (node (lf 1835229) (lf 9003056064037875679324) (lf 1835229) (lf 1835229)) (lf 3178821) (lf 8265105228598277226574))) (node (node (node (lf 1409392645) (lf 107764957872170) (lf 1409392645) (lf 1409392645)) (node (lf 8120639513) (lf 1098969576328445988) (lf 8120639513) (lf 8120639513)) (lf 7315742763) (lf 11678277678)) (node (node (lf 1224996691971768328) (lf 7969660047360073564168) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 51132458639373) (lf 9002893904764476096550) (lf 51132458639373) (lf 51132458639373)) (lf 136905775554793) (lf 136349106503696)) (node (node (lf 1269787) (lf 972852293551194120) (lf 1269787) (lf 1269787)) (node (lf 53332287348761) (lf 7969903274725300846660) (lf 53332287348761) (lf 53332287348761)) (lf 3227913) (lf 8855401025763917086774)) (node (node (lf 3825524773) (lf 1044956066809085964) (lf 3825524773) (lf 3825524773)) (lf 17248821469) (lf 3408225) (lf 972852292678778888))) (node (node (node (lf 13355786375) (lf 1044942878508122180) (lf 13355786375) (lf 13355786375)) (node (lf 1441187619047669792) (lf 990893079265738788) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16040943823) (lf 10939760704)) (node (node (lf 1220629) (lf 1098953083654012936) (lf 1220629) (lf 1220629)) (node (lf 15034073232) (lf 1044950569250865194) (lf 15034073232) (lf 15034073232)) (lf 9445854497302812229816) (lf 131951596797976)) (node (node (lf 270359) (lf 91262015537164) (lf 270359) (lf 270359)) (node (lf 121510733439179) (lf 9003002007648207601732) (lf 121510733439179) (lf 121510733439179)) (lf 3490073) (lf 1015872)) (node (node (lf 1433647) (lf 7231871355800711905300) (lf 1433647) (lf 1433647)) (lf 1892515) (lf 3506545) (lf 118760074313740))) (node (node (node (lf 83572548509830) (lf 115455969452114) (lf 83572548509830) (lf 83572548509830)) (node (lf 125357547602052) (lf 111057922768932) (lf 125357547602052) (lf 125357547602052)) (lf 7718199347) (lf 963883580894396494)) (node (node (lf 12282159239) (lf 7453286321284087955464) (lf 12282159239) (lf 12282159239)) (node (lf 7852499027) (lf 8560280139982768406578) (lf 7852499027) (lf 7852499027)) (lf 115457138689183988937637950) (lf 8322023452)) (node (node (lf 8191210140627507527822) (lf 1098976173398310924) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8389369947) (lf 9003056054142271029322) (lf 8389369947) (lf 8389369947)) (lf 3440943) (lf 13825441870)) (node (node (lf 63225610002451) (lf 828743702544842772) (lf 63225610002451) (lf 63225610002451)) (lf 7852564549) (lf 3506559) (lf 1044916484390510612)))) (node (node (node (node (lf 1204359) (lf 860285396503117862) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925158) (lf 9003001981259928535060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1908841) (lf 1116982327987077144)) (node (node (lf 13892722831) (lf 972852292208394248) (lf 13892722831) (lf 13892722831)) (node (lf 1053962173398212802) (lf 801732000385220646) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16712130791) (lf 8855256889685120040976)) (node (node (lf 119307280490633) (lf 7969885227341442498568) (lf 119307280490633) (lf 119307280490633)) (node (lf 135804250415315) (lf 8560262128882793775160) (lf 135804250415315) (lf 135804250415315)) (lf 8657838145) (lf 123156980039726)) (node (node (lf 1368227) (lf 990902974870536204) (lf 1368227) (lf 1368227)) (lf 778319) (lf 3211591) (lf 666607518017028104))) (node (node (node (lf 4630683653) (lf 1004410480989077554) (lf 4630683653) (lf 4630683653)) (node (lf 16711622809) (lf 134148203560996) (lf 16711622809) (lf 16711622809)) (lf 68727060930637) (lf 12215148598)) (node (node (lf 1319057) (lf 9002677715489687502856) (lf 1319057) (lf 1319057)) (node (lf 12322920488879339945998) (lf 8560262118987189125158) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 136905775325369) (lf 10200776728)) (node (node (lf 14698111123) (lf 9003001974662858768392) (lf 14698111123) (lf 14698111123)) (node (lf 8120901657) (lf 9002920942854914785348) (lf 8120901657) (lf 8120901657)) (lf 3293453) (lf 5100798010)) (node (node (lf 7046897703) (lf 134148204101644) (lf 7046897703) (lf 7046897703)) (lf 15101272225) (lf 3514795) (lf 105012488142856))) (node (node (node (lf 13355901063) (lf 1098986074036666436) (lf 13355901063) (lf 13355901063)) (node (lf 565315) (lf 909834881834975268) (lf 565315) (lf 565315)) (lf 8855513644349823500462) (lf 14362894422)) (node (node (lf 10268876933) (lf 7969741112153366380552) (lf 10268876933) (lf 10268876933)) (node (lf 6107619411) (lf 7969822200036403380274) (lf 6107619411) (lf 6107619411)) (lf 2056315) (lf 1008889885857775640)) (node (node (lf 188431) (lf 111055640756236) (lf 188431) (lf 188431)) (node (lf 121510733373595) (lf 8560199086184591867974) (lf 121510733373595) (lf 121510733373595)) (lf 3490079) (lf 8322121792)) (node (node (lf 11142328850567594819598) (lf 8560036929110215540756) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1990851) (lf 3375481) (lf 127550328922124))) (node (node (node (lf 2885902347) (lf 118760074477656) (lf 2885902347) (lf 2885902347)) (node (lf 12027664488512300269574) (lf 115455969345572) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16577880275) (lf 1080987066810892384)) (node (node (lf 1253401) (lf 7231952413996934955016) (lf 1253401) (lf 1253401)) (node (lf 7852417045) (lf 7453367412465659838520) (lf 7852417045) (lf 7852417045)) (lf 2105567) (lf 14630469660)) (node (node (lf 6509830173) (lf 972878680487821324) (lf 6509830173) (lf 6509830173)) (node (lf 6510321693) (lf 8560280157574954451026) (lf 6510321693) (lf 6510321693)) (lf 3424567) (lf 123159932829786)) (node (node (lf 1089971177395601554) (lf 8117450179329202356244) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15638241477) (lf 89619861864464) (lf 105015306240036)))) (node (node (node (node (lf 1335435) (lf 891817740720455718) (lf 1335435) (lf 1335435)) (node (lf 1515577) (lf 91262283989028) (lf 1515577) (lf 1515577)) (lf 136905372803301) (lf 1335324)) (node (node (lf 13892706439) (lf 1098953083653816328) (lf 13892706439) (lf 13892706439)) (node (lf 8634058124478159274122) (lf 8117396146029278461990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577880247) (lf 927820693310537744)) (node (node (lf 119309428072601) (lf 909801898767892488) (lf 119309428072601) (lf 119309428072601)) (node (lf 8191327264458147414166) (lf 990893080339775544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303889133792) (lf 12214337590)) (node (node (lf 3691372583) (lf 972892974139195404) (lf 3691372583) (lf 3691372583)) (lf 1827023) (lf 3342667) (lf 860285394489851912))) (node (node (node (lf 13221666949) (lf 990893079467360312) (lf 13221666949) (lf 13221666949)) (node (lf 11585104751532957909018) (lf 972875381952888868) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1957999) (lf 10939269178)) (node (node (lf 5570207763) (lf 828737101985251336) (lf 5570207763) (lf 5570207763)) (node (lf 13893197967) (lf 9003056034351061729318) (lf 13893197967) (lf 13893197967)) (lf 136905641238713) (lf 10201022488)) (node (node (lf 18143888187405) (lf 81366276538380) (lf 18143888187405) (lf 18143888187405)) (node (lf 136903762043033) (lf 945863681135755332) (lf 136903762043033) (lf 136903762043033)) (lf 3457297) (lf 16107044922)) (node (node (lf 7046733833) (lf 945837291111481364) (lf 7046733833) (lf 7046733833)) (lf 1892581) (lf 3342691) (lf 81370235961356))) (node (node (node (lf 1677795335) (lf 1098987168514957382) (lf 1677795335) (lf 1677795335)) (node (lf 1614019) (lf 1044942872669356068) (lf 1614019) (lf 1614019)) (lf 16175194345) (lf 16644333688)) (node (node (lf 5838675991) (lf 9002758780282980319240) (lf 5838675991) (lf 5838675991)) (node (lf 1089988771729391762) (lf 7748515314347014651954) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16846250203) (lf 100059853537308)) (node (node (lf 1319055) (lf 7248052236) (lf 1319055) (lf 1319055)) (node (lf 138003407790235) (lf 8560235117180634153034) (lf 138003407790235) (lf 138003407790235)) (lf 3260709) (lf 14362001484)) (node (node (lf 1433745) (lf 1098959680723828756) (lf 1433745) (lf 1433745)) (lf 1876069) (lf 3187075) (lf 882810540257738772))) (node (node (node (lf 111061010333835) (lf 127556167499880) (lf 111061010333835) (lf 111061010333835)) (node (lf 127008023109831) (lf 118754504278052) (lf 127008023109831) (lf 127008023109831)) (lf 16309182643) (lf 684626310076760080)) (node (node (lf 84628054252196339615170568) (lf 7969822176946659196936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7852466245) (lf 8560172056890246201400) (lf 7852466245) (lf 7852466245)) (lf 2023663) (lf 1015836)) (node (node (lf 4362346513) (lf 1098979471933243404) (lf 4362346513) (lf 4362346513)) (node (lf 8389369933) (lf 9003056058540317540434) (lf 8389369933) (lf 8389369933)) (lf 3350935) (lf 136355548954736)) (node (node (lf 16443138197) (lf 8560199058696801173524) (lf 16443138197) (lf 16443138197)) (lf 7047274567) (lf 1008895936393117712) (lf 108864469516324)))) (node (node (node (node (lf 872488965) (lf 1044940128051331110) (lf 872488965) (lf 872488965)) (node (lf 8120639543) (lf 972868784883023908) (lf 8120639543) (lf 8120639543)) (lf 136355080093924) (lf 117660831105052)) (node (node (lf 9346855575561) (lf 6789068426640514777096) (lf 9346855575561) (lf 9346855575561)) (node (lf 59929625469003) (lf 7453367402570055188518) (lf 59929625469003) (lf 59929625469003)) (lf 2039929) (lf 117657408552976)) (node (node (lf 7969822190145161576596) (lf 945830695786921992) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 6510288983) (lf 1098979471933669432) (lf 6510288983) (lf 6510288983)) (lf 3219847) (lf 123157516910646)) (node (node (lf 1035927981531652258) (lf 1098993765584617484) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12987084341976450695200) (lf 3424599) (lf 891817738707189768))) (node (node (node (lf 4765048839) (lf 945863686705791044) (lf 4765048839) (lf 4765048839)) (node (lf 516151) (lf 882806686598234148) (lf 516151) (lf 516151)) (lf 7449731119) (lf 117658683621440)) (node (node (lf 14161207443) (lf 972852292208590856) (lf 14161207443) (lf 14161207443)) (node (lf 15101190289) (lf 882806686598234154) (lf 15101190289) (lf 15101190289)) (lf 141303956054201) (lf 10201169944)) (node (node (lf 10478164982626875817996) (lf 972858889278226444) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 136354006220952) (lf 972885278900027460) (lf 136354006220952) (lf 136354006220952)) (lf 3293461) (lf 14362001472)) (node (node (lf 1333122668064702472) (lf 81371108507668) (lf 1333122668064702472) (lf 1333122668064702472)) (lf 1876131) (lf 3342701) (lf 101161445556236))) (node (node (node (lf 684626317392527492) (lf 111057922941002) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1613893) (lf 1044943972181000228) (lf 1613893) (lf 1613893)) (lf 1974505) (lf 117660831105100)) (node (node (lf 12282175639) (lf 1044909887320309768) (lf 12282175639) (lf 12282175639)) (node (lf 5973368901) (lf 9002893911361545863218) (lf 5973368901) (lf 5973368901)) (lf 14020102025499227553884) (lf 5100797980)) (node (node (lf 1564827) (lf 1044926379994693644) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 8560280153176907939914) (lf 1810525) (lf 1810525)) (lf 3162411) (lf 16643981388)) (node (node (lf 16107552912) (lf 7748461254658811691028) (lf 16107552912) (lf 16107552912)) (lf 7047258149) (lf 3506557) (lf 945837291984273428))) (node (node (node (lf 9887797105876965343236) (lf 134148204101727) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1035945575395639430) (lf 127550597431332) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13724936103172250681444) (lf 79169132396560)) (node (node (lf 101715094462613) (lf 9002839845076273135624) (lf 101715094462613) (lf 101715094462613)) (node (lf 6241689621) (lf 7969903268128231079992) (lf 6241689621) (lf 6241689621)) (lf 8658067569) (lf 1008926169741606940)) (node (node (lf 15100813465) (lf 990899676335603724) (lf 15100813465) (lf 15100813465)) (node (lf 15034196186) (lf 1044953868054364248) (lf 15034196186) (lf 15034196186)) (lf 3473729) (lf 1008926169741606988)) (node (node (lf 134152768077972) (lf 8560235087493820203028) (lf 134152768077972) (lf 134152768077972)) (lf 15638257863) (lf 89620398686232) (lf 120959097602084))))))
set_option maxRecDepth 524288 in
private def p17752 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9d2157c38f055d14862c285208b0716142c1453b8b0a14ea0a8c5af02a1152e2d7854a8aef16bc2cd45398b5e14e22a3c5af0a8d156e2bb855a8a6315dc29845298aee14a2000c5a3000114be2d1852e8b8317142e1459f8ba6167a2dac5dd0bb515ce2ee85728b6317942d845a18bca16822ccc5e50b3115c62f285708adb17942b645b38b82172a296c5cd0a5915462eb85508a33175c28c44e78bce139a2d8c5e309cd0ed62d983b48aa316c41da454f8b6a0ed20a8c54f02a114862a8815080031484000451d8a3a000228cc519000108de11e8236847308f411c434587160d12185c38d06150ac61c782b0850b094c142439d87120e721cdc38907352e3e17c8b8e93f705ec4fd426984ae09a25fac18f17e92fe612e8bf89717143c5c54bfd87ca2f020c9c2510325099e12b8266872700dc5d341d5848a075215dc39705750d661c9835884c7095c131429784b60a5a148c25b05210a3e12d828e841f090c10742138486084a10ac24304290b4e12e82d28347063c0d1419f831e067a0d2c18f03490b6e12e82da85ab097416a419d831e067213fc25904fd0c6e1ca831a86330e5418c420d84860832108c243042107be0c881ee85030964140427d84b209f213cc25904f109ee12c827a8527096c149429584b60a5216cc25d05b10c561ca8314862f0e5418b43b187220ec21aec39306b90d6e1c9835a97d308b455043d387a62ff25dac24317692eb60c78bac84d700dc13545438ba6150a598ca3f060629320d0c40b03412ac64e389d315620be4553455d8ba615724e5c0e1180a04722b7c5d30add02564e58c0281230254048801c95470f140098bca9543090c24980df042127ee1c4850f073927364e682e105f60bdc4f549cd939a0bbc17589ec939b27ec1818b30843b08741108be8843b1ae410e871685af097416b49c7938e2a8c18189cc938f0bec17b89c69397306c4e583031541306e17782eb138d30661b78bfe982f05b460ac12902792cce1778b3298270c0c1778b348a9b16142a64bff82f62ffa5f6cbed14a226d41748a5487430e241d04269806a09a2608c401083d303e12180df041917462e985d0981b0e240b7836f0739302e019805e932b0a6c1548994981327d45a082e31671301e5078b4705da2dca16bc47705ad30161ca8b9517ea126418c4c0393a62ab41768aa685af031416b4c018d9201643534bff8712143c1ce85ad04992ff61e2801303452fee0a9815b023516de213806b076a070c2db85638aee158a5fcc0bd05b12fde5f98bf5808a068a5f9c409080a13ea0f5c18d03d52fc617182ed12092fbe12e80bd05ad2fb65f689b705ca26ea5f6c2ff05da29b25f5c25d05ad2fa635a82190d712f9e0be8122935309641ff827c9327063c200819e931f020c0e74983831601ac0e2497986520c9c3b9429992f20a644bf829b13510a664bc898f0532260a4c7c29f12f3264c4c782a512f12f9627984e909952d1627f84dc85430a8414e8b4497c7054c0ad811c8b13168c2c44be182a6056c091453f8b4614fa5efc45d08b213ea497c2a5054e225248ec91d06020ba4490491d923a0bbc4974b9588162e525eec50304952f6e1f28427031601ac5e081c30abe154a5ecc4ad097a13ea2b5c5d70ad52f5e5eb81b3035a286a5ebca93035228fa092c12507d20f945a6412594b20f8452d4121824205540924b8b84762e2a5eac02504c106860c7805103a606825e9c5790acb17942b24bd18b4e15262ee8548979f03840914bcd8856113a5e5c18f03412e560c78b9497930fb425b841a978f05340514bc5871205ec5c5839f0b5b1604291c5af0b59133611f82191715099e01b826683270fe401f827280330f5c00c8b0f07de291457981870062064c00c8b0f07de2bcc5888bb700322c3c2ac85230b120fbc579824f148a00c41eb82608993133427584c8977316ec2aa4019803223dc0db8a4484cb136c1558434803309945dc801915e52f0e28d85869773097c5dc840f07e52eee1de83b704f909961de8bbb15e600d41324bc1830e00a40c94bbd884a10ca5ddcbb916262eec0198bc097772eec5dc8b13077e0ef45de801c97830c0c4f04bbf830e064a5dec30313c20bac05e8b048b7717342dd4bbb948a01145dd4bb996222ee452283f115e600c40c383d703252eee0d58a94977315642918589148a0fc45798031049e0f5c1308bb7855225ba5dac49d01d608425d9c0ad00c5006600c800504c92ec6006800500c503f608480fd02cd16561f481928a7b155c2e0853c8a5716542eb852a80d3129c25884fa80cf01a40018066975f12ac25d84fa975b1004102804d034502e605d80b902cd2eae1cb844d05752ea606f8229023516462d185908b1b175c2ca451b8a3616322afc5d70abd2e9e12b8264974b03840b3458f87ee09c228fc51f0b1d2e8e21a85950bae16e25d0c3ef173909ae12b83f104d52e7e22f841c973b095c1344b9b8b5614de2e2853697330394074801c81cf039c071801c81b7037406d801c972f020c0524b9580a2068a126c23b04992e4e5c982dd05e22bc25c9caf305ca2c12581cb9316060aa45774b9385460a7457c44f185fa0b9458544ef89e213bc5c8c049009a059a5c7c2df05e227f25c6cb8d171e007c0118936971f2e3444c802911012e360108027005a220a5c5c17b0495) (ReplayFast.packedGroup 6 0xedc40b418d88da2faa01dc2330f26206401d818d07be0f743f9418d908e0fac401403b903208cc01d88470fe631a40db879a807700ec409879708ca1e8c0c687f7036e204c42a83b5084e20a20c6c7a3031a20140db8466831b1e8c1fb8465031a093c12182450f2a31a43c8803d004a06740cf800d07821fb421381e70a9e1fe42c8871505251e5623281b718d20ed421387948f2f1e5c3d788308f2f1e5c3d7c243048a21dc0ce403b8486091401d87af0f2e1fbc43bc00f03de0f0c0cf47ef848609140ce4797848609143f7819d008a06dc3cb47af90f607d4418403b8076211c3d1c80310ee31a43d687cd055216543d0c58b0f3f156c5fe4715855a09c22c7c06b00fd00ee38a8c79007631a43cd403b8076119e63487ae807700ec2138c808077321c2c783b508ce00ea2c7cc690f4100ee0188243048a06740cf8c69007600341e087a30a360a542c3834704c20a943d443b5990e093c644818d076a147c01dc813048609140ce819f18d200ec00683c10f3e1e8414982ad0b1d32264098243048a0fd41fb81a5008a1e7a643c29b00622efc2ac8c838b120982640cc690f2931e638a8c690f211c564098243048a06dc0ce819f0fe61fdc402803b001a0f041fa80250fda079c3fc8293055a163c28d858718f216520f3c427049e0634121829b00e209842c385510a3207a40f3871498f30aa43dc48198466090c1228819076e067a411c4270aa110a62148286903f0f041494819903208ca40ec38f010e054240dc2ad013a114416448198486091440bcb9d00060672409c243048a102c02881a48f27090c122899284671e4c119480f88be0b12030c0ad00c11fae1fb826c8f27207441182fb06060bbc40d881310321fac2a9851b101e207c63c83bb174e313c0038793102e2faa63cc81d10460c0c63c481d9906207417f8c80990720846414c85808e09fa641c81b05f232064098c7f87e2098a408c3a306791fae3f5802d030e2efc2c283d707d6208c40982690f261fac0d981fb102131ee12883f70aa120861d183868fab0aa413042338faa07e43f58233103e06d44084233846620844118c7b10260fb41314c7b87da0be4176881b103212d4236848498f3098c4094c0987da12d424283c3083d2086119880f8606204c406c3ef04c51ef6062847703dd08ce3de87d5104231ec3f581fd10460fa40f9880f17fa31e4604855509b616ec219880d17fa156429785530abe00a45ed898300d631dc119843b00fe05ac2d1813d0a9615a263ec0371741302663d87eb17fa31e46044c7b884e203263acc7500fd31e6154881307de0aa4133881298ef01ac0404c758a5a155240bc305061a205c11fc3f7007a08fa639c3f104d131c61f7826898df09140568c6d88be077a635c46d17f131a6121824518cf01140ce430b86520c2a23ac23d09a616c2238c47508e1137e26984de988f021c6234c6581c204722f1c5010bc5022e28984c681130224045801c98c72f74125454d8252134c11b40d989160364101430b81ae121c18541ed86fa1532073c0e7003a07b410849798d8a25e43b44c6186561b2262fc0eb0635317662e876b06621b0a62ec325064e1b225b0c48709452ca614c82a116520aa45b04bd5818602fc0b34b5d96ba268c14e8b3e97370db41968bfe847308e42b9c5730af5108e0bd8bd4884310841db84228baf05ac29c854b0bad09ce03d816b04e62e6c0514c5b82de09ca2bac57502793166075831898af038418c45e3873a178c26e45218a42167262ac599014915d62a585748a9b04a4269854d027d314e03f85310b1531460008560808700cc021801c989f00d45d34c4d81be047a625c24d027e31262a5858097df021405145bf88da2fba21ac4350a6216fa24ac49509f5311e21f82ae88e311c427d41cd887e0732291c5810a460e82622c5190aa62efa139c3750a0209ca621c12909a608e25d2c39517493106281824d09be30fe2da857a987b0cd45e745dd82f6177261dc55b0b1530e65cd83a08a6715942994c3782fe0ec261ac24b068a03e2619c0e7042530c60b683750bb930be06f8210985b151c229454d89be15342f04c2b82ae058c08e4c2981be084a613c401184b01145e54c2388022f2a610c5030499307e21c82ae983b102c13f4c1b87ca2ff4604cbb908693016064813c980705b45fbc50d04992f7629c858097ab143c12645dd8a1e17725e8c3ed083d2f1e2e08454978b04a409f45c9827e2f4413945478b0617222a0c5490a810d162a38580859f010c031412b825613441678344972f09cc2e3c5230b8d16662cc8532939702b4033498f887e073a2f3c40117e9174e05285d308a917960b181228bc716d42d345dd849a160429182728b4b16c42d240438082010c0b345db8002153a2ebcbc7027d139e0a884e68ba714ec2e445cd810a02922e5c375073916de0c585b68b8b063c4e545c3831e2fda2d7c9cd181109961f08264847708ec5e242a185460a822d1c241131d166e11d8bdc8b2b093c5ea458f84a2163a2c2c02d0b29133628784cc839b09040e641c1831607020e2c18b0389070e0c581c2873f05dc5cb427387120e7a136c25104d908fe1288272840708fc10141cf8482073a143c253050d092e11d824a849308ec12442478476091a130c24f04c109be128826e84e30944138427584a2)) (q (ReplayFast.packedGroup 6 0x6a454e4ce3835a289a2edc03f0bb5338644281ab1125337e4aa81b1128d337653d81b1144126ee53689bb05de29f261dc2df14e1287653281b11439288e51281b114fd234e4ee89e905d6277a3cdc79b18763242461c3df171122c651188cb118622c40d788b69197232c0da81a711a5232e46588fa944733740dc81ad0366288a66eca99143206c45244a99836e06a454c4cdb880a2f2a465c1ab1195336666c830305da2c2a66ccafb05de2bc2634cc691515248649088a1114a0bac457492199b20c0c176892099b32434177890299af0bb453848c991be06ac4644cd594a226d41778a5a99a70c843b44cd191ee29140d48a94999f1d7c111873a999b1cec11086be9997332c0d881b7142d332e51681a91511332606d812296f30b7c17b892088ef11dc59f8b4d05c22cda23bc47705be0bdc5bc447797060bac5b540c588ee031265dc02d114110d6213806b086a01fa65cc3e302491af635886bc8b8f142c2e349d58a1a27546014caf82521e8a35eccbb0d7931865ea82d48ed732e419783230ed527f64fe82eb13dd30166308caf0d8916b62868452884705ec28783a10b5a108a596c54717ed1ac665d817302da1ac2594c15b02c601dc06d45e388560ad414745c982f21722150c47d06560db42f1429985322ca415082ab054e2cb22e4c07b06e617225b0c37b1809172e27e83310b95139e24384e68f2f1e5c5b04cc7866a047a33fc17302d219fa062c0c505b1331606381fe81f7152c07d4caf865e32ba49fc9b9005224fa661cb1b12e60aa457b4cc18a1a092a65fc0bd01a132f606c876a8503100c1404727890e12243934cbb82f605bc0ba86ac99731b0c19086c8996f31644bc4cab880609e2227c3b7089d317627b8caa92f331744bc46bd8d7a05a437147778a1214343bb4cb58e7e0c843a2444f8772113a659c42b052532c6025827c995f0cb43b94cad802a03421cec0c906f61404196839c844b0894197813c99570d0c18c4ca987f610722cdc3c30792113a09ec0c902e60dec2cd857d0b02150c2a5813c994f0ccc62c45a9831e0644107439d82d20e742d485a70a86152409ec13d01e9329623a84d30bb3176426e457586f61534094857498f316042a58c169403112c63c49f394020b7c4f94bb796222edc5794ca384ba096418a4a4f8436293a072c31901ca0c52650c3a30985327e06480fa8a831504079421581d608521cdc36f073532760f781fe99370dd44fd40e581ca0b6261ac50b07412c0e05c80ec818303040b3496b960625d44b4829b12d52e2e49889150546224a0a5c0eb0425051e19984ca828b2d944d5829d1691050e2608b8a8283130421040fb828205140a140f781f6051c07b413d829604f252cc50914b1299e02681a294b305cc61a495794b2255c14e8a66993301445e54b69809a2da264bc24b0f2e1292630c32d18c132564f88c8314252e2e25c83f296d308140d1452382f6148a2eac33518ad008601088b88adb173c2ea856d0b06080c0a3824a8a47143c2918b8a949f1224252494f808e26a24a6c94f149e0a8c4a6494f85520a6c4a749af969a2da414e89ae9927011c13e4c69816a07aa5e9c17717a5170e63485c2903b090440e412b86d204aa648c3eb19211f3601887cc984305b46104c3d82fe30f22c2c1870b0932460188260991f289c4d883031435070e0358427038532361a3829498b3127462c43fd87f60ff427d4c8b809e09ea644c04b02cd321e3ba832d0d952f4e1238bd30b45320e17e830314191e4e01d81ab0f25182e0b980f48c13182430583d48cef05b40bb81730ced320633683270ce131e622383d48477143c11d42b1810a10e41584c5f80ea0d3c14a41eb88ca07aa625c76b063e1dca411c18b07b2208a3d0c7a104c130fe2c68286987300cc5d949fb82f6143c12585ad13f530763ad85dd0e75148608789ca855f14841574bf9987202925e3c58d0b0e0982040c02b010214c42c5826097830f7c5e04bb9807e0fe413842db87920b6a2dec52f0ab22ff20e6c08703990e5e64185bc87232ee40ee839707220b1a5dcc391072e0b125d1c50d087205dc565c9d50495171e2e384549423143412449d5978e15fa4c1cc3f09b921de022806480c30114019810d00c121560288c1c90371444265411784c600de01a803700060b341f883ef022e0b8c177881b123a2084494481b8006045c17482e305de206c53e882114f1211e0d88a2690530e8c162481b8006045c17781b71051109621282a3050e206c41c4829876e2e2454089ad105224ca41cc06d054601fa414c00303522adc5e581c717b62b2a08bc3b7022e28444de88ab128606a44e78bcb038e2f6c4ea4117876e20a44568899110206ac44d8bcb038e2f6c44e4107822e041c0b34831836e2702414c1b713820b8417389b9104226ea40dc81b0865147e28f8270850f01b4212828690330fdc01e8270902f109c4c1428785460a1a409c49d18bd1fe61dc83b7056609f43fbc00d05251fbe036842505462e8c14347cd8052008c44447b9868e2fe23d7c1eb0ad6154a3c5c7b9007606ac0d487cd18de1e2a3d1c16d189504fe09f8c490b351e6e1f58031177d1e5e2c185d48f2b14241254793834e20e238ac4270865153e0d3883288cf077420e43b5835600ea122c24503bd0996213826484672ee421941e7833e) (ReplayFast.packedGroup 6 0x2a340c9837f00ea317c14883c107720af420e437f85560aa401b8adb075207ac41783a315b20a8c56a83a70326178c1bf8ad7060e15d461a882c8aeb00fc1fc82ad04ea164c2ad8037055214a20c9c03705520aac56d83a315b20ea41d382a315aa0d1c1a6834f15ae064c15682b315a60fe401f830704ea164c2ad852997fa28c20c9c2a9006e20bc0f58ad715b2031c1518ad514662b4c01f8307105a058c18b88e711ca007c0c987330dda1db42c9807b0aea14a40b4805a905b2b6441781eb14660ff405c8167146a28e40688cad0ed6000c6598d15105928e60f5882f01fa03fc47281ad159928d618a8ba5092232b4686829294670ff467c89a9196203a40b348eb806e0aa40f5882f05562b6c1518ad511d60d1c1a68ad71466107c0348adf175e0b8456c4a3388ae0ad4162441987860eec20c48eb85560aa401b838115b50dfe68487b8811b0aa401b81eb105e0aac56d82a315aa023456b83470f72178c68483a706fd02361548037011a2b72474c34d1869050e1a78380811b00dc15482a315aa0aac56d882f03d602344728401083e2e7c15480370f8e28c41708ad9028606cc566441f88be1082046c401083e02341dc8c5e811b01140198c2510ee018c04680fc883f00cc02280610bce0194550841e91cf02b422f82c88ff310045cf427d8ff20acc5ce8003000a207c13e47fb856609f201bc037000e2e9a01bc8e90ff60a8c15588eb0ff620341318ba7006e239c57148eb91d628cc435880d15c128ce4068ae691d723ac43581b7147123ae0db8a3291d30eec13148e7836e28d23fdc2a305561fea437c46d10d70d1c16c47fb84c6313c5d383b911d6239c0028037191a23a23e3c3ed07de2b7a305c4930c15129619084a48f4b0dbc11d47a197ba028224ac7fb092a07ac01d87a1006a06a43d247a190d612545d081ea892b21bc3e387fb08e300ac15483e30f410e561ca8494829311c40f740a783a22f2a050c0a10292029a581c5050afa15fc2e885c119fe12924f0c15902ca0472158c08518aa0ac211ccc03025208e24cfc5330149234e24984ca909f0d24169484b99b2234a2e7c0c5102511d624384750b9e340a41fc2570a9d20ce27b8cdb042520b65818166904f11f458c47f387d60f7c57b47d785be0bdc4cf47c195e62c1417689e088370f1c1df841a81c731643a6814a8183090c07180c10423124c108454f87460a620f5c03b0fe6209c3e0884b17fa2f6c2a9856b0a9e213c41681a7106607e43eb80b5032e07aa416c54f109e090c41687bd03e620fc17787d68a9f1fcc01d81fb0a9d2826159894e93e727cc5048b3f05da2daa4f9c9f305f20b8c59b45db8312176a629cc530b29349622f84ca826307d45da412f826204ba691c51b04d921b643682fb0fcd04be097801c9a3b346c68e4d219a420bdc17982e1108a0d1c4204d2190860bac17e8863068e21a23d1c07b0f450d760ae835c89ab135426b83d4995b00146564d1f85fa21a23d3c7a705f61e3a68ec7e305f621a268dc2f306021f825e3c02b178e071268cc51117cf124426147eb801e0342142c035189507161c7838b038909be1c7838d0fd507160368284825b00f4137406f8abe01bc0e2812d0a31017602e8be69a2f0cdc67d4569810e15a268ac243092613ea689c0511a252e465c881a49a27102c13e4d1189320c62687c3c11a1b0ee420f4d0b80b21aba684c47308de13ea683c2e714a129b61758a6c9a0b10040d1467d82d205ac33e446b8d7e016434d446988d611a427d479782ee14243cb824a931f021c4c744a382ee128a589cb0516260bac57941f781be05fc2498be9045a047c0fb808a9a07121c19484a498c708bc210460b845a30a22cfc17700b2128e63180a48617035c2438509049615f42a1859f0ba2182c18582ef0945340614582ba99ff139422a486b80761fec0d5886a99fb0c4c027827e99f7124418c4cf984f232ac20384fa99ef144c19c83b099eb063c0ea404b809609ea679c177049915a621f8c470ad2073a66bcc630145334e06f811a8a7b14f40654b3596860ba459a4c9988da0b4a2d8c43b0b61320666b8b4a86cf0d9c23e8c069897011c0314c35885a0a3a2b4c5770ad130b62868c2d04912a761ff841c952f0bfc1768998816f02dc05a8ad68cff05c433f414b893a052a3a6c40b19310abe1c782ae8e4b334c62547198e4a1c643a647258432088c3924719843e1c622e3c5c718691c5e54b821f04461c5a54bc72104321d12510c1af036a2882335ca9d03562932307ca97162a06ac523433186623204307433186621834194866a86630cc4192860899a70cac66943fb87f633c61f7841c99df16bc4e682f905be280a1a2c345048d336e0228cda99bb01d41a9813299af2ddc1768a12972f2e5c66b89c0972f0bac18189b691a32d2c0d58aa68e5325844ac81ab13591c6e38d821904461ca2285ccdd11a11016202819e88a7142c5cb845299db104c4ea4885912606bc4424ceb924a233c0d588be91bb2f6c46e4a23937e0bec54148d591aa2ad453f81a91261235651188c503562352511c1b71445151e2a38bf68ea3151c123471b8ea2087c38d45ad82f605bc36e45478a8e16b2214c071085133a617d88a091a3234446081ab125522e646388b90606226266eccdd035206dc5594ce792aa06a44af4ce58366))) (q (q (ReplayFast.packedGroup 6 0xf2e11780fa86b3015419742dd86d608ea12dc25b03ba195212dc3cb0c09019607d822b00c9096629b857f048d019632a863d06b2019407d83cf04b62a8c292825904ba204c302864f01ae0b721e7c0d302c6147430282dd82e60b741e5c0590be50b76161823f01f2151429b864d0b9a17ca032c0fb092614441ac82dd00ca117c26240658016004c03280fb096a076c55188b086b303ec11f80130016182c32a83590612149c031435981f60ce41e541f7867207da18bc5f302ee08fc28783a106b216ac32685370a4a0e7c31442c3862e0b0c1e580fb047e004c005860500c60ce418443bd8c7a08fc60c861885870b0c31882190c790b0e18b821701f60ef41e284930796144c30282c30672107426543cb8c7a08fc211865086cf12d44584359810a2fe2197c45f11610c5e110863c85430e7c29985a284b7124c10940fb81f618e2095c9af132a2cbc151898481f718641e783bd090a196400d8257001609742c1832f070a197426980fb0cc20a841b3812b01a20c5c32f40fb8cba134c19783850b060f3c1de84850cb213f412b825b04ba11f45b18b73168e137414e82ed01f6177a197c35909a60cbc332435986b2160c1e5432f865e0d622c1c37906f619921e5c659065e199427e847d09ba17842c18c210c790d661ac84cf07950a8632c82a10cc50f2e1c3865904ae096c1e58299054305bc150866486b3096c12e838706b10f2e12b825b0532198a197c23f04ae096c41f830a8647104c68142dd87a608fe19783cb063a08fc16e8323105e19422dbc51307610f2e18f864e864716dc32742dd8646187c1e583c5077a0f3c304823f0036095c005825d01a203245c789ef05ba27aa2dbc3210cb10abe15782f705be2c2a2d0c15b023d023e04782ba89c3140c251423f847e138432845918a1a1152270c31f0b2108fe32584e10b4208fc32a842f0cb908fe2c8831d04ba243c2db829d047d243e4a685908b6f095c12c825d166e0c1c59145a1858617ca270c59106be18640b5807b0b6e18e432e84d30b42243c4ab854b08f60a6c2ef84e086470c8c30245b784b2096c12e8987060e262a2c8c64f065f0c742c8832f063a16dc302495784ae0974487897b03fa0b8c49e494d84b2096c12e8b59060e2d42487c25704ba1f5c4bd82e113090cbe19786588b6f096412e85b68ae715cc2a6416182c213ea475c21512f9083e249820e91cf061c014806d1889149e0ed8aa287a70c24056852706110c2e5ae830b164e0a8c4be430b85360aa44c64309877a0f1418483d306162e7c472c8e5155e06a453a48e5836e06c450f430b91ca33aa184c30b0612239449281b5117d23961de83c5173d0c2612c890f04ba204c327891b061223dc114822b0c7a181452c86588617096412e88130c9e23944738229045618f4302865902e60c2a473c8e5077a0f1452281b7173e2c3a472c3bd078a06cc0dc8b9f14e920be2898c36905b13cc27484c6905705cc1108cc0901f282c1768b6c8f8f0c7467745d382f2028a18bc0e1062d10e628280850872104c2e94733840e068a18bc25904ba0cd418b45d999be06dc67345b781c20c5a2d0c07b178916462488ca28a5b05fc67b452989220ccc65145278026002c0314525889a096412d80990575147e5b782ed1419147612c825b08860aea268c099175504ae268812b09fa11f42d085d888a710bc22944ef929a255a1c0c21306ff101c24e8c8485df294c53582ed13710b4627b84ed09950abe57882e115f509c64fa82f313dd08fe4d182df133908563eb899705d626920c9c9f105f62d2a0c5c02f04c102de08b8ba6811b2f0c648405b893a085201bc3470189007e154803700b602dc04680af1762007a046c0370552016c04680b7816e2392046c03705520a8c56a801f00ea07ac4178005015a0b3a00fc0370552007c546805b035628c200fc03705520a8c56a806f15a606541558adb0162016c0f5882f03160f045f98c5f05260e9c23082b7059602bc056816709de239400f8561011a06740dc82051599062e01b82a90326157c2a98528803f16441fb825107b20aac154803715b60a8c56a801f007a206411f82ad0ad20a4455d8347031601ac2db8ad705a200020c9c2a9006e023461288e5006e0aa402d80b7836e28c2046c037055202da02dc2a9006e0aac56d82a315aa2b7404689d900b62a34200845f083a0ee43e38a310b0a154c2af8193191a0bbc56b4193855200dc0068bcb016f2aec0e381c2816310b41a6829480df0acc689405b806e0aa41518ad500b60adc39980ab0591016e01b82a915760aa401b8add08be0aa401b82ab15b602344ec802703262b4c02d82ad00d60a8c56a806f007e0fe412881890a3e1472037c2b5016e0d1c05b80b103d620bc03782cb074e02ce68482d880df0afc1c0405b806e0aa40c98ad3007e0fe41288189011a2764013882b05562b6c1518abb00d6109c1bf83a315b21ccc164809d015a2394078805b0a4a149c2af851b00de146429681c304e202cc03e81c9039604dc1574733806e0aa422f8adc86ff00dc154880f15b9064e01b82a915ba07ac41782ab15b60a8c56a82b3135200340278291069e059c1d4880e811b0aa401b8add05462b540468a8d11d6064c2ba837f15a60acc4d4800d052115d603982b705210dfe01b82a905562b6c47582a315aa) (ReplayFast.packedGroup 6 0x7ec09841e38906120400841cb8e9a3162027c04f1911072603d85d6812f025c00b419184523132029c3c708020ffc0298016830b14242c1821b091215b20b8c4f709da1312097c37108a5039e200841c8017002c26a40db801604ba06ac00b1865032e0058cc88113002c594407d8016280202fc00b0111015e00580e68087002c021401d8016036a00dc00b1731005e005801c8023002c1ea4009803607ec00882010036085c0e48191031e015c11881f901de00245138a9112c22ae44128a8b13a600b45fe80b507ca109c2a985590aaa157c29f85bb102e032c0f282350272005c32282570ce9005e1b381850912005c2f486470aa213f421e8ca4802f0d9c12085090492095c2bc85b10861002602f801b0022080402b81f90462085c0e482fb0602002423e865a80130efc0c780090c8a005c4fd857d0ce215bc06c866d066a01f202fc01b00ae07e410b81c9031e27444d889391386109c5fe85530aaa157c2dd881704ca017c322862318f2005a02fcbfd0aaa16ec1f0836708fa10c43128647087633b202bc0110036072402b821706ce08bc02f81710bf6189406a81731736091c310857d0af215bc2b28203131e139430d82bf17a617aa0b8c0c707a20efc1e6818f078e00240b682470afa15bc06c80c90c1217fc30884d306f6095c17d89fb0c1a0ccc03ecb9d138d017e30080c90c29015e24f80110036085c0e48191030a063c0fc822f13a2274c4d889c51272270c5fe83e108ca00a42de806b0aa6155c2aa855f0b6616ec40b847f04ca078c26c805f0bd2180430a851901aa015c1ac405f8022006c10b82490afa16042a1854b182e17ec03e80d502e10046008801b00be08b4317405f8022006c0e4818f079e07e40fd85fd0c2611d41e58467019226c2008c0110cad005e50882470ce605dc0ee85f88023006c0e4818f002207e40fd863508ea0f2c233847d144d004600d81c906ce071c0c88011031e002402d81cb03be11440fc81fb0c4e017c23a83cb002e0cc419184e708360d0450f44e7855601ec2a28620879706440c7894712b624e41e5896088eb06440c78a25151e274455c83cb816a0f2c2c2441b8322063c1f28bfd0aa615542b585bb0e2a2a1463489c2879711943d7401786ce071c0ef818f08be0af41e5801711a90c8e2fa85ee802f07241df8017079a063c0048293173a192415182a9153d072e31381dd031e064402d801b042e07241b3847503961424124857d0af217442b2898f057e19a433383230c0d006e0c7801b0836139a00dc191031e083c00d862e88cf0f940148bfd0ab2155431a86130c5a18ac29785bb184215e42b88c4308ce02740ee858f085e18ca233c367038e17b40ef807b08a21c5200dc1c9077e063c004852900362864543895d153600a42de858f05522e74549401b8a5208642f7818f08ce006a294c09d09cf00440048063031e18a4458447586ce190c32386370c02191431f843b0a0a104c1c684748397063c0c8805b06ce090419886310c86191c30a86010c8a18fc320843b0a0a14a41c684870b4a167a0e4c1c90c520d9c0e381df015a18ec1b3818f1162065c317822b06ce18740e586530cae33b430b41c98c520d9c0cb818f0bee22c430e81cb0392077427386270c5d139e1b382410322063c31c805b045617c431f86010c8e19142b38529071a035c33f84fd09cd17c6301865b0a060ef42f846398bfa18b431a85ed0a060ef22fbc0110012077403145f58bee17e42fa8325084518c6211866f0ce228442098b028c53117c30fc3bf0c3d106e0ee841b0035189e0c8818f0452303a30fc3c7083918760c78619999623244594605835e28b22f9c05b0461178601d8803035e1fc22efca8703562b0a2edc95d035625ca0b0c15f02c1164621d85908bb30a745e345af8b5e232a239c473109d017606e805c8123002c0e383670121172e0b48b608b5f06cc54c459f82d2172a2c1c509149d159e31b81290c2915160c8818f00b6185430e8bff064e0c942fd860b0c4515062c082468a53134c31b4467877e0f1c2334527805631da292c1ad143d1156209845486630f440c883bf079a063c1e3805b0a4a08a411583308a4b06440c7805b07a20efc1e683c7181e083c198451d81c2345a251c0850945137654d8b1b0356292a266ca9503562c3a242c17304420192224c17719810f4e02d833e879f06440c7822b041d0d9e31381d906cd0f2e0c783c58bb23384441436783ae0d9c16443bd8442167a1b3c099089a33d20b8c17100b203ca1acc1690a82305218bc44903a90c2628484a285870bfc1768b0685831114419425d939a16bc3e3880e84b700d403142578a06260c124423f96e226641518b5483b70dd411d416f87f2176a07dc16f02da05ac34c40f586863162032c50d1595002e31e83bd047e0f4c00582c301f6194429483390c9e181406b8173198215f42a180f501921862005c6550016019431e82c301f618c42f982c103b619343148087087e065c0e785670aca15bc2bc80d9099a193c2948650803702b4458401384b21732005c23f0016004c04e80630612096c03283c5034603ec12b863d06ce006a12bc23f0016004c04e8063061203ec25c863d003708fc0058013013a018c18480fb0036095c12e83170ca20ce4068892084b7096c0098065078a068c1e583590ca9)) (q (ReplayFast.packedGroup 6 0xaa45b24397872e10ca3a9c92f12160aac444474f836606e453d46db9902304c4ff82eb13e1087e10f822304321b6a1c8c1670bea01cc1c8473f82fe334a24bc4971851051e24881468e670f043fb4715856e059a119c42704651c0615489068b07229c18189288adb160c4ee856d13d118ee31d88868dbf1b7c37ec6fd054e0aa458b46fd92ea0a944b846f9801a02c2373caf711de06dc51f46e583b21d3236fcaf915ea0aac4b446cd855e2c4a119c3e504662efa18ccc5906311b26001827e8d3331fc2644675876e099a339c5f11161084e68982128ce307f409040e181c2316468881a28bcb055c2f2466f88461dca333c667110d19b60d388cc8ccf25cc0db894a8c5b0674458435586aa059a292c66713ba0bec57d44078a4a3342109c14b04f2322c20382128c571134336460d8c5a18340da862a8cdb02640ea46658cca22140dc81ad12bd19a600187ea8ccf0bdc17c89e889b313643de466592e6221c0d8895c8633299c18c466383fa1322315c1b31249149631585248cc323fc32fcce5149903a6248881a81c7038c0ce874d033e03a468845258a4a22fa17ac2f504e119763a284130e85196e5cb8cd489030b8417d89b6874b0e9424083848cb306ac55c431787822fd418b45b38b66296a32bc2e112f516ce52982e114a113a62748bbe8503075422682808903002c1e8436d86da120418085b28cab144c469465388623092147c3c9051d0dbe64683c910d50d561aa836e8c8f10ac14a442d992a194c323442b885610b216ac34705a9175e23185d6863f0c7c3ad44e9806213a2329cc9519060bfc5c344e389c63102328c2b3103e324a26bc513194112a665982930522135c25440578926015a24dc49b1849193e5da8037102519361e083b90839192e59e8a0706062e02274c029005a24f223cc4f309d2130a03ec4f709ea11e403e416f884e05ba324c75f08261d72323cb4b06022d0a259c93f004e254a223c2fb09650d76223835c8c8b0d1c1dc8295002a0eec16c4431832a10c2321c02518a5094e12988e68b5302b431a40578b52015a2fdc36b06f20ddc38042f585e217ea138c64305ea09c2321cb3b16820c044f646418c8227741718af08bf70bdc2fd464185be0be44ef43758e9e0dd436f45b385d216cc59c463f801a2f2a31ec5070ea503562d480d4843f1b9410f86d68c7723bc15488fc8c73254c1518a6286570cac3a245b183521ea2252cb7b14e606dc491406d854601b20bac1750d75121e243888b05362252243c2a9053a245a1b9c48709490db660385b1166612021b5c36b06d90dbe21e80b286db0db41b786fc86e30dc41b986e6872b0e541e8463780ea0a4230ac615061518d64728cea8c6714241244017819e033400b4631807618c40d681a70f2118c601d879903521fc2317cbd711dd18b65228b0f036e23da315c1b3034e233a314c195033e10c601d84308397072c02d4227844e1ae411186c88c4f2a4c0d888ee8c4b23e458a81b7148d188e0cb898e8c4309043bf83690df509061b58240817302e438543258eae0c943af44998062252a206c499081918765498a3f03562bda30dc1af036a286a30bc1a7156d176e2ed894a864b0c943ad461581ea0d02104ca1d117903b610480ec844f089c11087448c27088c3b240b9832e1c7200ec01d002e02e408f46118e76333410c860b0e3905be128816e8c1b29d40dc88be8c13249c5bf81b714ed181e3ad87610dd20dd460e4603892203b2300c73b0a461d6a2ffc497185d05660ac8165023517f61f383eb19722a0a2fdc2f5141d17e627b84ed098d17de4a08a9712fd17d623a8bea8be313940ce44678862119a2f7c15701222ea22f6c22b03c613122f5c3c317d515ae001856a8bd308a461745e1863a32da2ebc4310345170e0c18231040a059a2d9c2ff090116c62408303180d0e561ca84990021169623a859f887a2faa2c1c58305fe0c0457d458395ea0c0c58c456d85fa278a259c30306022cea17ac2f905f60bd45a344978936125c008442d885a0f42254c4a909660f42193c3270e81042e25784bf07a10406080810b02cd15ae1db81a28acf1024399411389e613a426241038226040c0b34557820a04540b341a58862069210dc68d0d4e086c349454581b60d6a29fc3e507d228521dfc07500e603f214bc357085a0a5a1aac35502c101b603683be8a53252c523813913650d8e1ba83630ddd13f612180df02cd024606680cf01210d7614484d706ba0aea27dc17f01c2331a273c09103a91396026804902cd13660a582d689ab124419b84c68903120426a8a0305fa27aa26ac2e505ce27d2240c9fd141d0e461498291085a0d6a027c391009d02ce1c880b2820f0e44083414987220522060c391018111fe1c88c6088eb0e446844469872211a2233c39117210b3e1c882ce88c70e4468a40fd872203f21fec39107f9114e1c88bde887b0e445ea40438722010a218c39117e5106e1c885c287ab0e445ec4069872201a205cc39101710f461c884fa82cf0e440b343cb8a260ccc5f34331815a0cc21e3c1970ad10efe5fe802918e90d861e183bb08390c9e39f83270d710d66231882285b70b6c14b4331821a019a196c1d503bd0c8e0ec8712863f0c7c19686cc84830dbc1b086f8846b2e9c1318003177508060da81b3171507963c985e08263) (ReplayFast.packedGroup 6 0x17411881f103ba01940e5805b01d61d3440980ab015e059c3d781590c9206941628c5d011d06961d1842c82b3153c2f0406581ea075c02e80af02b20a5403281a50ed60e1418583470419069602e876b06ee1292032c1dd00c903d60eb805d046207c405780ab00ba0a6407a815983ba0b1428b821700ba02741a089790a4618540ac83830c6a0d3c15a834d09ca069214cc05d013a0afc5d38263016e000c00283b707720eec5e5829300b60cfc3b5859f0532182214bc3c5052e235207ac0f50e9a016a0d2c3d1040e06920accb7f02b2268214cc99714d601b45a9429580ba0cfa10ac6f50dda0ca4357420d86da0e8c12e417d8622167a0b2c6410f810586106849b185d044601d87b30352202202ec0ad02fa01740b28111024607e44f0405d815a0172044c2150cad01760be80890222048c06f8bcf0242179402e81dd052a0d8463e8d050b3e044409081fd080e0abc0b087eb036619b214ac089022205f4091805d01be075c316408983ba318c056808882b3056453a4089822202240fc8be2811305f404480ab02ce037411481d7033a2e9411781dd052a0afc5d38263000a0ee41dd82930b3e2e9c1e288d500ca0a5e1518116852b05f40b380dd033a2e9408887250c69058636d85b2811302b40fc808882b301b45ad4089845205f40eb811117c617c408e8c6503ba02ac63181fb0012022412e847f068e0bd431a40ff85c2240a044c0ff0111050e24386ac8223050c19c83870222050c056817d075a07740eb8143067204443038337015602b40be8295052e0d8425a816102b2167c1b64297867217ec0888356852b203414b416186720b14318810105b6193425584bb05320ad403ac075052a05820a1c0ab03ae02b4088817d0286037c66984fd07260f5c15f833b0c1612743a6831b0b9e0d2c1e6860687af04440be80ad0286334c1c981dd03ae20a403283cd83ba108416dc3570d6a1d4c0c2c1b903660b6c4aa40658ebe1c2c324873b0eba1ba421d822300c9050e0ee8421015602b4088831d079a0e4c0c282bf0e2e180445886310d6a10140a18100830b0f341c981dd084202b4088831d10521c5c45886b5032a1cec3af8649030a1c721e6c1dd0842075c056811102fa2fec0ac8672875b208c6694297916218c42f8819f0cea2fea11fc4bf095e0aec08580750c8d044611781fb052e044408c80ab0746041c01d81dd084208fc01d81dd0c920dc41bc85b10ffd0dc637a84130de50a5e08881dd0842046410b831d0156148c083803b047f1eb40afc1a9100504460f8823f02be07742108111042e0c7415f83870a4610b211fc15f03ba108408c8217063a2e9c13181d7057e000c1db833b1796016c1c38523047e17ec285423f86e21bea0afc1dd022204640eb82c5074608fc01c83ad0a9e01d431b82930f2e0a5c1e6815f0a890eb621086490859057e0ee815d02fa0b1419a83a3075a057c088800f103e0db211fc1dd02ba04640be82c5066a0e8c1d68111171a075c0af8ba704c602dc002800707ae0ee440f8293086a0ddc11f443583ba108404e864913362b1c5b78b77086a2dd204ac84b012a069c32d45cf8b9e2ed2092c5fd0249113e2278ca8905f2bd416189e28c4b1d0c2118770879f01d41494357879e189214ac3570529208e0f98be88c17052c305833a903f167c2cd85f48c8f0d5c3234089807202221cac39506351fc60d38aa48e270d3c31b443388660a8c59546fb8df61e043a487f10e251fde42a81d50c5632aa152c2db130226ac15289a685b70b6c5a482a717090b6e15582a91685030e061807506a60b6a1edc7f70c1d0f661ec8a7f07c22a021ecc3df07b60f64541461583ba027430a852314ea2b245c08b7f16f600a41f282ab086b136c21a4523901e148c32e437183ce0dc4285480f8ee6104c3b8406582da01923fbca7b034e2aca3f8c43b13a91e5e1a982908f13142c1e282ab11a91ab648589010546222223ec47d0f2d19de33b86ac8f0f0ba4578475987120e341c7878680ef01dc67d474f85be26da1b8c52306e118564d0888f036e254a225c9c90352228a048c15702c6024408f43cf8e9e24ac0da88c082b70f3c0ad42f5863a0bd202bc22b00ad09de22582768283117c0a041478a26051a14bc075052d17b61af82988bc3178430a415b892617b203bc15b02c601da373c4f115f51b6e17b8c3a85a71b6c32d81b71241031606282d305b2016c0e8843c8d6b1ad4312439589d60e5235ac6e7054e199a08bc0350412045c35a4481890229c417189c08e57011412d4405972a13442024621875a145a1aac311061e0d521bac92905d6246a1b4c2d304b90d961b286e906d21d621b2c36506f21bba012c025005e2262120c2410c410dc61b883748e4f24cc0d48ab6891706dc0d588d6880b1d340ce840500920aea04bc093012d1036393872b09161e2213bc27708191c5662f87148fd72de416f82f7155a06a4538479380f60f1203bc07700351ad648881a915510f4e1e9823089f31e4c27c8d0714b51a3635a80590d190dde1bb83790ded1e4e53e8a6d14a91bfe3c981de8c4318841b283790dfd1ef652d890d03522a9a3d7c0c319b91ea64638847150113e617e82e514e1028603d80a089e708bc4e5439589e613dc27c83948f3308a44e547938c562e54268477f910606e44aa4433853a)))) (q (q (q (ReplayFast.packedGroup 6 0x247403784351151148e28385da86370c6c30e43d781ea14fc2918c4f06370f5c18d45238a7e03d4627861c8a3b1474291453f81ea141228ec1a7036a2ad2283c51d034e06d44af45058a0e141428e82a90a4729fc0d78a248a3b25540d789468a0f137415485da8a0b069c0da895f05522ad202dc939126e06ac4a1403b8076016a244c03b0911040e01d810282fb00ec0be43bf80760efa1d6c03b0759069601d81a4847f00ec11f435580760d52278c03b0e290e4601d839089df00ec2fa42438076090a272c03b0b3d10ae01d842a895300ec25444bf8076175a00ec03b003912ee01d85c2820300ec08044b78076155a233c03b08cd042e01d810a895f00ec272404f8076013a059c03b0165041e01d8106829300ec0a4447f807611fa23ac03b08e911a601d8468859f00ec16740fd807603f21fec03b07f9114e01d8452808700ec02143d580760f52034c03b00d10f4601d83d082cf00ec0b344ab80761692088c2ff022112965f5849b8076166c23a40d1807600cc021810901a112560b5816d0d76017434a443d82fe2ea21dac035031d091617b82f900dd07ae18188aa83cb30fc2a9411185fa01ba01dc03b174e044201dc111006a00ec3c881e50936200a01dc1e5007606ac0d487ac83cb2034088415f887a19fc33b41118222057c12287ad03d61f9419881e483d707ac1228111060621ec0fd81e4848b07ac3c5802b094a02b41228451076a20143f682a9092912960af803b03561e420afc11102be126e0d8803a82bf057c01d4495884e0e5a088c49b18de07ac3188141092a0bdc088449b98de07ec318448987fa132a239c30d0319016e0ee842100b5115602c86c4876305dc24483b0888f11cc12e443382da1e521fcc271088e0bd417f8b7c874b342c340436f815a2ec4328433d88ba12f420c42d980ca00f20e7c43b039d0a7e28284548537003c0038bb284eb19145ce8005000e0dba01ec2d905360a8c4c0829f067a00f41c98942807b00f44d082fb18fe26b201ec263189e31fc5d380b702b20edc1dd8893135a000c003899b055a2fac2c28305061a154c4c484d10a3600f413a83f91796257a14fc2d9053e0a8c4d3433d85b20a8c4aa42d994ca0b6458089910866313c10042d983f227dc16c899105562d7c2198a65016e2d5c6278915074a2d6c1d1826318fe05645d3833d076e2d9c1568003060a0c342c28b4f09a2154c01e851b04ea0fe45e58aaa874b264421983a513ed0b664c88433072601744c882ab16be10cc42e849b0746098c5d380b702b20b2c1dd800716ae110c5f582d9061e0d2423083d08937264421989f716b60e9663f82fb16cd029e22d82ca80930124053409381263402121c3a5070d031612180c4872f0f8c1cb437596f20dd2243c21318b111b60a685c8887b05a40b5816d0cf110d617388a4885b26ec21689c105d229c2216c2e7060226da1efc3df0a0e14243a043df8ee6143c3a2431b8fe2295a00bc017181501be4e083df142601bc45781a90636274a1efc3df106222ba1efcc4f13820f7c4a289f51922162c2ad8bfd14290f7e4fa89450552285218dc3df08be0c6a1efca1508be275c4a2806b13820f9403788af01ce077c1f7809d13ea0aa4321431b93ae28540e3806f115e27044a2853f0386158418d858913ea0aa42ca4395808a2eca037c06f18e227d2037c39508be10841b080ad00ce018c50583df13822854037894487bf097c28e8beb0f8d0e5622f8421050b02b4163806680df02b414289f500de284c22f894f14120ab44fc82870b2e158c1ca406f855232440d5858713a61634689806f055a0a1c4fc439583be071c0e189d682fb11b40be404b90aa18ac02587f68037006c1ca407d80fa0aea1edc3db0dce2c621edc3db160e0bac57a43db89e20b9c57843118a22131a177c31105dd0f5e30d861c879b00a42c743c78dae1b841e386d0876314241118c96875b2f9416885d682af055c0b1811e870701141bfc0351765096e25b842084231084608832e83971e645fa418f815a312a00fc01f152228f40d381a903562b444768ae9028202b40338ae5021a31c44ed82f915bd014e019810f197d013602881ca803f2bac00f8abd038e28f45ed8966803f01345748a3d003e06dc476401f939628f40268ae907be01740db88ed008a3094633840900a6276c57581df005a114455e8967084e007c1cb825b15bd014e0868c2e809b259c61388ed009a007c575404d8802063c0cf8c2300a60134108841e831f28f4575837f0ac2162422f8c9106362b7a029cc6d175a28f457583e5031e075c611805300d62af2029c00f001a000c04e864300a62b7a1bfc1c703862af21bbc7a108910da64e5832e81cb03941b4435984c62e9c1db86c886370fbc0734089811223aa06ac097063603521a0c60f14420f6a18dc4f706fe0aea188c31105f21d3a188ca5105c626d212ac25506b10b1e02e833905950b162318602855f0774033413b87621454164405f82760b12029c05f03ba02b40298cf0853315cc610417b965a16420bac1750e9205cc367417582f605d214acb9315ea2c1c16f8b0c83970ffc3fd41a5887a21ba0acc3a3105204ee0ee82c681eb04644e54063800e003c031409b8082026a075c6af06fa1b2a044c7d701122612047c16b00f604ea032c143036e13ba02dc0f503ae) (ReplayFast.packedGroup 6 0x86017802d004105be23280b502dd082e1058b77060227fa13ec80d04fe09f405b8b7505e6313c48f42f3836e29ba13fc30d06b109f66278c7f04c60edc5d3800304fe0c341c9827d104210b213ec0b7101a08d41568263076e2e9c001827f061a09f417e82f316ae06dc48842fd933625440db888c85eb0d241a8853f06290bb604180a50b32311a175c33717d50ba65258a410546252a029c9b305d62794174805313b90bae174880d13b90ba64f3893b08e226ca029cc4f00a50b9e28785010c790b8e29985cc82a7054c2d042b98cd62c7215ac1af144d05ee0bd8bf112060be448d417b9142229c16f88a482eb011461c407789ca097201cc039057e0b8a01cc2e703ba13d4276843709ee02b4207805d03ae0b8c30f841f07f6071415a82b9098e05d401c8327063e17b42ee86b102f61dc201cc07703f200e20bac30b02e90b9e17182bf00ba1af4174417580ba07740ba82e70e921e0424286ce85d3017c226831d086e103c17485c70e8205ee207817b13aa1b52174c1dd063a1892173c5c708461d2a171c1dd03ae113a170c4930c510a9e63984c8853b07c42f9427b81c622c213cc041057509c64dc830314f109be31c8a76849f093c1288b208047008c65d420b85ce0ba4037409b856e026a0f2c17f09f9060e1d78182838b0fb41fe841c834b10c45e54149841610240d1800f0291054615c8278809b01340a84113895e068a088c2f504e20fe40888a04811b044c25f406186d61dd41bd86f080a706dc44f401187da11a400840178012005a027c0630319013602981e500c2013c1d1804d011a0bb43f0408d809a0b7c029404d809a023402780610752062c1d181e500a61f7c17c886283170d1c2ba81a4818712d4108404f80a6013c17f80c310e6062c3d581b71001062e029804f05fe062c43480c310e620040da80f5106d030e029804f05fe062c1708868809f062c0f2805301861f8c3f082a705ca1f7c02787db04de07143f3404f809e0232137c05307ba030c015826f04c1071602681e5031630243f0418b83ca0714029408d83ca014c046818b038b0be417887e2831702340f280530316216c17f87dc8317023414e80c3011a09ec0e2858d0b0e0794029818b05c21f9c1ee85d885c33024026418b811a014c02682ff03163024439418b811a09ec0c5429d83ca014c43482ff0fc1023603083a305c2216403083a30119062e02983dd031502360618053053a07142c685870056023443842e180a60be40f2805301861f743f483e30bb101861c3838900c21d6a147c46107a109ee02980c3053a0a9c42d406180a6030c15482a710e9014e061838f071a0e2402987690ec60afc3ab869f00f61bb2029c06100a61f64061827b108a04e437482ab109909ee03080530fb2030c1c783870746210c147827b0fb2013437480c90d7e07ec27d428f80ba0afc37580c90d8109ee1c5828f00f609ec377428f87161a8413dc2e310820d1c1d9884c80c3018402683ed04f60a3c3ce8331106a1fd40d3845f0b350a3e13d804d08be1fd40d981a9106a20542008bc880c309ec4248061051e1e72030c8490fea06ac40a81b500c220d2147c1b70fe909ee135804c8187030c3db81e583fa0132061c0c30f96014c17f87c2818701340618c7f0f85030e17c88210f91014e63f804d818601344068c4f0f761f3c0db878c809b030c02687c300a60c0c3db405381861eec2cf87c503ca014c3e441e585ee0132029c0c303f21efc02981b30f1904b6019818e8187013413d812d0186164468e83931089030e09680c3009a0b8417581e5072602f417e883d0f720a3c16a83c908de323462b8005197d0bf61c787f505e70a1c3cf859683cb0bac0f282fb0fb220343e98c4f10da06dc3d341e5871e210c1c982750ffa1f8442c81e50b090bae17b825f071e0e143fe8d2117fa079442c42e185e60b8417b82eb10c50bce1c980b705e60bec431412d90420bf413d804d01860f84422858f05d621942ca82a900561764130885b0b0e013c28d812d10a50ece15182a910790bf613d80c310420e3c4008bfd0aa6146c2c6828710b609f44068c4f10a621cc40c87aa85e702dc3ef427b809a0bf4173830105e609ec42083930fbd0bce17982fd1a360e4c421427b81860aac02684db07c20e3c1d983e707261f6c13e827a87cf0e3441d830d0ef90ece1f387f50556136c1c7838d17fa306c2a983b31a450f9e1c9880d189e1f4c3f381b70f1d09ee3f787dc8187030c4268807101a313c43c81b70f61030e02683e705ee21c2027c30d056609ec3ac80c3075e013a2cfc2eb00990f9e02683e70bb20bac42f88670b3e0bf443a459f87160e241d183470edd0a3e1598d21051e1ee22cdc0e71029165629087aa8b230bdc68f42e190860b84420426f978609ba2c7c2fd06061f8a026c87f009a202a046c3e30fa901362c7859110a21f44154804d10ae0234096404d8fa21644428858f07ca17640d481b710c22094026887c825b0e3c1c6812c8b231644406887c8b2306dc2c7c7b5015a1ed43e8858f08e221422c7cc7110fa1cac0d588248ae7017410e45638d96158611087468ab728fc1548a4a8aaf098c106412b861604ac15182a905c22c9229ec02d0a7a2efa2a2c17719ad1416282831a8a7f013c4d444ff863a108a0f6c4ff03d9096e22f825a886b)) (q (ReplayFast.packedGroup 6 0xe435e80ab016e088404540b780721d4421d81d70e1d02ae0438039085e1d6a045c03900ba1b12043c1dd00721dc2040c0390e8101c636586af0d72076c362403b82260edc13140398072075c15f80ad00ba077401d86bf0e161d5439d875d010e05cc08b8ccd1056103c20886490afa16042bc8147050a150c2bb85650eae307c4c781cd01ae06540d88071103a189c33280f3026a020201dc1dd00761084045803b007202b402e8227198618ec0db80e68117022c406803b0072075c056805d044e006413d876a811700e40ad403b80720174289803b0116203463f84c509260872045c03b007202b405583130746022a055c03b016e15cc15f80ab0a2600e40eb818103ba084c0608ca700da0e8c25284f903fa2fb205bc1b30075022e02e821d00db195424980c3011500ee05585130072075c0c082bf015a077401d86df12d618ec07383a311d21c4c0a88bcd0352118c23381c48077144c01c8181015a203463f84c902e205f405b8a43161206dc47a4039830200ec07585b7025601b424882bf00720f5417a8384825700ec03681fb079501b60ee82bf03ae00ec289806d093606041df406580ca022204ec8e90e260a442f1857502ce003400a82b8811300f40a2406d81d601b40028ba703f60272036c0eb03ae0afc0ee806d081e096c326880d0526045c044812b08ed045e02e81dd022d01b601d80eb057e01b404e84a9015a075c075805d03ba07e44f982ef02f60b640db81178d7e1c2c39d875d0876121204ec1f904b901b6075803b0a26075c15f8c7f0726098c5d384790772000c0d28293015a02742d483c511aa1204036811681d700ec28981d7057e02b40ee83a3066612e426080eb0726098c5d383b70006001c5e584a5041610d2075c03b0666144c0eb8181057e07740758350877f02ac272435183f212e410640eb815603aa01dc1f903f600ea105c42d0a1606dc105403b815a00ea17ec76b00310ade0358c510385095e12289b505f6296a107c37d05f907164ae8a9b05522a4a057c0af07520b2a00ec01d181504261a88666803b0424019810d021e00241df82b7003903c6671865e81d7126c27240e78ab6252a061c41f08be0f840ef80ad01ce12c41ee81c5099e07f410e83dd04b6302423d80c30032014c07886bf01d61ae412b86ca81cf096c1f680e703ea083a1f3c8bf124e237444743e187da039c0eb862b05910f761b58c0904b619c21e4c515186d0eee0e48540805f00bc02943b382ee05b43424021804226d2178c101019a04ca108c7730e8a306437a40c3901a030c10884b1094e0bc2108c3ed04210bc6477801905e209fc16f88f911ea31ac1a484530389030e1f680c2871f05dc2e6438d810613821c5c17f066a3192008c01109622f421c4c34908a50be609482f886ff0cd462c437595060dd44e58119163e06d41bf437595060dd40198bb3008a2ae40d38331163d0dfe1b58b8886eb0dd45a6824517050dd6541803518e22ecc5c480450cb10dae22f804286b30f94461435591320c0c463415b872631fc13e81d700ba20341318ba7076e0ee41dd8003000e2f2c0ff8c9d09b2204c19f851302b50d463bf81b50366224a196c37d0391080e0dc81b104050c9e39387a883db05ac03d81ec83cb2f842f281e484e714042368272862b256c4b281ab129104fe1be813e86271d4c18940ff86ea03fa189c8910e0224b2162ca69036e24620cbc1970d0d010e021842081531114273409b8152026a0a4c4eb02910546247848880eb10ac03a40bf817e0c4a018c40302a1008e018802282d305a424a42b9858a0f4211fc15d047d0ad628e84dc82c3037c0b0417d86aa12aa0b1c16302f906be15a81af06060c6a15ac2b9062a06d415a41af80a60c9c0da81af13610c9e4de81a7139d0b961938a0d13e20b944ff4327966a0bfc28f4313862617ac67e43158c2e2a0217ec4e30a8d0be66108c490b950bce0ca862a8587313c40682b391622e9c1318003076e07645e540e3864a07640714285850a0acc3ad831d0dd2306439d42b3974e001c13183bb101a31fc28984c509260e4c64e4285901a1a620f6c42f03d909fe00c82f900a503fe48280ff1219055e29280188087117c05680430a260b2a021c0ad00ce08bc13f845f0086120c65480e7050a055c196428583fa010e0568067045e09fc22f8bb100c6002441685f908c6179c1428109008605741964285815a019c117827f0bf220b423185e702ae0754636427f88be0a12016c93f005a12ca13cc77513f61d1a127c4450882110c31f8cb2808f011c13c41e98b5a03ec3714019948a25bc014818704fe23dc00c8ac1015a00241598b0f08be272c638806301ce10741b0864d092e2a745798a9507ea2bf412783eb007e2c440f481ef8aa62ff20f4c42700d6157c2a88519102e07a40f78ace856709fc47b80ad1582103c159896f04fe23dc00c8b1105e6109c522802904fe23dc266804506fe0e5c57942b388a20b0c57982fd05960b2415983eb14890ace156831504c2161c28d858d05662bfc2148ac0856709fc47b8019055a0acc57e8bb9152a039c0228b0f0c920c7e28983ac862b00c452242fd84fe23dc00c82f385e609a457942f384be2eda161c27f11ee0064134427f80aa101c13f8b0f00321fe213fc40f00aa1832017c82f05861e1a012c0310049) (ReplayFast.packedGroup 6 0xe4c1d186df0159036e33d83290d3d01a6249808f093a0cfc249849d05f9002e0058399011e036a005c0390a1e031400583630bb9002e07282170072143c0628c31001201a424984ff001501a610c86d8801714442658311082e105422b800b00d103961cc80db80c208ea062c0c50d5103460ec870e818f1bd43af80990ec903160bb80c50d96158c02c83bd0496128c0a7857d0ece150c15e8c8701f1031606280c704321c8c0fb80610bba1dd2063c76102ee092c2c08539018e0b743ba40c7857a1d9c04c86f6818b1d8437b837902ee1d84047824b0b02072437b40ad8ec21d7c34d8757064211f2051c0ad014502e6319824702ee1a9a02ec05d0d8e02e43a1405d8de6017435287430ef230842c0832d0eb902e6379877905f21cda053c0390595018e22f8c4f00c6013c1c3406380c6029c3314063809e144415780a7103612342498be501d207740a9806308362fac1ad82410681029e1578337021e013c28881dd014e018c27780b905ca06d45f640b98ada0634017404f81720abc627804f074614b404786de809f02e41578335021e145462781dd009e083422d806309dd013e05c83a3189e0abc0878335009e14b40ec871903ea0582027c1dd0ada013c01740b9989e02e422f808f018a141430840c58a2a01141d6808e8173313c22f81d903ba019c1e48bb1057a145402a80b9018e1d7c062869a818f25ac2828291069a194a062c0b301821cec39e870712d60a0c17640c18a120c2425180830e1902e662781dd057a015432a8c670a0a1a6c3aa873b0e1602e421f82a0813301ec5f74017802e031c1138717087a033c2f7821703ca04040478421038e0d9c45881990746036c1b28356802f015400b822700ba023c04c87450d261d0c39e80b308710266113805d011e03043bb8177049a160429c85cd0c25005e113805d17621c5c0628199002e1cac04784210132031c0bf84fd0322049c1d18ccf054a0dc432e80c10eee0de43d140c7844e017404782ca818b089c38b8217185213dc0ea8091011e10841eb8cce811f031438b8217011e03445da81e1018e0a6407285090ef503960628717042e023c063822701ca03ac61e831d01cd03ae0a586e518b1039e111821081cb031438b8217011e03445da81e1025207740608cf30af215c411b84cf093a089c06f82c1051d023e04780c50e4a19bc11180c481a3088c39c408f818a1c5c1138217057a333c063808f087a07941c981590626107c0c240c784461bd2047c1dd0182015405085350a9201ec10b8c4f057a037c16080631762145400484ef011e056408780e4811f05fc0c8813b018e03441af8127011d031638b822701be00240ee82170d2603140bf82bd0a2a1b741098ccf00f60dfc06b8bb100c60b0462780e7021e034465a813b0e260c2a073c6dd02fe047c277815901cb0de42fb40d783ba1a4c36e807b057a1cf40598bef0a6a1524109837f0a2a05fc06f843d03ca031c0668393065e05642a78379049e023c0938390818b0f7c3a08ccf03ba1a4c0bc832b074216ac29b86dd00f6076405180830e0d030611186a6816705ac0bb86dc815b020c042870c811b08bc046409587d20d62002c015000a139a046c08d012a132413583f104d2048204ac08d07de099c04a408d901a0ce402e8c4f174e31fc00182cb014e144404688b0812b048463882a680ef1a4c110867a809b04a402640718e4a0cec00c40578072077a028c4eb061e13ba007c08100e202ac55880b7036e02540288057132634140e9800f00ee12b420f40778802097418c80ad067a2faa02bc40100920974088820718b208a4115844708a61064072807700720ea41a584ba80a302ac05b81b7012a117c2058b69172a1d3405580b7036e025412e81110092014425e84190a2e0eac0b3834b018901460d080510ace2e5405580b7036e025412e811107a20d240598007002a015c21040b78182243445082fb1209020603880f51562020420581ca810301c407a8081156102b612e811108ea0f441a480e4812b192c1228192810301142b380f504ba04443cc8c6717ea07441e180e50696040c4e54071832a02dc0d4809500e2020405680d706d6234206bc1950352020405681ab01ae0dac4f840d785f60dac32540ad920a33a43de4081835606a407a8141121101c604a81951096055c2b681af00e20204317845908ba018c0564095816e06ac0d48195012a091406b864b01ea07ac19340d78282117c02180c1848a160a05bc0b7015603d445c81b10182050452b40c1815603d445c81b1032a03040a08326818302ac07a88b903620c0c0a089bc816f2cc402940ad89de02cc18783888157095c1388a52812b01c40d78095083e0cbc0ee851106d2018c26a845909dd01c60d78071015a010c05588b9034e2334181889a815702b405587bc815b06cc0d68c8e81570d54045c1a711ad01c60d7809501160d840298157010201c4033806305d5022e21081ae8103014c05680718c5e0c0c330403983ae01c401c8081010f01842ee407180e2017401c86bd010e0204055843b016e04bc39786e901161afa05bc05d0ac502ae02e80810da21c2435987050117316c2d385490252172a038c03900c2020402e803904761b74038839d0e8d021e040805d03ba1de437986c70e8608840ed4081810200e43ba808700ba))) (q (q (ReplayFast.packedGroup 6 0x2bc457a8037017e28fc57c809b12d2032c0298abf17fa04dc0148af715de25ac0d5807e819f157c0f740cd817e026c06580cc80ff01ac2a985590abe163429781c3050e01fc21f82e30b45033602982cd12d204e457a882102c9032e05f80bb15f200cc06586df0636063c290804510ee038414a801915ea2bdc2df8afb0992128426d8784819728fc57c8969157e2f6c1c381c7009e015a04dc0bf12d202fc05d809b0dbe28fc0148af9157e16f463b409b81960e8c51f8029157e056405382ad055e07640678105022a0a6c089809b09e2059c1448132819728fc0148af9157e032c15680cf019a1e7c2c940cf95f22bbc4b582870a5631da066c0cb055a2bdc1b78aed07ee0332065c0cb00e1033600c8bb904da2a4c1828307072a2bc400382d48197013c02f40bf989e02ee47e88b7017e221c01483e5017623bc47f80cf00a616142a985590aaa163429785bb019a23ec2d788d917b609940e388f90e9a23c41fb82550195033e05d88ef11fe221c1f2818718fa23ec2d78bc10aa607cc47188d908ca109c5ed81c70e9a31ec47840cb819623d2066c0bb101a23ba065c275084a23ca05fc0bb18fe23ba05dc8fd04be221c46c88b701762f6c19781c700ad02ee31d888701760654477802b07c609842c3858b0abe14c446c81c3079a149c04181cf02d6267a05dc63b110e23bc45b88d9005608ca04bc0df00a2046a049c07b085e036a03ec913111e0a8c493405183f20012018c75f0e3a1d5421985790aca0764311870a800b00141d180050672107c00283390062023c0288011187a0e4c0fe83f303e6033406780930e2e303c42a8071012e01f41ae828d05e1024e080871680a300140088c3d06720b5c06680510bd21c5c018c005067203341c98011187a1b7c3748031031a1d843af837b104d00c61c981fd07b500160678393002230f40bf85e50246079406580050a5a30dc09d84ed0e2e0a5423f80bf01250016008815503ca001419781d903390016038801102fe033c0658c3d070a02ec018885502fe004406780cb000a015a05dc28b09a2015a008c17f006603c4086804f0066043c05d8011186e01c45d9804502260e141a780d5026900460ae810d09d613b42898171074e04b42ea82bb00220114614839302c61c5c36f4171809e01c20b1c73b015a088c3af41198232013a0aac003001a19a40bf80ca813305ac04c405189ee014204dc0730135052627b8148829b0dd449a40f982aa058a011c0f90b5a008c0a6415f82fa204a0adc14b02cd054e0cd805680870ce40218120810b177c51440258d96016406d402382ee0212010c02500460082062c03d16fd00e601c80c4815b00e405640b9807202e200ec0390765004601c801c80130024008414f8072065a0a6c03903d1052e01c8182828f00e40af414580720e9203ec00900f9006e004801a827700e409d40d58012035204bc009012d04fe01c868c826b00e437f412f8072086a095c009092d04a601c846a823f00e460041178012090a089c0391761040600485fe81f700240f140f9807203ea079c0390cf903c601c82ce8197002406540eb80721a42074c0390d0d039e01c869681cb00e434940db80721aa206bc0390d35034601c869c818f00e434440b380721a8a052c0390d55028e01c86a6811700e4345408580721a0a03bc0390d1d01c601c82c8809b08f402640699162030c03488ff0116231a034cce501e1019e288881b17ca07641704013811e01c2005c03900161a4c00982bd0e7a021405980670d72016405285350a921a4c39d86dd00f60de464f40678e7608a402780d68027002c01c87410dba07a400980670a6e16ac03b83df00d101de249822d01e60c741cd406986563032033c00b0dba00e43a086930e7601ec2e9808303b21c1a009c03900161b7434986b900b2004c050873a8027002c36e87410a6e16ac62d8746801700e40058067042e01a40af80130d461b1402c825900ed004e06882bd007201a40af8067042e004c12385810a72031c051846a818f028406340138072057c1d280130dd5034601c806900ce08ac34086a90cf6089435340698452019e034849f011e1424005803900ce03a406886f102ee1d6c03d8545029a04fc3ba40d1857a013c61e80e480ef1bc4050875a80cf01a424f808f001600e40af87950b0214e403386a30d8a01641cf80d080cf01a424f808f0072057c3ca85810a720af422f80770746019c235869b018f17343aa40678072019c06388fd11f20aac44340c78b0214e401c83a501461a7406381d90d11031e2bc85650b0215dc4c78c4703620a0c060c03d1635028e04c80590d8101de15e8069093e023c01c815f0f2a160429c8019090e076410a80db0182028c03d846a80d301a40058039018e1a9c35180eb0d3601dc28a845f00da13141d18c7f0dbd031e0bb80690016039c07c808f0ee60af412c80c681f301a400580f3063a117c07c86c50de20884030813d04f103e628884c5063a00e403383a318fe0b6c66686bf0dd204f43b040e7985e078407380eb0de203ac39a82990ee903ce2888d2481d70ce402781e481cf037c047877302fe013c39f80e70ebd03a606f86a302fe013c39f869b01cf048c1d183930dbd01a6249808f093a01a415e807080d3124c034849d0072039606f808f00be05fc027873f0246) (ReplayFast.packedGroup 6 0x14c36580630ef6015c38880670092085c06d804f0eea1d1c114872308922c0c18e8ba30ece15f42b7817f03f218ac2e2819501b21db2033c0630ef6104c024406380a608bc365405d8362036202bc1c70019014e2b0874701de009406d804906ee1d8403d86f6809f0e6400540038006054a021c00300850126001805c803b000c00e403d80061dda01cc003058d00ce001880e8063000c1b8402f80061882015c003081900a600183608047000c075401b800601da00ac00300e100460018780801b000c02b400b8006029a004c4550165001e083815a800b1ea424583268007001c30380050006001c374873b045208bc10b82bd0061001e003800503f207ec004800b08be00341e288d50546082422582fb0021001e004800d08be00140328003045207640f340038036117c288800b063a001400a800d09e6019463f84c3091a34645d38003000e159c5f582968037272c0058c0500360014005831d0ed63164118401b88be0af400a800d046a019200ac0050e7604a410b81d90ec2035c1c6870a80230b145b3400b801a00440058005061603d422f80648023001400d801101ea08a4005845f002a0e8c3c48019974e15ac1314015800a03d422f801503ce008a008c00b08be00344e5801908b61184002801103e20d0c1d7823104fa098c19f83d3076e01240af4011801a004402f800504561014005845f0012008e1c387888023003400580110036002422f8005001a0ccc2a78ba704c6000c1db88110f1208ac0d1401b8012002c22f800d0033031403e81b704dd004619c808d0615002e002800b045e002c00c800900a2001439d8217071602b2005c6e90d7e03cc094873b000a085c064834501ed00160068009065e0014005805e800b002400882c300360e8c1d78023017604a4002802f023603e42b64023999a0ce403f871880370024008801b025202ec22f802880370014090401180120034008896b0176203417481b701810056006827d09a2017a008c00d0022005422f80888017002c2024011802206e44068009001a00f41008a7e802b06e4008c009001a050c406820101362312006c45f002a002400d831d004600a4006800b0021003600a800d0012006c18e832f00ce0af40714011802a002419786df03b211840084023802a0024159401b83b2118400a8009065e006c005801080370054006800900360b6c15e801980321cea00dc2c3002b003415e8217002a17ec01c8023003600ac3a083bb016500ae11d827301c9006e36e823b0de100563ad873b0f4a1ba2006c015006607e40fd805f0a2a117c00582310796006c1d484d7013a00341a383b90aad006e00a845f0066002c0ec801b0506085c01589cb0f1100ce00a81d9042e0a0c114822f0036002422f802b00660f1c02785810aee1b4c62386ea809f18cc12485030e0500ce019804f00a61e4c0734053988e15a42ce853b0132053c045404f8f2603a2019c16d048e160429c85770066311c04c80c680670f1403d80d080571cec374816d048e16042bb8755188e1c2a00ac009065e0764005801a801b0a4c1e7800d002a01cc076816680530cbc033808e8037067c399819c802318a437c819c801301540898011006a006c0048033000225ac36f8029016200ac154800b056a118420d40338036018c04740098012006c031804f0e760c9400cc4230eb50026374801b009e018c008803300aa00240008053005200ac041813904761cea004c0090dd2006c031804f0e32316439d831d1832088c3c140098036013c0318011006a00cc14d89cb0012041400c8473070e00bc38c86e507010066004801b009e018c008803500660cec186838706d90026004801b009e004401a8033015d002600d86e9009e018c02a873b00121e940414009803600241e08c8500c602a2004c01b00c6013c02f84430012272c06583b7081609dc09583250e320062065c0110066006c642806300aa0294054c1310e31029613f800080130ffc687800881071cec05280a901060c8a054c78306120292040c1fb008f085c007401b802200cc01a8217002707ec040401188be032c031808f176601044e5801301fa01140658011174e0154000805305fe141460e40139766004402f80470536044c099834f05121ebc09380450152032c0318ba71396004c0fa816100361b7c303401b8e321c6c10f812f05ce1722009c0cb00c600440c78ba702260fcc00d8012819700445d389cb01ea04340fd80af870e0442008cba7015e013c5d980411396040c08c8515186e0044089829b02660d2c12e40af83f6013a023c443008d00e63a387750a1e00e204dc883054622f204bc353020d01fe0bf8096806f272c05d402b8a4600ac4a5825f12d61e6a015c02b129625cc4b18975084e00dc228800b08c20e5c0db86fd0176044c058841a806f25cc05380370dfa04244e5852d0c9100de05380af0746006401b818b05be25b201bc01905ee25da015c02b093100a61b580ba800302ec1b580bf01762be451f87f315ee061c04d89690052032c0298139026e2afc0358427019a033c0e181c7006e2b3405a8bfd0aa615642aa858d0a5e16ec0008aef12d620e41438bbd00fe094c01f82b080032bc457a836f068e2bb412883f70002154401f846515262bec633864f193100de05f809b12d2032c0298139019a)) (q (ReplayFast.packedGroup 6 0x2c00080030086107a001c00100060ce400b800700620e8c004400382fe00340908191001e0154052871709922f94289815101f500060fc800301860504406800101550036048800c801f0c5c0064009800214a2003c001149100160008a4a8007001c07a800d038e01dc003821703f600742be855d0ade003c001822b0012065446a83c50c3200140e1855f0b720994410850a8013000403b831d042e06ec09f8145004a036464d800900ee0c7410b833300e5000e10b8077003a15f42ae81f9171a07ec0f8800d038e00440ca83c5053a012c00c81b1000500460008049037601f40de400f842e01dc00e857d03f607e40f8800d000e0c74114822f001e0cd40308032801f15745c681c70096006400781950362000c1e2400f800201242b7855d037a104c65e8720800f000400384f300aa085c0f881f903f600340e38077003a15f42c0855d0a7206ec0df819500c602ac000800f06ea29dc17d89be801f00040088953001e2562008c001076a0624008800f145626e452e8a37005a004a008c001031228bc00f806f14c202d40138251007e0ada007c0550942028c1c78764800f00340078001042e01dc00e857d0aba07ec0fc8011002a18ac0ca81bb00420514003809300910046000821700ee00742be855d0252005417981ba801f01dc00681fb03f207c4114822f0022002c0008c2b042e00742bd85b50afa15bc2ae8b8d038e0f641c5817f023a034c06e800f0032001c001801b006100860008a2314ed000e00083d914fe28b40358002803700f403c807b01b60df4041802b0036008c101800309bd004611781f9042e01dc00e857d0aba160400681fb03e21ba40b48021000201dc00e857d0aba017c3158195037a021c00884130f0500866158229038e085c1c5817f023a034c06e800f0032001c06b8731013e013200cc001171a220c0dd88c5116a226445988bb0312004e01f80b504a20ada007cb950501001e000893712b20bec4a94003800206f45408a3b137a28b40b78a5e80030004003880d01861f340928bbf0aa6157c00681c7005e003c3cd880d0006000402e81b30025003e00380030186006401081ff0052203400780350cd202f45f58bb51a0900d600086cd036603fa017c003000200d40d9805b12d100660108003000e030c02881fe801f000401c4007800600340e380448007000c0a0800303f220340404003801a071c0fc8001171a07ec04a8bbf0aa6157c02b81d3001e001c02080470006042c3cd806500e20d341c2400383f207ec0008b8d012a2efc2a9855f001a071c020804707e6015c0e982310f36000c103811700e1001e007800d038e07e40008b8d03f602545df85530abe015c0e98019000e08ac13e814b002a08fc01d400784fa00340e981d10462081c102802f000e005403a84d08033003c00681c703f207ec03b801902520124027808302890066000806907ce019c5ed88e105f62272007c00d038e07e40008b8d03f602545df85530abe015c0e88217003201043cd806500e2003c16980970709006600681c703f200045c681fb012a2efc2a9855f00ae08a400c4071800201c202bc0010c3223540e183c4808b0004084804500ae02ea039c13d0d8501a6000814d115a0bec49340678002225c44082fb111d016e55f81c315f1011600081b50366237c5ed89308043008440681f1001a071c02280bf00af000408481b716362f6c5614045804207c40fa80450292005c40684c50a26002a022c021101a011201cc03900d20bdc2034041800200d40db8040804307cc0fa8020807300043178bd70cd900860f88021007206cc0ab4039800202da01ac8891216070c46d40218002008409284e90aa615642af8589006a00e40d9805d04c100e60928001002600040108260806b00d40d9896915f2015c55f403580022224485805711b5004e410831280030dac009803900b601540528055002600e4000803502ea14143cd405d90421bf202dc9cb00aa004c01c80010536044c006803500b6074425b81330f3625ac1a786fc80b7004c022c00d038e148c02e82b48073011400b8039139501164e58013001a005c04882d103aa011418f800a8027272c0868217006a004a020cb4900e6260201ac035101a097c4e580ef00aa2ecc1c18041001a07540e38085086e0004198808d00ee02e42bf85c1009200f40fd81f1053e30b404a805b00ce013a02dc077084e2f6c02d8729062a161405a85530a7a157c0e08301195d021610b85070a3a01765ed805c803b091c508801c802f005c006405993961b140598059044202ea029c4d300a5020e217816d041d014e029847b16890176042805d036a069c544407f885e04a2033c0490e8a1bd4033873880fb104c08f405180a2002a019c217045201dc4fd803301661dcc1d8871e80ef012439d804f01ca1b740f6872c80e72f6c5624071854a06dc189406789a608e2031c62b0019015e02b81c280bb285c302808480a7153460a81e11989013e027877500a61b2c3a3805d00c607dc10c872280c71d1c02e82230ef5017602e874701b6012422485810a7215f42e880630a1a013c3ba80530d961bdc028876109f602843b6805502420ce41b9877a80bb1d1c06d80490892160429c857d0ade018c027877500a61b2c37b80510ec213ec050876d00aa01fc02e872280c7) (ReplayFast.packedGroup 2 0x18001000a089c024841f006e01f4003400580ee000c00081470092013c5fb85810af215ec2a585710b6a0024005805900da087401b807f0009002e03b800b006e30c40a2400b80ee088461886ae8013051c03b831d0012088401b813d0289002602486af0d6e0dec029400380a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17752 : (runProg 6 (evenMask 217) (s17752,get4 s17752 0) p17752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h42 h82 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17752 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6219 u82 82),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1341,(R Z7161 u118 118),Z1341,Z1341⟩,(R u113 Z2624 113),(R Z4078 u96 96)⟩,⟨⟨(R Z272 u22 22),(R Z6713 u70 70),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1817,(R Z7291 u82 82),Z1817,Z1817⟩,(R u90 Z2995 90),(R (R (R Z4758 u36 36) u78 78) u100 100)⟩,⟨⟨Z595,Z6840,Z595,Z595⟩,⟨(R u42 Z2155 42),Z7664,(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u63 Z3267 63),(R (R Z5189 u78 78) u126 126)⟩,⟨⟨(R u79 Z793 79),(R Z6998 u70 70),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z7847,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,Z3618,(R Z5811 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6286 u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1411 20),(R Z7184 u82 82),(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R (R Z2698 u84 84) u100 100),(R Z4174 u78 78)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z6738,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1933,Z7356,Z1933,Z1933⟩,Z3085,(R (R Z4863 u36 36) u100 100)⟩,⟨⟨Z615,Z6873,Z615,Z615⟩,⟨(R u42 Z2245 42),Z7736,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3325,(R (R Z5615 u36 36) u100 100)⟩,⟨⟨(R Z966 u84 84),(R Z7028 u70 70),(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2479 u40 40),Z3733,Z5998⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6547,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7230 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2837 127),(R Z4538 u96 96)⟩,⟨⟨(R u65 Z449 65),(R Z6760 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u104 Z2066 104),(R Z7429 u85 85),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z3117,(R (R Z5013 u36 36) u100 100)⟩,⟨⟨(R Z696 u30 30),(R Z6897 u70 70),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z2293 u100 100),Z7762,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3433,(R (R (R Z5713 u36 36) u96 96) u100 100)⟩,⟨⟨(R Z1045 u22 22),(R Z7052 u82 82),(R Z1045 u22 22),(R Z1045 u22 22)⟩,(R u113 Z2530 113),Z3823,(R Z6062 u70 70)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z6627,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1735 u36 36),(R Z7264 u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u104 (R u88 Z2905 88) 104),(R Z4604 u102 102)⟩,⟨⟨(R u79 Z545 79),(R Z6792 u85 85),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u42 Z2139 42),Z7609,(R u42 Z2139 42),(R u42 Z2139 42)⟩,(R Z3202 u30 30),(R (R Z5140 u78 78) u96 96)⟩,⟨⟨(R u79 Z750 79),(R Z6931 u70 70),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u42 Z2349 42),(R Z7813 u118 118),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3524,(R (R (R (R Z5760 u36 36) u100 100) u102 102) u126 126)⟩,⟨⟨Z1235,Z7113,Z1235,Z1235⟩,(R u49 Z2546 49),Z3879,Z6151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6230 u82 82),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1377,(R Z7165 u118 118),Z1377,Z1377⟩,(R u113 Z2635 113),Z4098⟩,⟨⟨(R u79 Z328 79),(R Z6721 u70 70),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1911,(R Z7304 u85 85),Z1911,Z1911⟩,(R u63 Z3025 63),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨Z602,Z6845,Z602,Z602⟩,⟨Z2204,Z7675,Z2204,Z2204⟩,(R u63 Z3271 63),(R (R Z5463 u96 96) u126 126)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7006 u70 70),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7852 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3639,Z5860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6314 u85 85),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1423 90),(R (R Z7190 u82 82) u85 85),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u49 Z2719 49),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u104 Z386 104),Z6744,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1943,Z7371,Z1943,Z1943⟩,Z3101,(R (R (R Z4867 u36 36) u100 100) u126 126)⟩,⟨⟨(R u15 Z621 15),Z6877,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2252,Z7744,Z2252,Z2252⟩,Z3359,Z5648⟩,⟨⟨(R u20 Z973 20),(R (R Z7032 u70 70) u118 118),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u104 Z2495 104),Z3760,Z6014⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6559,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z7235 u82 82),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R u127 Z2847 127),(R (R (R Z4554 u36 36) u100 100) u102 102)⟩,⟨⟨(R u42 Z472 42),(R Z6764 u85 85),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z7480 u85 85),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,Z3121,(R (R Z5019 u36 36) u100 100)⟩,⟨⟨(R u15 Z728 15),(R (R Z6904 u70 70) u82 82),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2327,(R Z7766 u118 118),Z2327,Z2327⟩,Z3452,(R (R Z5721 u96 96) u102 102)⟩,⟨⟨Z1141,Z7060,Z1141,Z1141⟩,(R u113 Z2534 113),Z3832,(R Z6083 u70 70)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z6675,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7271 u82 82),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u113 Z2940 113),Z4638⟩,⟨⟨(R u79 Z556 79),Z6812,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u42 Z2143 42),Z7631,(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u127 Z3248 127),(R (R (R (R Z5148 u36 36) u78 78) u100 100) u102 102)⟩,⟨⟨(R u15 Z759 15),(R Z6972 u70 70),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u42 Z2355 42),(R Z7817 u118 118),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3542,(R (R Z5775 u36 36) u100 100)⟩,⟨⟨Z1254,Z7117,Z1254,Z1254⟩,(R u49 Z2550 49),(R Z3931 u96 96),(R Z6163 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1390,(R Z7170 u118 118),Z1390,Z1390⟩,(R u20 Z2660 20),(R Z4118 u126 126)⟩,⟨⟨(R u79 Z340 79),(R Z6727 u70 70),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1919 u102 102),Z7331,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3050 127),(R Z4846 u93 93)⟩,⟨⟨Z607,Z6857,Z607,Z607⟩,⟨Z2219,(R Z7680 u118 118),Z2219,Z2219⟩,(R u127 Z3295 127),(R (R (R Z5472 u36 36) u100 100) u126 126)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7013 u70 70),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u127 (R u79 Z2437 79) 127),Z3649,(R Z5962 u82 82)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6438,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z7217 u82 82),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,(R Z2775 u22 22),(R (R Z4432 u36 36) u100 100)⟩,⟨⟨Z406,(R Z6748 u82 82),Z406,Z406⟩,⟨(R Z2002 u40 40),Z7391,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3108,(R Z4917 u78 78)⟩,⟨⟨(R u79 Z659 79),(R Z6881 u118 118),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2261,Z7754,Z2261,Z2261⟩,Z3380,(R (R (R (R Z5663 u36 36) u93 93) u100 100) u102 102)⟩,⟨⟨(R u20 Z980 20),(R Z7037 u82 82),(R u20 Z980 20),(R u20 Z980 20)⟩,Z2503,Z3765,(R Z6023 u118 118)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6567,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7251 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2859,(R (R Z4576 u36 36) u100 100)⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z6775,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z2099,Z7577,Z2099,Z2099⟩,(R u63 Z3127 63),(R (R Z5091 u78 78) u96 96)⟩,⟨⟨(R u15 Z741 15),(R (R Z6911 u70 70) u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2331,(R Z7774 u118 118),Z2331,Z2331⟩,Z3467,(R Z5748 u96 96)⟩,⟨⟨(R u88 Z1161 88),(R Z7066 u118 118),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u113 Z2538 113),Z3860,(R Z6099 u70 70)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6683 u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1788 u36 36),(R Z7282 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2953 113),Z4714⟩,⟨⟨Z580,Z6820,Z580,Z580⟩,⟨(R u42 Z2147 42),Z7646,(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u127 Z3252 127),(R (R (R Z5153 u36 36) u78 78) u100 100)⟩,⟨⟨(R u15 Z763 15),(R Z6978 u70 70),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2362,(R Z7838 u118 118),Z2362,Z2362⟩,Z3589,(R (R Z5783 u36 36) u100 100)⟩,⟨⟨(R u94 (R u90 Z1315 90) 94),Z7134,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R u113 Z2575 113),(R (R Z4010 u36 36) u100 100),(R Z6186 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6270,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1399 20),(R Z7176 u82 82),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R Z2694 u100 100),(R (R (R Z4152 u36 36) u78 78) u100 100)⟩,⟨⟨(R u79 Z346 79),(R Z6731 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1929,Z7340,Z1929,Z1929⟩,(R u127 Z3061 127),(R Z4855 u96 96)⟩,⟨⟨Z611,Z6862,Z611,Z611⟩,⟨Z2240,Z7684,Z2240,Z2240⟩,Z3317,(R (R Z5599 u96 96) u102 102)⟩,⟨⟨Z960,(R Z7023 u70 70),Z960,Z960⟩,Z2454,Z3680,Z5982⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z6482,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1471 u30 30),(R Z7223 u82 82),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u63 Z2814 63),(R (R (R Z4476 u36 36) u93 93) u100 100)⟩,⟨⟨(R u65 Z434 65),(R Z6754 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u104 Z2009 104),(R Z7397 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3113,(R (R (R Z5002 u36 36) u96 96) u100 100)⟩,⟨⟨Z689,(R Z6885 u70 70),Z689,Z689⟩,⟨Z2287,Z7758,Z2287,Z2287⟩,Z3397,(R (R (R Z5670 u36 36) u93 93) u100 100)⟩,⟨⟨(R u20 Z990 20),(R Z7048 u82 82),(R u20 Z990 20),(R u20 Z990 20)⟩,(R u113 Z2526 113),Z3810,(R (R Z6034 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z6611,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7255 u82 82) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u88 Z2892 88),(R (R Z4584 u36 36) u100 100)⟩,⟨⟨(R u15 Z531 15),(R Z6781 u85 85),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z2134 u106 106),Z7592,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3188,(R (R (R Z5117 u36 36) u78 78) u100 100)⟩,⟨⟨(R u79 Z745 79),(R (R Z6916 u70 70) u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2342,(R Z7806 u118 118),Z2342,Z2342⟩,Z3495,(R (R (R Z5756 u36 36) u100 100) u102 102)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z7097,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,(R u49 Z2542 49),Z3873,Z6131⟩⟩,⟨⟨⟨Z256,(R Z6703 u118 118),Z256,Z256⟩,⟨(R Z1812 u100 100),(R Z7286 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2961,(R Z4740 u96 96)⟩,⟨⟨Z590,Z6825,Z590,Z590⟩,⟨(R u42 Z2151 42),(R Z7650 u118 118),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u127 Z3259 127),(R (R Z5160 u78 78) u102 102)⟩,⟨⟨(R u15 Z767 15),(R Z6993 u70 70),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z2366 42),(R Z7842 u118 118),(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3614,(R (R (R Z5787 u36 36) u100 100) u126 126)⟩,⟨⟨(R u94 (R u90 Z1326 90) 94),Z7151,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R u49 Z2610 49),Z4042,(R Z6202 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6222 u82 82),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1366,Z7162,Z1366,Z1366⟩,(R u113 Z2632 113),(R (R Z4082 u36 36) u100 100)⟩,⟨⟨(R u15 Z308 15),(R (R Z6714 u70 70) u82 82),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1871,(R (R Z7292 u82 82) u118 118),Z1871,Z1871⟩,(R u90 Z3006 90),(R Z4764 u78 78)⟩,⟨⟨Z599,Z6842,Z599,Z599⟩,⟨(R u42 Z2156 42),(R Z7665 u118 118),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u63 Z3268 63),(R (R Z5192 u78 78) u126 126)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z6999 u70 70) u118 118),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z7848 u118 118),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,Z3619,(R Z5812 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6290,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1412 20),(R Z7185 u82 82),(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R (R Z2699 u84 84) u100 100),(R Z4182 u78 78)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z6740,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1934,Z7357,Z1934,Z1934⟩,Z3094,(R (R Z4864 u36 36) u100 100)⟩,⟨⟨Z616,Z6874,Z616,Z616⟩,⟨(R u42 Z2246 42),(R Z7739 u118 118),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3326,(R (R (R Z5616 u36 36) u100 100) u126 126)⟩,⟨⟨(R Z967 u84 84),(R (R Z7029 u70 70) u118 118),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u104 Z2491 104),Z3756,Z6006⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6551,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7232 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2840 127),(R Z4542 u96 96)⟩,⟨⟨(R u65 Z450 65),(R Z6761 u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u104 Z2076 104),(R Z7431 u85 85),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3118,(R (R Z5015 u36 36) u100 100)⟩,⟨⟨(R Z697 u30 30),(R Z6898 u70 70),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z2294 u100 100) u106 106),Z7763,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3434,(R (R (R Z5714 u36 36) u96 96) u100 100)⟩,⟨⟨(R Z1046 u22 22),(R Z7053 u85 85),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u113 Z2531 113),Z3829,(R Z6063 u70 70)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6655,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z7267 u82 82),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R u49 Z2920 49),(R Z4608 u102 102)⟩,⟨⟨(R u79 Z550 79),Z6806,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u42 Z2140 42),Z7620,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u63 Z3238 63),(R (R Z5144 u78 78) u96 96)⟩,⟨⟨(R u79 Z751 79),(R (R Z6934 u70 70) u85 85),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2351,Z7814,Z2351,Z2351⟩,Z3525,(R (R Z5762 u36 36) u100 100)⟩,⟨⟨Z1247,Z7114,Z1247,Z1247⟩,(R u49 Z2547 49),Z3880,Z6155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6231 u82 82),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1382,Z7166,Z1382,Z1382⟩,(R u113 Z2636 113),Z4100⟩,⟨⟨(R u79 Z331 79),(R Z6723 u70 70),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1912,(R Z7306 u85 85),Z1912,Z1912⟩,(R u63 Z3037 63),(R Z4827 u96 96)⟩,⟨⟨Z604,(R Z6846 u118 118),Z604,Z604⟩,⟨Z2212,Z7677,Z2212,Z2212⟩,(R u63 Z3272 63),(R (R (R Z5464 u36 36) u100 100) u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7010 u70 70),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u63 (R u15 Z2417 15) 63),Z3641,(R Z5954 u70 70)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6409,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1424 90),(R (R Z7197 u82 82) u85 85),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u113 Z2738 113),(R Z4422 u93 93)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z6745,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1944,Z7374,Z1944,Z1944⟩,Z3105,(R Z4872 u102 102)⟩,⟨⟨(R u15 Z622 15),Z6878,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u42 Z2254 42),Z7745,(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3372,Z5650⟩,⟨⟨(R u20 Z974 20),(R (R Z7034 u70 70) u118 118),(R u20 Z974 20),(R u20 Z974 20)⟩,Z2496,Z3761,Z6015⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6562 u118 118),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1629 u30 30),(R (R Z7236 u82 82) u118 118),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u127 Z2849 127),(R (R (R Z4556 u36 36) u100 100) u102 102)⟩,⟨⟨(R Z480 u26 26),Z6767,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z7487 u85 85),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,Z3122,(R (R (R Z5020 u36 36) u100 100) u126 126)⟩,⟨⟨(R u15 Z731 15),(R (R Z6905 u70 70) u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2328,Z7767,Z2328,Z2328⟩,Z3456,(R (R Z5722 u96 96) u102 102)⟩,⟨⟨Z1142,Z7062,Z1142,Z1142⟩,(R u113 Z2535 113),Z3847,(R Z6087 u70 70)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6678,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7278 u82 82),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u113 Z2943 113),Z4678⟩,⟨⟨(R u79 Z557 79),Z6814,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u42 Z2144 42),(R Z7632 u118 118),(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u127 Z3249 127),(R (R (R Z5149 u36 36) u78 78) u100 100)⟩,⟨⟨(R u15 Z760 15),(R Z6974 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2359 42),(R Z7835 u118 118),(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3553,(R (R Z5777 u36 36) u100 100)⟩,⟨⟨(R Z1259 u26 26),Z7131,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2551 49),(R Z3978 u78 78),(R Z6170 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6254,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1392,Z7171,Z1392,Z1392⟩,(R u20 Z2665 20),(R Z4138 u78 78)⟩,⟨⟨(R u79 Z341 79),(R Z6728 u70 70),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1920 u102 102),Z7333,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3051 127),(R (R (R Z4849 u36 36) u96 96) u100 100)⟩,⟨⟨Z608,Z6858,Z608,Z608⟩,⟨Z2230,Z7681,Z2230,Z2230⟩,(R u127 Z3296 127),(R Z5477 u102 102)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z7014 u70 70) u118 118),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,(R u127 (R u79 Z2443 79) 127),Z3651,Z5966⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6454,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1464,(R Z7219 u82 82),Z1464,Z1464⟩,(R Z2776 u22 22),Z4458⟩,⟨⟨(R u1 Z408 1),(R (R Z6749 u82 82) u85 85),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u104 Z2004 104),Z7392,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3110,(R Z4955 u96 96)⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z6882,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z2274,Z7755,Z2274,Z2274⟩,Z3392,(R (R (R Z5666 u36 36) u93 93) u100 100)⟩,⟨⟨(R u20 Z984 20),(R Z7041 u82 82),(R u20 Z984 20),(R u20 Z984 20)⟩,(R u49 Z2514 49),Z3767,Z6026⟩⟩,⟨⟨⟨Z139,Z6587,Z139,Z139⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7252 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2883 u24 24) u40 40),(R (R Z4578 u36 36) u100 100)⟩,⟨⟨Z512,Z6776,Z512,Z512⟩,⟨(R Z2130 u106 106),Z7588,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3128 63),(R (R (R Z5092 u36 36) u78 78) u100 100)⟩,⟨⟨(R u79 Z742 79),(R (R Z6912 u70 70) u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2339,Z7803,Z2339,Z2339⟩,Z3488,(R (R Z5752 u96 96) u126 126)⟩,⟨⟨(R u88 Z1162 88),Z7067,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u113 Z2539 113),Z3861,(R Z6103 u82 82)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6691,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1789 u36 36),(R Z7283 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2955 113),Z4722⟩,⟨⟨Z586,Z6821,Z586,Z586⟩,⟨(R u42 Z2148 42),Z7647,(R u42 Z2148 42),(R u42 Z2148 42)⟩,(R u127 Z3253 127),(R (R (R Z5154 u36 36) u78 78) u100 100)⟩,⟨⟨(R u15 Z764 15),(R Z6979 u70 70),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2363,Z7839,Z2363,Z2363⟩,Z3591,(R (R Z5784 u36 36) u100 100)⟩,⟨⟨(R u94 (R u90 Z1320 90) 94),(R Z7135 u118 118),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R (R Z2593 u82 82) u118 118),(R (R Z4012 u36 36) u100 100),(R Z6194 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6274,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1401,(R Z7178 u82 82),Z1401,Z1401⟩,(R Z2695 u84 84),(R Z4158 u78 78)⟩,⟨⟨Z349,Z6732,Z349,Z349⟩,⟨Z1930,(R Z7341 u118 118),Z1930,Z1930⟩,(R u127 Z3062 127),(R (R (R Z4859 u36 36) u100 100) u102 102)⟩,⟨⟨Z612,Z6869,Z612,Z612⟩,⟨Z2241,(R Z7685 u118 118),Z2241,Z2241⟩,Z3318,(R Z5604 u96 96)⟩,⟨⟨Z961,(R Z7024 u70 70),Z961,Z961⟩,(R Z2476 u40 40),Z3686,Z5990⟩⟩,⟨⟨⟨Z88,Z6535,Z88,Z88⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7224 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2815 63),(R (R (R Z4514 u36 36) u96 96) u100 100)⟩,⟨⟨(R u65 Z437 65),(R Z6755 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z2029,(R Z7413 u85 85),Z2029,Z2029⟩,Z3114,(R (R Z5003 u96 96) u102 102)⟩,⟨⟨Z693,(R Z6889 u70 70),Z693,Z693⟩,⟨(R (R Z2289 u100 100) u106 106),Z7759,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3399,(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102)⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R Z7049 u82 82),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,(R u113 Z2527 113),Z3813,(R (R Z6035 u70 70) u82 82)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z6615,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7256 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u104 (R u88 Z2895 88) 104),(R (R (R Z4586 u36 36) u100 100) u126 126)⟩,⟨⟨(R u79 Z539 79),(R Z6783 u85 85),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z2135,Z7593,Z2135,Z2135⟩,Z3194,(R Z5125 u78 78)⟩,⟨⟨(R u79 Z747 79),(R Z6919 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2344,Z7809,Z2344,Z2344⟩,Z3496,(R (R (R Z5757 u36 36) u100 100) u102 102)⟩,⟨⟨(R u88 Z1218 88),Z7106,(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u49 Z2543 49),Z3874,Z6135⟩⟩,⟨⟨⟨Z262,Z6706,Z262,Z262⟩,⟨(R Z1813 u100 100),(R Z7287 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2965,(R (R Z4741 u36 36) u100 100)⟩,⟨⟨Z591,Z6826,Z591,Z591⟩,⟨(R u42 Z2152 42),Z7651,(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R u127 Z3263 127),(R (R Z5161 u78 78) u102 102)⟩,⟨⟨(R u15 Z768 15),(R Z6995 u70 70),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u42 Z2367 42),Z7843,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3615,(R (R (R Z5788 u36 36) u100 100) u126 126)⟩,⟨⟨(R u94 (R u90 Z1327 90) 94),Z7158,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,(R u113 Z2621 113),(R Z4050 u78 78),(R Z6214 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6226 u82 82) u118 118),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1375,Z7163,Z1375,Z1375⟩,(R u113 Z2633 113),(R (R Z4084 u36 36) u100 100)⟩,⟨⟨(R u15 Z309 15),(R Z6715 u70 70),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1893,(R Z7294 u85 85),Z1893,Z1893⟩,(R (R Z3012 u106 106) u126 126),(R Z4765 u78 78)⟩,⟨⟨Z600,Z6843,Z600,Z600⟩,⟨Z2189,Z7673,Z2189,Z2189⟩,(R u63 Z3269 63),(R (R Z5443 u93 93) u96 96)⟩,⟨⟨Z811,(R Z7000 u70 70),Z811,Z811⟩,⟨(R (R (R (R Z2399 u78 78) u102 102) u106 106) u126 126),(R Z7849 u118 118),(R (R (R (R Z2399 u78 78) u102 102) u106 106) u126 126),(R (R (R (R Z2399 u78 78) u102 102) u106 106) u126 126)⟩,Z3620,(R (R Z5816 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6291,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1413,(R (R Z7186 u82 82) u118 118),Z1413,Z1413⟩,(R u49 Z2706 49),(R (R Z4186 u78 78) u126 126)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z6742,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1941,Z7359,Z1941,Z1941⟩,Z3096,(R (R Z4865 u36 36) u100 100)⟩,⟨⟨Z617,Z6875,Z617,Z617⟩,⟨Z2248,Z7742,Z2248,Z2248⟩,Z3351,(R Z5623 u102 102)⟩,⟨⟨Z969,(R Z7030 u70 70),Z969,Z969⟩,Z2492,Z3758,Z6010⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6555,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7233 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2841 127),(R Z4546 u96 96)⟩,⟨⟨(R u65 Z452 65),(R (R Z6762 u82 82) u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z7450 u85 85),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,Z3119,(R (R Z5017 u36 36) u100 100)⟩,⟨⟨(R u15 Z726 15),(R Z6900 u70 70),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2318,(R Z7764 u118 118),Z2318,Z2318⟩,Z3436,(R (R (R Z5715 u36 36) u96 96) u100 100)⟩,⟨⟨(R Z1048 u22 22),Z7055,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u113 Z2532 113),Z3830,(R Z6079 u70 70)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z6659,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z7269 u82 82),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u49 Z2921 49),(R (R Z4620 u102 102) u126 126)⟩,⟨⟨(R u79 Z551 79),Z6808,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u42 Z2141 42),Z7626,(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u63 Z3241 63),(R (R Z5146 u78 78) u96 96)⟩,⟨⟨(R u79 Z752 79),(R Z6968 u70 70),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u42 Z2353 42),(R Z7815 u118 118),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3536,(R (R Z5766 u36 36) u100 100)⟩,⟨⟨Z1248,Z7115,Z1248,Z1248⟩,(R u49 Z2548 49),Z3881,Z6158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6234 u85 85),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1388,Z7167,Z1388,Z1388⟩,Z2645,Z4106⟩,⟨⟨(R u79 Z334 79),(R Z6725 u70 70),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1913,Z7322,Z1913,Z1913⟩,(R u127 Z3045 127),(R (R Z4828 u36 36) u100 100)⟩,⟨⟨Z605,Z6847,Z605,Z605⟩,⟨Z2217,Z7678,Z2217,Z2217⟩,(R u63 Z3273 63),(R (R Z5465 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7011 u70 70),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u63 (R u15 Z2420 15) 63),Z3642,(R Z5955 u70 70)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6410,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1430,(R (R Z7199 u82 82) u85 85),Z1430,Z1430⟩,(R u113 Z2743 113),(R Z4426 u96 96)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z6746 u118 118),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1977,Z7387,Z1977,Z1977⟩,Z3106,(R (R Z4910 u78 78) u96 96)⟩,⟨⟨(R u15 Z630 15),(R Z6879 u118 118),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u42 Z2255 42),(R Z7746 u118 118),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3375,(R (R (R (R Z5653 u36 36) u93 93) u96 96) u100 100)⟩,⟨⟨(R u20 Z978 20),(R Z7035 u70 70),(R u20 Z978 20),(R u20 Z978 20)⟩,(R u104 Z2497 104),Z3762,Z6018⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6563 u118 118),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z7237 u82 82),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u127 Z2852 127),(R (R Z4560 u36 36) u100 100)⟩,⟨⟨(R u90 Z488 90),Z6769,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z2083,Z7568,Z2083,Z2083⟩,Z3123,(R Z5023 u102 102)⟩,⟨⟨(R u15 Z732 15),(R (R Z6907 u70 70) u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2329,(R Z7768 u118 118),Z2329,Z2329⟩,Z3458,(R (R Z5723 u96 96) u102 102)⟩,⟨⟨(R Z1153 u24 24),Z7063,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2536 113),Z3854,(R Z6090 u70 70)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6679,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1786 u36 36),(R Z7279 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2946 113),Z4686⟩,⟨⟨Z562,Z6817,Z562,Z562⟩,⟨(R u42 Z2145 42),Z7643,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u127 Z3250 127),(R (R (R Z5151 u36 36) u78 78) u100 100)⟩,⟨⟨(R u15 Z761 15),(R Z6976 u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2360 42),Z7836,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3572,(R (R (R Z5778 u36 36) u100 100) u126 126)⟩,⟨⟨(R u90 Z1264 90),Z7132,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2569 113),Z3998,(R (R Z6174 u82 82) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6255,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1393,(R Z7172 u118 118),Z1393,Z1393⟩,Z2678,(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R u79 Z343 79),(R (R Z6729 u70 70) u118 118),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1922 u102 102),Z7338,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3056 127),(R (R Z4850 u96 96) u102 102)⟩,⟨⟨Z609,Z6860,Z609,Z609⟩,⟨Z2236,Z7682,Z2236,Z2236⟩,(R u127 Z3298 127),(R (R Z5589 u93 93) u102 102)⟩,⟨⟨Z917,(R Z7015 u70 70),Z917,Z917⟩,(R u127 (R u79 Z2446 79) 127),Z3661,(R Z5970 u85 85)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6455,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1465,(R Z7221 u82 82),Z1465,Z1465⟩,(R Z2778 u22 22),(R Z4466 u126 126)⟩,⟨⟨(R u1 Z414 1),(R Z6751 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u104 Z2006 104),(R Z7395 u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3111,(R (R Z4981 u36 36) u100 100)⟩,⟨⟨Z676,(R Z6883 u118 118),Z676,Z676⟩,⟨Z2275,Z7756,Z2275,Z2275⟩,Z3393,(R (R (R Z5668 u36 36) u93 93) u100 100)⟩,⟨⟨(R u20 Z985 20),(R Z7043 u82 82),(R u20 Z985 20),(R u20 Z985 20)⟩,(R u49 Z2524 49),Z3773,Z6027⟩⟩,⟨⟨⟨Z141,(R Z6594 u118 118),Z141,Z141⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7253 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2884 u24 24) u40 40),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨(R u15 Z518 15),(R Z6777 u118 118),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z2131 u106 106),Z7589,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3162 127),(R Z5098 u78 78)⟩,⟨⟨(R u79 Z743 79),(R (R Z6914 u70 70) u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2340,Z7804,Z2340,Z2340⟩,Z3491,(R (R (R Z5753 u36 36) u100 100) u102 102)⟩,⟨⟨(R Z1181 u85 85),(R Z7079 u85 85),(R Z1181 u85 85),(R Z1181 u85 85)⟩,(R u113 Z2540 113),Z3864,Z6106⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6695 u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1791,(R Z7284 u82 82),Z1791,Z1791⟩,(R u113 Z2956 113),(R Z4730 u126 126)⟩,⟨⟨Z588,Z6823,Z588,Z588⟩,⟨(R u42 Z2149 42),Z7648,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u127 Z3254 127),(R (R (R Z5155 u36 36) u78 78) u100 100)⟩,⟨⟨(R u15 Z765 15),(R (R Z6980 u70 70) u118 118),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2364,(R Z7840 u118 118),Z2364,Z2364⟩,Z3595,(R (R (R Z5785 u36 36) u100 100) u126 126)⟩,⟨⟨(R u94 (R u90 Z1321 90) 94),Z7136,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,Z2594,Z4026,(R Z6195 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6278,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1402 20),(R Z7180 u82 82),(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R (R Z2696 u84 84) u100 100),(R Z4166 u78 78)⟩,⟨⟨Z353,(R Z6733 u85 85),Z353,Z353⟩,⟨Z1931,Z7342,Z1931,Z1931⟩,(R u127 Z3063 127),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨Z613,Z6870,Z613,Z613⟩,⟨Z2242,Z7686,Z2242,Z2242⟩,Z3319,(R (R (R Z5608 u36 36) u100 100) u102 102)⟩,⟨⟨(R Z964 u84 84),(R (R Z7025 u70 70) u118 118),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2477,Z3688,Z5991⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6539,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7226 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2824 63),(R (R (R Z4516 u36 36) u96 96) u100 100)⟩,⟨⟨(R u65 Z441 65),(R Z6756 u82 82),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u104 Z2064 104),(R Z7422 u85 85),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3115,(R Z5008 u96 96)⟩,⟨⟨(R Z694 u30 30),(R Z6891 u70 70),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z2290 u100 100) u106 106),Z7760,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,Z3417,(R (R (R Z5709 u36 36) u96 96) u100 100)⟩,⟨⟨(R (R u20 Z992 20) u24 24),(R Z7050 u82 82),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,(R u113 Z2528 113),Z3816,(R Z6038 u70 70)⟩⟩,⟨⟨⟨Z172,Z6618,Z172,Z172⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7260 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u88 Z2903 88),(R (R (R Z4588 u36 36) u100 100) u126 126)⟩,⟨⟨(R u79 Z543 79),(R Z6788 u85 85),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u42 Z2137 42),Z7594,(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R Z3200 u30 30),(R (R (R (R Z5138 u36 36) u78 78) u96 96) u100 100)⟩,⟨⟨(R u79 Z748 79),(R Z6920 u70 70),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2347,(R Z7810 u118 118),Z2347,Z2347⟩,Z3510,(R (R (R Z5758 u36 36) u100 100) u102 102)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z7108,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,(R u49 Z2544 49),Z3875,Z6139⟩⟩,⟨⟨⟨(R Z268 u22 22),Z6707,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1814 u100 100),(R Z7289 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u42 Z2977 42),(R Z4742 u102 102)⟩,⟨⟨Z593,(R Z6827 u118 118),Z593,Z593⟩,⟨(R u42 Z2153 42),Z7655,(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u63 Z3265 63),(R (R (R Z5164 u78 78) u102 102) u126 126)⟩,⟨⟨(R u79 Z789 79),(R Z6996 u70 70),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2368,Z7845,Z2368,Z2368⟩,Z3616,(R (R Z5806 u102 102) u126 126)⟩,⟨⟨(R u94 (R u90 Z1333 90) 94),Z7159,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,(R u113 Z2622 113),Z4070,(R Z6215 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6227 u82 82) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1376,Z7164,Z1376,Z1376⟩,(R u113 Z2634 113),Z4090⟩,⟨⟨(R u15 Z320 15),(R Z6719 u70 70),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1894,(R Z7295 u85 85),Z1894,Z1894⟩,(R u63 Z3024 63),(R Z4802 u96 96)⟩,⟨⟨Z601,Z6844,Z601,Z601⟩,⟨Z2191,Z7674,Z2191,Z2191⟩,(R u63 Z3270 63),(R (R (R Z5454 u36 36) u96 96) u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7001 u70 70),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),Z7850,(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126)⟩,Z3632,Z5824⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6310 u85 85),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1414 20),(R Z7187 u82 82),(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u49 Z2707 49),(R (R Z4330 u36 36) u100 100)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z6743,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1942,Z7361,Z1942,Z1942⟩,Z3099,(R (R Z4866 u36 36) u100 100)⟩,⟨⟨Z618,(R Z6876 u118 118),Z618,Z618⟩,⟨Z2249,Z7743,Z2249,Z2249⟩,Z3353,Z5640⟩,⟨⟨(R u20 Z972 20),(R Z7031 u70 70),(R u20 Z972 20),(R u20 Z972 20)⟩,(R u104 Z2494 104),Z3759,Z6011⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6558,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z7234 u82 82),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u127 Z2846 127),(R (R Z4550 u96 96) u126 126)⟩,⟨⟨Z459,(R Z6763 u82 82),Z459,Z459⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z7476 u85 85),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,Z3120,(R (R Z5018 u36 36) u100 100)⟩,⟨⟨(R u15 Z727 15),(R (R Z6901 u70 70) u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2326,Z7765,Z2326,Z2326⟩,Z3437,(R (R (R (R Z5716 u36 36) u96 96) u100 100) u126 126)⟩,⟨⟨Z1129,Z7058,Z1129,Z1129⟩,(R u113 Z2533 113),Z3831,(R Z6082 u70 70)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z6667 u118 118),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7270 u82 82) u118 118),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u49 Z2932 49),Z4626⟩,⟨⟨(R u79 Z555 79),Z6810,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u42 Z2142 42),Z7627,(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R u63 Z3247 63),(R (R (R Z5147 u78 78) u96 96) u126 126)⟩,⟨⟨(R u79 Z757 79),(R Z6970 u70 70),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2354 42),Z7816,(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3539,(R (R (R Z5767 u36 36) u100 100) u126 126)⟩,⟨⟨Z1251,(R Z7116 u118 118),Z1251,Z1251⟩,(R u49 Z2549 49),Z3885,Z6159⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6242,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1389,Z7169,Z1389,Z1389⟩,Z2647,Z4114⟩,⟨⟨(R u79 Z335 79),(R Z6726 u70 70),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1918 u102 102),(R Z7330 u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3049 127),Z4835⟩,⟨⟨Z606,Z6851,Z606,Z606⟩,⟨Z2218,Z7679,Z2218,Z2218⟩,(R u63 Z3274 63),(R (R Z5469 u36 36) u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7012 u70 70),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u63 (R u15 Z2421 15) 63),Z3644,Z5959⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6412,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1436 90),(R (R Z7201 u82 82) u85 85),(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2767,(R (R Z4430 u36 36) u100 100)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z6747,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z2001 u40 40),Z7389,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3107,(R (R (R Z4911 u36 36) u78 78) u100 100)⟩,⟨⟨(R u79 Z657 79),Z6880,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u42 Z2258 42),Z7747,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3378,(R (R (R Z5654 u93 93) u96 96) u102 102)⟩,⟨⟨(R u20 Z979 20),(R (R Z7036 u70 70) u118 118),(R u20 Z979 20),(R u20 Z979 20)⟩,(R u104 Z2498 104),Z3763,(R Z6022 u118 118)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6566,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7249 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2855,(R (R Z4568 u36 36) u100 100)⟩,⟨⟨(R u90 Z499 90),Z6774,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u42 Z2084 42),Z7573,(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3124,(R Z5025 u102 102)⟩,⟨⟨(R u15 Z735 15),(R (R Z6909 u70 70) u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2330,Z7773,Z2330,Z2330⟩,Z3465,(R (R (R Z5724 u96 96) u102 102) u126 126)⟩,⟨⟨(R Z1154 u24 24),Z7065,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2537 113),Z3858,(R Z6091 u70 70)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z6682 u118 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1787 u36 36),(R (R Z7281 u82 82) u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u113 Z2952 113),Z4710⟩,⟨⟨Z565,Z6819,Z565,Z565⟩,⟨(R u42 Z2146 42),Z7644,(R u42 Z2146 42),(R u42 Z2146 42)⟩,(R u127 Z3251 127),(R (R (R Z5152 u36 36) u78 78) u100 100)⟩,⟨⟨(R u15 Z762 15),(R Z6977 u70 70),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 Z2361 42),Z7837,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3575,(R (R Z5779 u36 36) u100 100)⟩,⟨⟨(R Z1287 u93 93),Z7133,(R Z1287 u93 93),(R Z1287 u93 93)⟩,(R u113 Z2570 113),(R Z4006 u96 96),(R Z6182 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6258,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1394,(R (R Z7173 u82 82) u85 85),Z1394,Z1394⟩,Z2684,(R (R (R Z4150 u36 36) u78 78) u100 100)⟩,⟨⟨(R u79 Z344 79),(R Z6730 u70 70),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1923,Z7339,Z1923,Z1923⟩,(R u127 Z3057 127),(R Z4851 u96 96)⟩,⟨⟨Z610,(R Z6861 u118 118),Z610,Z610⟩,⟨Z2237,(R Z7683 u118 118),Z2237,Z2237⟩,(R (R Z3316 u96 96) u126 126),(R (R (R Z5598 u36 36) u96 96) u100 100)⟩,⟨⟨(R u20 Z922 20),(R Z7022 u70 70),(R u20 Z922 20),(R u20 Z922 20)⟩,(R u127 (R u79 Z2447 79) 127),Z3670,Z5978⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6479,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1470 u30 30),(R Z7222 u82 82),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2806,(R (R Z4470 u93 93) u96 96)⟩,⟨⟨(R u1 Z415 1),(R Z6752 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u104 Z2007 104),Z7396,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3112,(R (R (R Z4992 u36 36) u93 93) u100 100)⟩,⟨⟨Z682,(R (R Z6884 u70 70) u82 82),Z682,Z682⟩,⟨Z2278,(R Z7757 u118 118),Z2278,Z2278⟩,Z3395,(R (R (R Z5669 u36 36) u93 93) u100 100)⟩,⟨⟨(R u20 Z986 20),(R Z7047 u82 82),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u113 Z2525 113),Z3774,(R Z6031 u70 70)⟩⟩,⟨⟨⟨(R u20 Z149 20),Z6599,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7254 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u104 Z2891 104),(R (R Z4582 u36 36) u100 100)⟩,⟨⟨(R u15 Z519 15),Z6778,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z2133 u106 106),Z7591,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3164 127),(R (R Z5116 u78 78) u96 96)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2341,Z7805,Z2341,Z2341⟩,Z3493,(R (R (R Z5755 u36 36) u100 100) u102 102)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z7081 u85 85),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,Z2541,Z3866,Z6130⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z6702 u118 118),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1808,(R (R Z7285 u82 82) u118 118),Z1808,Z1808⟩,(R u113 Z2958 113),(R Z4733 u78 78)⟩,⟨⟨Z589,Z6824,Z589,Z589⟩,⟨(R u42 Z2150 42),Z7649,(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u127 Z3257 127),(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126)⟩,⟨⟨(R u15 Z766 15),(R Z6981 u70 70),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u42 Z2365 42),Z7841,(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3613,(R (R Z5786 u36 36) u100 100)⟩,⟨⟨(R u90 Z1324 90),Z7149,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 Z2597 49),Z4034,(R Z6198 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6282,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1403 20),(R Z7183 u82 82),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R (R Z2697 u84 84) u100 100),(R Z4168 u78 78)⟩,⟨⟨Z354,Z6736,Z354,Z354⟩,⟨Z1932,Z7354,Z1932,Z1932⟩,Z3071,(R (R Z4862 u36 36) u100 100)⟩,⟨⟨Z614,(R Z6872 u118 118),Z614,Z614⟩,⟨(R u42 Z2243 42),(R Z7687 u118 118),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3320,(R (R Z5613 u36 36) u100 100)⟩,⟨⟨(R Z965 u84 84),(R Z7026 u70 70),(R Z965 u84 84),(R Z965 u84 84)⟩,(R Z2478 u40 40),Z3719,Z5994⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6546,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7228 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2826 63),(R Z4530 u96 96)⟩,⟨⟨(R u65 Z447 65),(R Z6759 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u104 Z2065 104),(R Z7424 u85 85),(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z3116,(R (R (R Z5012 u36 36) u100 100) u102 102)⟩,⟨⟨(R Z695 u30 30),(R Z6896 u70 70),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z7761 u118 118),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,Z3418,(R (R (R Z5711 u36 36) u96 96) u100 100)⟩,⟨⟨(R (R u20 Z996 20) u24 24),(R (R Z7051 u82 82) u118 118),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,(R u113 Z2529 113),Z3817,(R Z6055 u70 70)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z6623 u118 118),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1712,(R Z7262 u82 82),Z1712,Z1712⟩,(R u104 (R u88 Z2904 88) 104),(R Z4600 u102 102)⟩,⟨⟨(R u79 Z544 79),(R Z6790 u85 85),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u42 Z2138 42),Z7596,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R Z3201 u30 30),(R (R (R Z5139 u78 78) u96 96) u102 102)⟩,⟨⟨(R u79 Z749 79),(R Z6929 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2348,Z7812,Z2348,Z2348⟩,Z3517,(R (R (R Z5759 u36 36) u100 100) u102 102)⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z7112,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,(R u49 Z2545 49),Z3878,Z6147⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z6711 u118 118),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1815 u100 100),(R (R Z7290 u82 82) u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2987 u26 26),(R (R Z4757 u78 78) u96 96)⟩,⟨⟨Z594,Z6828,Z594,Z594⟩,⟨(R u42 Z2154 42),Z7662,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u63 Z3266 63),(R Z5183 u78 78)⟩,⟨⟨(R u79 Z791 79),(R Z6997 u70 70),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),(R Z7846 u118 118),(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,Z3617,(R Z5807 u102 102)⟩,⟨⟨(R u90 (R Z1338 u82 82) 90),Z7160,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,(R u113 Z2623 113),(R Z4074 u93 93),(R Z6218 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17752 ok17752)
