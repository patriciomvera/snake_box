import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s38407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 8707746011679214305340) (lf 57349)) (node (lf 8191210140627507527822) (lf 756690502795198492) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259987013) (lf 8265123247394833252438) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 7231952413996934955016) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110512261111941) (lf 3228003) (lf 134156257230956) (lf 110512261111941)) (node (lf 129204227498123) (lf 7896107275837910876200) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912858300615) (lf 1062954524816015372) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 7674674273965792755724) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059465) (lf 14362894422) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864341) (lf 900822184887795764) (lf 64325255864341) (lf 64325255864341)) (node (lf 8043744303020015894674) (lf 1044940128856637490) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599019) (lf 7453367392674450538516) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345598984) (lf 9150512881256066826256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064438813) (lf 13422690376) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 1044946171204460618) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 9002947950159027896362) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 873778601320824964) (lf 3342661) (lf 7453376426261984362564) (lf 873778601320824964)) (node (lf 11544100996) (lf 100066027552796) (lf 11544100996) (lf 11544100996)) (node (lf 128107132035271) (lf 666607518017028104) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846250187) (lf 8560172030501967134728) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 11611234445) (lf 113261241024556) (lf 11611234445) (lf 11611234445)) (node (lf 6510223439) (lf 945860935041040404) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028053) (lf 9002893890470824935436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10403094675) (lf 1116971880478343184) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 981897974504865844) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 1062950674377728056) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020102025499227553852) (lf 8707800032884510294036) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14698373275) (lf 85764994203672) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 123159664394326) (lf 516151) (lf 516151)) (node (lf 17248821409) (lf 1098993770618060882) (lf 17248821409) (lf 17248821409)) (node (lf 3178761) (lf 108863597101106) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 8560235113882099269700) (lf 13221666949)) (node (lf 1035927981128999046) (lf 9298059818845317169180) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5302214667) (lf 945830694914506760) (lf 5302214667) (lf 5302214667)) (node (lf 138554371817644) (lf 129751499767816) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 95118293049483) (lf 3391869) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154452497) (lf 113254932578350) (lf 3154452497) (lf 3154452497)) (node (lf 62128917192721) (lf 12819152934) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880279) (lf 8707908114877520871436) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465157) (lf 774698308261478416) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524279119913) (lf 136351656640566) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568553853078) (lf 1098983325056270396) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664527037) (lf 7231970444888118886438) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914654638229) (lf 426008) (lf 103914654638229) (lf 103914654638229)) (node (lf 5704818693) (lf 9150539933640156676168) (lf 5704818693) (lf 5704818693)) (node (lf 7047258181) (lf 1099008066416705644) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 7305793459875714990136) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 129755928952906) (lf 13356032135)) (node (lf 101716168335497) (lf 819747494782468136) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436432397) (lf 1004403881369075724) (lf 5436432397) (lf 5436432397)) (node (lf 7584194641) (lf 7305658327697637818380) (lf 7584194641) (lf 7584194641))) (node (node (lf 5301723143) (lf 1597464) (lf 5301723143) (lf 5301723143)) (node (lf 133603213631667) (lf 917550) (lf 133603213631667) (lf 133603213631667)) (node (lf 63228026200147) (lf 11409285162) (lf 63228026200147) (lf 63228026200147)) (node (lf 136905775554745) (lf 6936804515414115024916) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691192343) (lf 109960827043856) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 136351925076026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386011) (lf 1062957277017636932) (lf 16980386011) (lf 16980386011)) (node (lf 2105567) (lf 97867943788586) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 15033171992) (lf 188431) (lf 188431)) (node (lf 118211393167559) (lf 954876378217087054) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 7305577260705321746440) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 7748569360841078079544) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 111063291478076) (lf 155659)) (node (lf 6509830173) (lf 756690506821730332) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 9150593984532266614870) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355079848104) (lf 8560117987306438590472) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 900812293645844612) (lf 3178857) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1053944578930204810) (lf 8265105207707556298792) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912858267791) (lf 1004393986301149204) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306159701) (lf 7231970430594467725324) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114909770817673) (lf 917571) (lf 114909770817673) (lf 114909770817673)) (node (lf 1499191) (lf 14362001460) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 860290895269298232) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 8707745989688981749780) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378251) (lf 9298113855443775946768) (lf 1946378251) (lf 1946378251)) (node (lf 68723570810909) (lf 117661569302606) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 1098989372571549770) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 8707908131370195288106) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 8707755023276515573828) (lf 4630585349)) (node (lf 1409156) (lf 109961632350236) (lf 1409156) (lf 1409156)) (node (lf 114912455598217) (lf 860285394489851912) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 108860778528776) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3309941) (lf 13624369291) (lf 13624369291)) (node (lf 12684992653) (lf 123156845821996) (lf 12684992653) (lf 12684992653)) (node (lf 62127843434569) (lf 14966489108) (lf 62127843434569) (lf 62127843434569)) (node (lf 138554908754132) (lf 7674755338759085572108) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 14161207443) (lf 7822122127965194256400) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1008922871206674484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416725) (lf 882810542942093372) (lf 16443416725) (lf 16443416725)) (node (lf 16980599029) (lf 127553281785876) (lf 16980599029) (lf 16980599029))) (node (node (lf 85835946946058649289785356) (lf 1116978477548142616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1597507) (lf 14630649946) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 15571083368) (lf 827427) (lf 827427)) (node (lf 3293449) (lf 127555295051826) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 8707908145663846449220) (lf 2617319431)) (node (lf 2751782921) (lf 9150539909450900865052) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385788735498) (lf 14966390792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 6124985642184786214924) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583670313) (lf 138546787024942) (lf 7583670313) (lf 7583670313)) (node (lf 123709085573265) (lf 860285396771553322) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577650871) (lf 7748380189865518874644) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371454885892) (lf 819734300642934800) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136901614297257) (lf 8265069186607118663734) (lf 136901614297257) (lf 136901614297257)) (node (lf 12765696389844703002650) (lf 1004411581708681284) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1056891) (lf 7674728331454972461094) (lf 1056891) (lf 1056891))) (node (node (lf 10537312397) (lf 119852807651352) (lf 10537312397) (lf 10537312397)) (node (lf 954873085387358340) (lf 8265123239698251857992) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 6789032397843495747592) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 107764488110136) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 115462680232016) (lf 22541666230281)) (node (lf 15637881001) (lf 92366493351976) (lf 15637881001) (lf 15637881001)) (node (lf 7315529797) (lf 882782499154460684) (lf 7315529797) (lf 7315529797)) (node (lf 7852679251) (lf 6936741460621285212172) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 11543273516) (lf 13892722831) (lf 13892722831)) (node (lf 133053390700723) (lf 1008919572671741998) (lf 133053390700723) (lf 133053390700723)) (node (lf 102158438002440724053245970) (lf 1098983323848310826) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641238713) (lf 101165002326036) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 119856431841296) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 9150485882748046737466) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980336797) (lf 1099000917779185732) (lf 16980336797) (lf 16980336797)) (node (lf 2056415) (lf 8560118005998136262698) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 954873077803057176) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 8265123242996786741326) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 8707529810309797806088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 9002947957855609290808) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 8560226102284798001212) (lf 1204357)) (node (lf 10805813393) (lf 85765397004316) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874249) (lf 9298276023513268551766) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 103363220307976) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3342697) (lf 2885787659) (lf 2885787659)) (node (lf 3020251149) (lf 1116985074618597416) (lf 3020251149) (lf 3020251149)) (node (lf 131405532684431) (lf 860290892853379092) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329169461) (lf 103363488743436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936836693155233932) (lf 1008919579315667022) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 30239992635415) (lf 16643981364) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 891817741928415288) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 8707754996888236507156) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 9298122862643030704144) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021037) (lf 136353267253326) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 13959422032) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 101167015591986) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 8560199085085080240196) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 119857237147676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936859236700815496) (lf 860290892048072712) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930605) (lf 8707773004689676255240) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1946263563) (lf 3424633) (lf 1946263563) (lf 1946263563)) (node (lf 1062952877763674252) (lf 7822320301741961707564) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223433) (lf 1098983322371915796) (lf 6510223433) (lf 6510223433)) (node (lf 8121147495) (lf 114358605185036) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 92368640737296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 123152819290164) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 1004411581171810364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598973) (lf 9003056024455457079316) (lf 16980598973) (lf 16980598973))) (node (node (lf 10478020865789331144716) (lf 92366493253656) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 680003) (lf 138553498501216) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 16376127604) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 7231970454783723536440) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 8560226107782356140102) (lf 9597689991)) (node (lf 57727112241161) (lf 6862963506918730334248) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314768011) (lf 1098983321566609416) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943823) (lf 7305577262904345001996) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907479523466) (lf 3408255) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1369155862459154472) (lf 12482723886) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 114912791167120) (lf 1004406082405629994) (lf 114912791167120) (lf 114912791167120)) (node (lf 70926621024313) (lf 6936741465019331723284) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 954848892909928580) (lf 981863889644191760) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475176) (lf 1116992771199991862) (lf 136351858475176) (lf 136351858475176)) (node (lf 14698569883) (lf 936856487451033668) (lf 14698569883) (lf 14698569883)) (node (lf 1007727) (lf 108862791794726) (lf 1007727) (lf 1007727))) (node (node (lf 270363) (lf 100063074762776) (lf 270363) (lf 270363)) (node (lf 47834058006599) (lf 1008916275210747976) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 7674476113383164837896) (lf 7986798663) (lf 7986798663)) (node (lf 3408159) (lf 7674737348549831868472) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869319544422404) (lf 3408225) (lf 8707908152260916215888) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 109962437656616) (lf 1400875) (lf 1400875)) (node (lf 1495254455284219972) (lf 909804096918732812) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 7718199347) (lf 8560054939110678544396) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 548916) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 1008926169741606958) (lf 33538930286643) (lf 33538930286643)) (node (lf 133605092925651) (lf 882810542271004722) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153058410315284664) (lf 7231970434992514236436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963870385950048390) (lf 138548129792016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150620029098) (lf 8265105217603160948794) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980287645) (lf 1044943978019749958) (lf 16980287645) (lf 16980287645)) (node (lf 2023615) (lf 103365502009386) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 1135017065582231576) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 1008919573745631310) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642281) (lf 91268592222216) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211569) (lf 129754720993336) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 129754989428796) (lf 1597575)) (node (lf 319523) (lf 10469408796) (lf 319523) (lf 319523)) (node (lf 12101532530700077006856) (lf 1826879) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906726091) (lf 7453367386077380771848) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 3285391) (lf 5033517067) (lf 5033517067)) (node (lf 4094009357) (lf 954857684640104492) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092566125265038) (lf 1004410478975811604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 112434676557187076642734132) (lf 7674728317161321299980) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3422724115) (lf 79168327057424) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 109958679560244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916741) (lf 12348809272) (lf 14295916741) (lf 14295916741)) (node (lf 68727329366077) (lf 8707773011286746021908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 9150593946049359642640) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198956) (lf 14227996756) (lf 138551150198956) (lf 138551150198956)) (node (lf 12987084341976450596896) (lf 14094426194) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3285391) (lf 9002857882564526833714) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 8560226106682844512324) (lf 10000375941)) (node (lf 127004935774343) (lf 138548935098396) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044949476249731208) (lf 1004410478170505224) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127639725) (lf 9002947931467330224136) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020136461) (lf 3539321) (lf 3020136461) (lf 3020136461)) (node (lf 91277957943849737030778894) (lf 927836088755142700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510223377) (lf 1004406082137194534) (lf 6510223377) (lf 6510223377)) (node (lf 16712130803) (lf 115458116829196) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004497941) (lf 6862963493724590800912) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772715033) (lf 116560447045686) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116066455) (lf 12617244732) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050861) (lf 6936804525309719674918) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537361557) (lf 954857684640038936) (lf 10537361557) (lf 10537361557)) (node (lf 1728707) (lf 8043708267617806041160) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1062977062656868447) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 103366441533496) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 114362765934666) (lf 11208351879)) (node (lf 57728185999369) (lf 927833887449923624) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173196812426) (lf 860280996711710732) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211053) (lf 8707529812508821061644) (lf 7584211053) (lf 7584211053))) (node (node (lf 3154255887) (lf 9663963152) (lf 3154255887) (lf 3154255887)) (node (lf 32439284441139) (lf 14227767342) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 891817740988891178) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 6936777493816350752788) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 116558702747780) (lf 819734304535265296) (lf 116558702747780) (lf 116558702747780)) (node (lf 67624059232307) (lf 117660227125306) (lf 67624059232307) (lf 67624059232307)) (node (lf 120410684874907) (lf 13154115652) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 9002956955159259398182) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221207) (lf 13825064984) (lf 221207) (lf 221207)) (node (lf 98530627489893313900199942) (lf 1135017065582559304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577798375) (lf 9002641686692668473352) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 7674755362948341383224) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499207) (lf 3514795) (lf 134154512400466) (lf 110510650499207)) (node (lf 90068884478223274941366282) (lf 123156577386536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 9396019212) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 6936804511016068513804) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957257) (lf 13422362659) (lf 5435957257) (lf 5435957257)) (node (lf 64325524299827) (lf 900819985864507444) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361377491) (lf 1004418177570586674) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 8560136008302017871892) (lf 8389615707) (lf 8389615707))) (node (node (lf 84626873552489231146975240) (lf 9150485859658302554128) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 116561655005256) (lf 1548349) (lf 1548349)) (node (lf 138553499271324) (lf 945866978798223434) (lf 138553499271324) (lf 138553499271324)) (node (lf 9445859000902036996286) (lf 108863060230186) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 1117009263874179096) (lf 1564823) (lf 1564823)) (node (lf 8486466154191170060422) (lf 1135020364117442638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 7748434226463977652232) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227955) (lf 7453367414664683094076) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 108864268189756) (lf 155653)) (node (lf 1318945) (lf 6862945485923151052828) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 981902374027870294) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 7305739390291907379208) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 110512261177481) (lf 3260771) (lf 9003074085033454960744) (lf 110512261177481)) (node (lf 102266125508746) (lf 8265042157312772997160) (lf 102266125508746) (lf 102266125508746)) (node (lf 131405666967755) (lf 1062926485121916940) (lf 131405666967755) (lf 131405666967755)) (node (lf 16309182643) (lf 101164465455116) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520417976457) (lf 14631329882) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325524299797) (lf 13422362676) (lf 64325524299797) (lf 64325524299797)) (node (lf 8929188018558074372242) (lf 1062954527366152242) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599003) (lf 7674728321559367811092) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345582600) (lf 9298086833846011674640) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570860061) (lf 136352864600136) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 1062960575552520266) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 127554758180906) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1089541) (lf 3162439) (lf 7674737355146901635140) (lf 1089541)) (node (lf 1409192) (lf 7379517370382741323804) (lf 1409192) (lf 1409192)) (node (lf 114912455614601) (lf 1004384089891045384) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846250155) (lf 8707745983091911983112) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3539313) (lf 11476787339) (lf 11476787339)) (node (lf 15906218155) (lf 116559775957036) (lf 15906218155) (lf 15906218155)) (node (lf 7583965263) (lf 945837291984273428) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863572) (lf 108861046964236) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013707411) (lf 702640709794234384) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1008919572671742004) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319253) (lf 1062972119954849848) (lf 134704470319253) (lf 134704470319253)) (node (lf 14020088513050675347516) (lf 9002947938064399990804) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8043618171440365453450) (lf 10469212184) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 14362214486) (lf 516143) (lf 516143)) (node (lf 1153045214564843680) (lf 1099000918718709842) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211529) (lf 8707773027779420438578) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3490127) (lf 127556503011396) (lf 1613957)) (node (lf 126456052375686) (lf 8265069172313467502620) (lf 126456052375686) (lf 126456052375686)) (node (lf 7181393995) (lf 1004418174752014344) (lf 7181393995) (lf 7181393995)) (node (lf 16913375404) (lf 134149546344456) (lf 16913375404) (lf 16913375404))) (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583686697) (lf 116553870114862) (lf 7583686697) (lf 7583686697)) (node (lf 101553901350691461298454544) (lf 11140849702) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577880247) (lf 9003074034455920082956) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 9150359758868735950864) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119897) (lf 8043681236124437119030) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798001593970114710) (lf 1099000917242314812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549821) (lf 7305757421183091310630) (lf 16980549821) (lf 16980549821))) (node (node (lf 10805813397) (lf 109955995041816) (lf 10805813397) (lf 10805813397)) (node (lf 97926681115941660810297348) (lf 9298113886230101524552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 5460866824533992112136) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 7453367412465659838520) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 134153975529546) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 837761893560385576) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315480645) (lf 860290892316508172) (lf 7315480645) (lf 7315480645)) (node (lf 7584161873) (lf 91268860657676) (lf 7584161873) (lf 7584161873))) (node (node (lf 5301985295) (lf 13087506460) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 16643981358) (lf 133602945163411) (lf 133602945163411)) (node (lf 50033483997203) (lf 14966669354) (lf 50033483997203) (lf 50033483997203)) (node (lf 136905775456441) (lf 7231952420594004721684) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838675991) (lf 113259361976336) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 138550948364346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101288605) (lf 1062957271447494724) (lf 15101288605) (lf 15101288605)) (node (lf 2105535) (lf 6936804527508742930474) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 917528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 8265105228598277226574) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 7748299118475156291592) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 114361557975096) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 8707773033276978577468) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 774704901304713244) (lf 2214797329) (lf 2214797329)) (node (lf 57729796874309) (lf 9298167937122211463254) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 8707691939896383438856) (lf 1925227) (lf 1925227))) (node (node (lf 900812294115631238) (lf 3211625) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 128655344099466) (lf 8265123222106065813544) (lf 128655344099466) (lf 128655344099466)) (node (lf 131405666967695) (lf 860280997248581652) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867093) (lf 7305757406889440149516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 720655664502898824) (lf 1597552) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 14630469684) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 882810542673657912) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250203) (lf 9002893894868871446548) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 8043744265628499492880) (lf 3959660571) (lf 3959660571)) (node (lf 68723570745373) (lf 119860592590926) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 1099000918181838922) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 6936804531906789441586) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 7674755369545411149892) (lf 1409392645)) (node (lf 1368103) (lf 113260167282716) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 1004400582565707784) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194667) (lf 8560181037701221892104) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624500363) (lf 3252619) (lf 13624500363) (lf 13624500363)) (node (lf 15906349229) (lf 11543642156) (lf 15906349229) (lf 15906349229)) (node (lf 62128917192783) (lf 1044940126843371540) (lf 62128917192783) (lf 62128917192783)) (node (lf 138555110105300) (lf 111060070252556) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 12013756563) (lf 8264843985735028801552) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 116555749425204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 882808887433527356) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067245757) (lf 129752305074196) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10477894764999764770828) (lf 92362466721816) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 565315) (lf 136354072559706) (lf 565315) (lf 565315)) (node (lf 843811) (lf 15839256684) (lf 843811) (lf 843811)) (node (lf 3326217) (lf 129754318340146) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3195219) (lf 9003056050843736145988) (lf 4764803079)) (node (lf 7046766631) (lf 8265105201110486532124) (lf 7046766631) (lf 7046766631)) (node (lf 129207314800843) (lf 1044940126038065160) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 6272559594774731063308) (lf 7584210991) (lf 7584210991))) (node (node (lf 6346382602072256233604) (lf 3539325) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583670289) (lf 837769590141796398) (lf 7583670289) (lf 7583670289)) (node (lf 123709085524113) (lf 860288695306485802) (lf 123709085524113) (lf 123709085524113)) (node (lf 9150697582724241866934) (lf 91269397528596) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108525670547) (lf 9664102416) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416630952) (lf 8265096208204882935862) (lf 12416630952) (lf 12416630952)) (node (lf 12765696389844702937114) (lf 909834889686761540) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1056887) (lf 7748515307749944885286) (lf 1056887) (lf 1056887))) (node (node (lf 12684861589) (lf 123151745187864) (lf 12684861589) (lf 12684861589)) (node (lf 109964384813188) (lf 981894677446475848) (lf 109964384813188) (lf 109964384813188)) (node (lf 7449944167) (lf 6936606350433440595976) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 8560172056890246201400) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 3539291) (lf 127557308317776) (lf 40133852274697)) (node (lf 15637749897) (lf 100066832859176) (lf 15637749897) (lf 15637749897)) (node (lf 5436383245) (lf 1004410478438940684) (lf 5436383245) (lf 5436383245)) (node (lf 7852679219) (lf 7231889365801174908940) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 13087637548) (lf 13892706443) (lf 13892706443)) (node (lf 133053122240658) (lf 1008922871206674478) (lf 133053122240658) (lf 133053122240658)) (node (lf 102158438020455122562727954) (lf 1099000916034355242) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956185273) (lf 8560117993903508357140) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159239) (lf 123154966773776) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 9298059835337991585850) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980386005) (lf 13289119814) (lf 16980386005) (lf 16980386005)) (node (lf 2056383) (lf 8707691958588081111082) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 981894675969933336) (lf 1564833) (lf 1564833)) (node (lf 127007083520135) (lf 981897975981359182) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 9002677715489687502856) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 115461069619256) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 8707800054874742849596) (lf 1597573)) (node (lf 15100813469) (lf 837755296490569756) (lf 15100813469) (lf 15100813469)) (node (lf 12101532530700077023300) (lf 1008926170815397978) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7181262891) (lf 8560136001704948105224) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3178861) (lf 5033271307) (lf 5033271307)) (node (lf 7315234859) (lf 819749693805674540) (lf 7315234859) (lf 7315234859)) (node (lf 8781650092566125297862) (lf 1004406080929234964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 112434676557187077582258228) (lf 8560136003903971360780) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 936836693155233928) (lf 1008923977362178134) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 65424633258023) (lf 16912449588) (lf 65424633258023) (lf 65424633258023)) (node (lf 1531270608053633044) (lf 936853738202202168) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2072701) (lf 9002902902068126203924) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 8265123208911926280208) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 138552290541646) (lf 139100906021021) (lf 139100906021021)) (node (lf 1585337444088922192) (lf 14966980688) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3187075) (lf 9002839868166017318962) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 8707773037675025088580) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 123155772080156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560226109437932765320) (lf 1004406080123928584) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584194605) (lf 114358336749576) (lf 7584194605) (lf 7584194605))) (node (node (lf 1946296333) (lf 3449251) (lf 1946296333) (lf 1946296333)) (node (lf 3154468903) (lf 900814490990870572) (lf 3154468903) (lf 3154468903)) (node (lf 7583965257) (lf 1099000914557960212) (lf 7583965257) (lf 7583965257)) (node (lf 8121147479) (lf 8560226075896518934540) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 756683909751963664) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 102266795671606) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104422856248573974) (lf 1004413780195098684) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224719085) (lf 9003074038853966594068) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478020867438799912972) (lf 1134999473395925016) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1614019) (lf 16643981424) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 16375513183) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 7305757431078695960632) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 127556637229126) (lf 10134560903)) (node (lf 3825541129) (lf 94569274638376) (lf 3825541129) (lf 3825541129)) (node (lf 1053962173398212802) (lf 1099000913752653832) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 7453151215494289850380) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907278172292) (lf 3441023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124825265393434640) (lf 102262098051118) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 123159329751184) (lf 882810541734133802) (lf 123159329751184) (lf 123159329751184)) (node (lf 13872528070710259515496) (lf 93468420816916) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 116558702747794) (lf 1008885487811067920) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644513960) (lf 109963645616186) (lf 16644513960) (lf 16644513960)) (node (lf 16846119115) (lf 936856481008582724) (lf 16846119115) (lf 16846119115)) (node (lf 1007711) (lf 111061815083046) (lf 1007711) (lf 1007711))) (node (node (lf 270359) (lf 12482723864) (lf 270359) (lf 270359)) (node (lf 56630151028807) (lf 9150593976835685220424) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986798631) (lf 76974940848136) (lf 7986798631) (lf 7986798631)) (node (lf 3440927) (lf 108863999754296) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605869320014209030) (lf 3440993) (lf 9003074071839315427408) (lf 79791760605869320014209030)) (node (lf 58827831894059) (lf 113260972589096) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061718728716) (lf 945860934504169484) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16577896691) (lf 8707628891700623392780) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957193) (lf 1597492) (lf 1140957193) (lf 1140957193)) (node (lf 31339638579221) (lf 1135026961187029038) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211795902611) (lf 1004410480989077554) (lf 118211795902611) (lf 118211795902611)) (node (lf 1121531563521933496) (lf 7453331363877431509012) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31337759301641) (lf 8043681215233716191248) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 981886980865081402) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553499271380) (lf 1062958376529264710) (lf 138553499271380) (lf 138553499271380)) (node (lf 1958111) (lf 8560136020396645777450) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 1008919572671741976) (lf 1564827) (lf 1564827)) (node (lf 8486466157489772093634) (lf 9150593980134220103758) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129453998121) (lf 6936741458422261956616) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244337) (lf 134152767569976) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 134153036005436) (lf 1204363)) (node (lf 352291) (lf 900805692213329948) (lf 352291) (lf 352291)) (node (lf 114912455614661) (lf 860264503768612872) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 7674728314962298044424) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 7315365933) (lf 100067101294636) (lf 7315365933) (lf 7315365933)) (node (lf 8781650092016033906830) (lf 891817739512496148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 107761535320076) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 9663873040) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 1135017065582231604) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416787) (lf 14966784056) (lf 16443416787) (lf 16443416787)) (node (lf 14020102025499227619436) (lf 7748569341049868779540) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698111123) (lf 1116971880479064080) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198940) (lf 136353669906516) (lf 138551150198940) (lf 138551150198940)) (node (lf 12987084341976450596896) (lf 14093639762) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293443) (lf 7674728338052042227762) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155205) (lf 3359055) (lf 8707800059272789360708) (lf 1155205)) (node (lf 100066833784966) (lf 7822320292945868685340) (lf 100066833784966) (lf 100066833784966)) (node (lf 1663051) (lf 891817738707189768) (lf 1663051) (lf 1663051)) (node (lf 16913375466) (lf 115457848393736) (lf 16913375466) (lf 16913375466))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154485289) (lf 1008900882047959084) (lf 3154485289) (lf 3154485289)) (node (lf 7583965201) (lf 882796792805621798) (lf 7583965201) (lf 7583965201)) (node (lf 16712130791) (lf 127552744914956) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 94567664025616) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136297) (lf 117659958689846) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553951430) (lf 14966816828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224653501) (lf 7674674288259443916838) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537361549) (lf 3490037784) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 8265069196502723313736) (lf 1613893) (lf 1613893)) (node (lf 133056612319426) (lf 1099005865245966440) (lf 133056612319426) (lf 133056612319426)) (node (lf 3375385) (lf 8560136028093227171896) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 8707800062571324244042) (lf 13355835527)) (node (lf 12416524455) (lf 954855485616799784) (lf 12416524455) (lf 12416524455)) (node (lf 8634058124478159274122) (lf 860285394758287372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695761) (lf 9002677717688710758412) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 9664225296) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 14362001454) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618231379) (lf 909832139498405930) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259417144) (lf 7674647256766074994708) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237015) (lf 9150404794865009737744) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 119859250413626) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 14966882372) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 127554489745446) (lf 2105595) (lf 2105595))) (node (node (lf 221199) (lf 14227767320) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 9298276015816687157320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 6789068426640514777096) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 111063023042616) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261111943) (lf 3539297) (lf 9003056058540317540434) (lf 110512261111943)) (node (lf 90068884532266470469812234) (lf 11275206696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523139655) (lf 14966423564) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 7231952416195958210572) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907356971112272592904) (lf 13423370312) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64324987412501) (lf 954863182198259764) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953375891) (lf 12819251250) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615675) (lf 8707709960891962720276) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330320810210796666888) (lf 7822347307946563190800) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064504365) (lf 117661166649416) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553096568988) (lf 13557555274) (lf 138553096568988) (lf 138553096568988)) (node (lf 2105473) (lf 8707773023381373927466) (lf 2105473) (lf 2105473))) (node (node (lf 1826967) (lf 1008923970718318616) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 8265105231896812109908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 97865662087176) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326259) (lf 7674728343549600366652) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 8707755018878469062716) (lf 286725)) (node (lf 2214830105) (lf 92369446043676) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874311) (lf 9150566962934502342742) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093864) (lf 7674674271766769500168) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 756683911430455428) (lf 3309923) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128655344107691) (lf 8265069178910537269288) (lf 128655344107691) (lf 128655344107691)) (node (lf 114912858300559) (lf 1098983321835044876) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224480056519836713138) (lf 8560117989505461846028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697043081) (lf 15033983072) (lf 114908697043081) (lf 114908697043081)) (node (lf 11363716797751741530132) (lf 13825065012) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8929206032956583854226) (lf 1062972119552196658) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980598971) (lf 107762072190996) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 7896161305839299887120) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 138551887888456) (lf 33538661785629) (lf 33538661785629)) (node (lf 778327) (lf 1062960569982378058) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 129753781469226) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 872488965) (lf 3211591) (lf 108864805060676) (lf 872488965)) (node (lf 11544100996) (lf 102265050841116) (lf 11544100996) (lf 11544100996)) (node (lf 128106595147913) (lf 860280996443275272) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 9002893888271801679880) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059277) (lf 117659287601196) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465169) (lf 12819005460) (lf 5436465169) (lf 5436465169)) (node (lf 138555110105330) (lf 8560181039900245147660) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161191059) (lf 702640710196887568) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 113257214492724) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443416773) (lf 1098983324787834936) (lf 16443416773) (lf 16443416773)) (node (lf 14020102025498824900668) (lf 115458653700116) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1286173) (lf 900805692213133336) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 136353804124246) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 15570821224) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 114361155321906) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3539279) (lf 129755526299716) (lf 1105927)) (node (lf 1384489) (lf 8265096193911231774748) (lf 1384489) (lf 1384489)) (node (lf 6107521035) (lf 12818907144) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 8707908112678497615880) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583686673) (lf 123151745187886) (lf 7583686673) (lf 7583686673)) (node (lf 123709085573321) (lf 14966636582) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781975) (lf 6936723450620822208532) (lf 16577781975) (lf 16577781975))) (node (node (lf 83417800140907063963435012) (lf 9664053264) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279021593) (lf 8265042165009354391606) (lf 66524279021593) (lf 66524279021593)) (node (lf 1794139) (lf 891820491177246788) (lf 1794139) (lf 1794139)) (node (lf 16980484285) (lf 103365233573926) (lf 16980484285) (lf 16980484285))) (node (node (lf 10805813389) (lf 116553870114840) (lf 10805813389) (lf 10805813389)) (node (lf 117111478853765) (lf 8043744296414825070664) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 6124949611188743929864) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 7674728341350577111096) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3440987) (lf 8707908148962381332554) (lf 1122313)) (node (lf 128104447402121) (lf 11274715176) (lf 128104447402121) (lf 128104447402121)) (node (lf 5033730061) (lf 1004406080392364044) (lf 5033730061) (lf 5033730061)) (node (lf 111225898279995991999184976) (lf 8707610877302113878028) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731956875) (lf 13087604776) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 16912449582) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438020456222141603906) (lf 1044940128319766570) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303956283625) (lf 7674674278363839266836) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838921751) (lf 116557896908816) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 7822320309438543102010) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980336853) (lf 1062972120760156228) (lf 16980336853) (lf 16980336853)) (node (lf 2056439) (lf 7674674290458467172394) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 16643981336) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 9150548944137946316878) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 81372987424776) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 8560226100085774745656) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 7748569363040101335100) (lf 1106053)) (node (lf 6509830169) (lf 94568469331996) (lf 6509830169) (lf 6509830169)) (node (lf 44535120437257) (lf 1117010363386036310) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 7231970428395444469768) (lf 7449976939) (lf 7449976939))) (node (node (lf 900812294115631236) (lf 3228009) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1417261) (lf 1008898683024703528) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 1004400583371014164) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 7453331359479384997900) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674566190327676371080) (lf 16644595832) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424767508531) (lf 15033172020) (lf 65424767508531) (lf 65424767508531)) (node (lf 46734814781461) (lf 882806688410271800) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 108861583835156) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 8265105194513416765456) (lf 6107144219) (lf 6107144219)) (node (lf 11658900734476825231388) (lf 123159127523406) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1827031) (lf 945870277333106768) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 7231952437086679138354) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 7748542345840383574084) (lf 4630618117)) (node (lf 30239724216359) (lf 116558702215196) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 860288693024784392) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194661) (lf 7674755336560062316552) (lf 7584194661) (lf 7584194661))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906218125) (lf 136350985551916) (lf 15906218125) (lf 15906218125)) (node (lf 53331750412305) (lf 1062954525352886292) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 8707773006888699510796) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 702640714223419408) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1008923970718318644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 1004410481660166204) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599021) (lf 134150351650836) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478020867438799962132) (lf 11274616856) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 581699) (lf 15033303136) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 15838576735) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 134152364916786) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3277139) (lf 9003074065242245660740) (lf 2617368583)) (node (lf 31338833174537) (lf 963856089681149980) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416439435) (lf 1044909887320743944) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 6936642381429482881036) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 3359103) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583637521) (lf 12214255662) (lf 7583637521) (lf 7583637521)) (node (lf 123159329751240) (lf 1004403883382341674) (lf 123159329751240) (lf 123159329751240)) (node (lf 2039929) (lf 8707610881700160389140) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 927820693310439440) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513974) (lf 8265105215404137693238) (lf 16644513974) (lf 16644513974)) (node (lf 14698569931) (lf 909834883244310596) (lf 14698569931) (lf 14698569931)) (node (lf 1056863) (lf 107763280150566) (lf 1056863) (lf 1056863))) (node (node (lf 12684861581) (lf 7516618776) (lf 12684861581) (lf 12684861581)) (node (lf 116561454579844) (lf 9150566955237920948296) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047274567) (lf 7231754255613330292744) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 8707746009480191049784) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 129756331606096) (lf 40134926082057)) (node (lf 128105521160329) (lf 102265856147496) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315529741) (lf 891817738975625228) (lf 7315529741) (lf 7315529741)) (node (lf 7986896947) (lf 7305676342096147333132) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 1597486) (lf 13892706439) (lf 13892706439)) (node (lf 133053390676114) (lf 1135023662652096558) (lf 133053390676114) (lf 133053390676114)) (node (lf 102158438020456222074355730) (lf 860290894866645042) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153058410315284712) (lf 8707691946493453205524) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642887) (lf 9664593936) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 8265069188806141919290) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101239453) (lf 13288333382) (lf 15101239453) (lf 15101239453)) (node (lf 2023663) (lf 7231970447087142141994) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 109958679560216) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 9150566958536455831630) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243913) (lf 6789149491433807593480) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359023) (lf 9002956965054864048184) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 9002947960054632546364) (lf 1138823)) (node (lf 15100813457) (lf 10469359644) (lf 15100813457) (lf 15100813457)) (node (lf 12101424440460528091144) (lf 9150593986731289870426) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040960235) (lf 8707709954294892953608) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 3244397) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723179) (lf 11543101484) (lf 59927477723179) (lf 59927477723179)) (node (lf 8191291231262545068174) (lf 882810540257738772) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 112434528969722038816768052) (lf 8707709956493916209164) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936836693155217544) (lf 1008926176385433690) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93694038668630720082395158) (lf 954873077803057204) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1531287650685304852) (lf 1004418177973239864) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 68727732084845) (lf 7674755343157132083220) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550643867) (lf 981863891120898064) (lf 12550643867) (lf 12550643867)) (node (lf 139100905906333) (lf 117661971955796) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585320401457250336) (lf 1062963868517261392) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195139) (lf 7674692309255023198258) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122437) (lf 3244363) (lf 9002920942854914785348) (lf 1122437)) (node (lf 100616656707719) (lf 10469900316) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044945627757707400) (lf 882810539452432392) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389500973) (lf 8560226073697495678984) (lf 8389500973) (lf 8389500973))) (node (node (lf 3020038157) (lf 3473785) (lf 3020038157) (lf 3020038157)) (node (lf 3154468879) (lf 9298059827641410191404) (lf 3154468879) (lf 3154468879)) (node (lf 5436416017) (lf 1004400584578973734) (lf 5436416017) (lf 5436416017)) (node (lf 8121147447) (lf 8707800028486463782924) (lf 8121147447) (lf 8121147447))) (node (node (lf 29138736029715) (lf 774698303832293392) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339772813337) (lf 109963377180726) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 1004418178241675324) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050869) (lf 6936741474914936373286) (lf 17249050869) (lf 17249050869))) (node (node (lf 86322065875085) (lf 94561490010136) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 16912449648) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 16376389748) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 7453331383668640809016) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 129755660517446) (lf 11208302727)) (node (lf 7046897705) (lf 837761893560336424) (lf 7046897705) (lf 7046897705)) (node (lf 981897982089117834) (lf 860268902083624972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407344877774) (lf 81373255860236) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 774704907479523460) (lf 3506559) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1369155862324903952) (lf 13422362670) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 1008921229322158224) (lf 882798991828877354) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 113643749955258445950943288) (lf 8707628896098669903892) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 116558232961156) (lf 79172353818640) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 113262180548666) (lf 1531963) (lf 1531963)) (node (lf 14698504347) (lf 945863680263340100) (lf 14698504347) (lf 14698504347)) (node (lf 974959) (lf 114360350015526) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 900822184887795736) (lf 270351) (lf 270351)) (node (lf 43435608825863) (lf 9298167929425630068808) (lf 43435608825863) (lf 43435608825863)) (node (lf 6912794663) (lf 8559919828922833928200) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 8560181064089500958776) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014209028) (lf 3473761) (lf 127557442535506) (lf 79791760605869320014209028)) (node (lf 90067113590792198824411146) (lf 116559507521576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495254455284219916) (lf 1004418175020449804) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 16846332147) (lf 8560090967907697573900) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 13087719478) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 138546787516462) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605361361107) (lf 891817741525762098) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153058410315186360) (lf 7674692292762348781588) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143619751945) (lf 8265042144118633463824) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150619963546) (lf 9150566947541339553850) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123159933780124) (lf 1098987173548294214) (lf 123159933780124) (lf 123159933780124)) (node (lf 1958079) (lf 8707709972986590625834) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 1008922871206674456) (lf 1826971) (lf 1826971)) (node (lf 7896134315035445444742) (lf 9298167932724164952142) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500509225) (lf 93467615510536) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162419) (lf 8707908139066776682552) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597579) (lf 3260741) (lf 8707908141265799938108) (lf 1597579)) (node (lf 417827) (lf 954848888547082268) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 1004379691844468744) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 7748515291257270468616) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 7315234829) (lf 102266124582956) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 909808494965243924) (lf 1712209) (lf 1712209)) (node (lf 136905641320661) (lf 8560172032700990390284) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570453523) (lf 954842291477086224) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 954876376337989684) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916693) (lf 1044940129259290680) (lf 14295916693) (lf 14295916693)) (node (lf 114852675792889672658419772) (lf 114359142055956) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 1134986279256981520) (lf 12550627467) (lf 12550627467)) (node (lf 138551150084252) (lf 138552693194836) (lf 138551150084252) (lf 138551150084252)) (node (lf 17248821457) (lf 14966997074) (lf 17248821457) (lf 17248821457)) (node (lf 3326211) (lf 107764085456946) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 9002947964452679057476) (lf 13221601413)) (node (lf 126456052383911) (lf 900805694897848348) (lf 126456052383911) (lf 126456052383911)) (node (lf 6107553867) (lf 891787499385962504) (lf 6107553867) (lf 6107553867)) (node (lf 138554371817644) (lf 9002956938666584981512) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 86321394720907) (lf 3219847) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154485265) (lf 102258474123310) (lf 3154485265) (lf 3154485265)) (node (lf 62128917192777) (lf 1004410480183771174) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130775) (lf 129751768203276) (lf 16712130775) (lf 16712130775))) (node (node (lf 29138736029701) (lf 7600833256674315042832) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524279136281) (lf 123157516910646) (lf 66524279136281) (lf 66524279136281)) (node (lf 999917328870719638) (lf 1044940129527726140) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249050813) (lf 101166210285606) (lf 17249050813) (lf 17249050813))) (node (node (lf 12684861595) (lf 376856) (lf 12684861595) (lf 12684861595)) (node (lf 5704851525) (lf 7896161336625625464904) (lf 5704851525) (lf 5704851525)) (node (lf 7315726437) (lf 1099008064269221996) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 8707709980683172020280) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 115462277578826) (lf 11208417415)) (node (lf 11342766217) (lf 1008898681950552104) (lf 11342766217) (lf 11342766217)) (node (lf 5436432453) (lf 1004400582834143244) (lf 5436432453) (lf 5436432453)) (node (lf 7584194665) (lf 6272640659568023879692) (lf 7584194665) (lf 7584194665))) (node (node (lf 3154239499) (lf 13087408144) (lf 3154239499) (lf 3154239499)) (node (lf 92487031319405306755432466) (lf 14630469678) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63227757764691) (lf 945849386612178986) (lf 63227757764691) (lf 63227757764691)) (node (lf 13872528070710125199416) (lf 97866467393556) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1677910035) (lf 102264245534736) (lf 1677910035) (lf 1677910035)) (node (lf 94902964506261946789871642) (lf 123157785346106) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956382669815962) (lf 1044942878508122180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 129753513033766) (lf 2105591) (lf 2105591))) (node (node (lf 516123) (lf 14362001432) (lf 516123) (lf 516123)) (node (lf 98531217821732469624815622) (lf 8043735292514105196622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 6936642379230459625480) (lf 15638257831) (lf 15638257831)) (node (lf 3227943) (lf 8707773031077955321912) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92918464454789) (lf 3162467) (lf 129757942218856) (lf 92918464454789)) (node (lf 102815948431499) (lf 136350717116456) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465358) (lf 1044940126306500620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 7305739392490930634764) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724190736521) (lf 13826023502) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538930286613) (lf 100063074762804) (lf 33538930286613) (lf 33538930286613)) (node (lf 133605092909203) (lf 11946156082) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255135803) (lf 9002857866071852417044) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598996) (lf 8265069165716397735952) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064504349) (lf 119860189937736) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553499222172) (lf 13556768842) (lf 138553499222172) (lf 138553499222172)) (node (lf 8658067577) (lf 114360618450986) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 136347495825432) (lf 1564815) (lf 1564815)) (node (lf 1646665) (lf 963886876006727764) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 9002812823478508863496) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424565) (lf 107764756545596) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 7674755365147364638780) (lf 90119)) (node (lf 2214830097) (lf 7379454319987958022172) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453641) (lf 1008923971792142422) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541313192) (lf 101164197019656) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 900799099506311300) (lf 3342691) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128654404575370) (lf 927833889731887144) (lf 128654404575370) (lf 128654404575370)) (node (lf 131405666967751) (lf 1099000914021089292) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 8707691942095406694412) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817677) (lf 917539) (lf 114909770817677) (lf 114909770817677)) (node (lf 11363716799950966136852) (lf 14227767348) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8929206034056095482002) (lf 1099000916571226162) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 8560172037099036901396) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378259) (lf 954842293356625936) (lf 1946378259) (lf 1946378259)) (node (lf 68723570810925) (lf 116562057658446) (lf 68723570810925) (lf 68723570810925)) (node (lf 778319) (lf 1062972121162809418) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 134151828045866) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 8560181070686570725444) (lf 1409359877)) (node (lf 1376388) (lf 7379535384781250838556) (lf 1376388) (lf 1376388)) (node (lf 128107132035269) (lf 1004396184519131144) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 7674737322161552801800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3277173) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125901) (lf 119858310889516) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 9932890132) (lf 53331750412361) (lf 53331750412361)) (node (lf 136355885498580) (lf 8707754992490189996044) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12013723795) (lf 85771570872336) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 981901273039798324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295802005) (lf 1099000916973879352) (lf 14295802005) (lf 14295802005)) (node (lf 139105067245805) (lf 8560235087493820203028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 33537050976269) (lf 85769423388696) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 138552827412566) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 15570108511) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 9002947954557074407474) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006706695) (lf 3211601) (lf 134153572876356) (lf 1006706695)) (node (lf 3825541159) (lf 954848890426392604) (lf 3825541159) (lf 3825541159)) (node (lf 50033081278475) (lf 9127583752) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211047) (lf 9003074032256896827400) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293082253) (lf 3473789) (lf 95118293082253) (lf 95118293082253)) (node (lf 3020234769) (lf 7516618798) (lf 3020234769) (lf 3020234769)) (node (lf 114912858284177) (lf 1099000915765919782) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577781943) (lf 7231871355800711905300) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840614172431630340) (lf 1116971880478523408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511025036863824265240) (lf 9298059833138968330294) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765570287405265141786) (lf 891820484734795844) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 9445872513900345131196) (lf 8707709970787567370278) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386137229) (lf 117653515960344) (lf 103914386137229) (lf 103914386137229)) (node (lf 116561655931074) (lf 8265105225299742343240) (lf 116561655931074) (lf 116561655931074)) (node (lf 7852564549) (lf 6272523563778688778248) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 7748515317645549535288) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271621) (lf 3473755) (lf 9003074068540780544074) (lf 13745036271621)) (node (lf 12416524425) (lf 900812289283096616) (lf 12416524425) (lf 12416524425)) (node (lf 7315480589) (lf 882810539720867852) (lf 7315480589) (lf 7315480589)) (node (lf 1990771) (lf 6789167508031340363788) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 11543085091) (lf 9731956871) (lf 9731956871)) (node (lf 102266796662930) (lf 109958679560238) (lf 102266796662930) (lf 102266796662930)) (node (lf 102157552558725185994768402) (lf 1062954526829281322) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303956283577) (lf 7748461254658811691028) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 117657408552976) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 8265042167208377647162) (lf 103916399648923) (lf 103916399648923)) (node (lf 14698586269) (lf 1098986074036666436) (lf 14698586269) (lf 14698586269)) (node (lf 2056431) (lf 101166478721066) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 16912449560) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 9298122896727891165262) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 8559955857719852957704) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 8707800052675719594040) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 114361826410556) (lf 1138821)) (node (lf 6509830161) (lf 7822194192156302082076) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 1135024762163953750) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 7674692286165279014920) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 4094009387) (lf 9150593959243499175976) (lf 4094009387) (lf 4094009387)) (node (lf 113813078204559) (lf 860288693830090772) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 7674692288364302270476) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 936828446616682632) (lf 16913031292) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772698647) (lf 917556) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158293) (lf 1004410481391730744) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846119099) (lf 8560181044298291658772) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 9150548910053085855760) (lf 6107389979) (lf 6107389979)) (node (lf 103916399599773) (lf 13825343566) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827023) (lf 13960208464) (lf 1827023) (lf 1827023)) (node (lf 141304157634784) (lf 7674674294856513683506) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 4630683653) (lf 3408201) (lf 111063828348996) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 117658213859356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044949476249747652) (lf 1004403881100640264) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8389533805) (lf 111059801817096) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 138550008840236) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434513) (lf 1062972117538930708) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147507) (lf 9002920912068589207564) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161436819) (lf 9150287701274697891856) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 117655261069364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 891817742196850748) (lf 1761367) (lf 1761367)) (node (lf 139105067180221) (lf 8707908119275567382548) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478020867438799962124) (lf 900812289282998296) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 614467) (lf 136354475212896) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 15839518828) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 8707908135768241799218) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 114362497499206) (lf 4765048839)) (node (lf 57728185999399) (lf 774711498374479912) (lf 57728185999399) (lf 57728185999399)) (node (lf 129206509461643) (lf 1062954524547579912) (lf 129206509461643) (lf 129206509461643)) (node (lf 110620845065368920025317422) (lf 7231790286609372577804) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 774698310208405636) (lf 3383707) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369119578441187344) (lf 100063074762798) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1008921229322158224) (lf 860290894329774122) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 66528306077753) (lf 9002758786880050085908) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771907383428) (lf 954842291477315600) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475176) (lf 8265123229802647207990) (lf 136351858475176) (lf 136351858475176)) (node (lf 16846119123) (lf 1004413780731969604) (lf 16846119123) (lf 16846119123)) (node (lf 1007735) (lf 9002893904764476096550) (lf 1007735) (lf 1007735))) (node (node (lf 6936696433977169445004) (lf 12214255640) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 9298140907827865796680) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 7305541231908302716936) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 9002893914660080746552) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 134154378182736) (lf 79791760605864921497911300)) (node (lf 1044936279962468488) (lf 8264979106917989695528) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7315431437) (lf 909832137485139980) (lf 7315431437) (lf 7315431437)) (node (lf 8255332403) (lf 93467883945996) (lf 8255332403) (lf 8255332403))) (node (node (lf 927820697673220230) (lf 426019) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1089973376620322962) (lf 1008923970718318638) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 120410953392339) (lf 1004406082942500914) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302812360888) (lf 9002839851673342902292) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429905047) (lf 136349106503696) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 8265096210403906191418) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980385949) (lf 14966898758) (lf 16980385949) (lf 16980385949)) (node (lf 2023647) (lf 7674692304856976687146) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 1117002666804314136) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 9298140911126400680014) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 6936723444023752441864) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178801) (lf 127555697705016) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 127555966140476) (lf 1204359)) (node (lf 123156108116112) (lf 837755296490618908) (lf 123156108116112) (lf 123156108116112)) (node (lf 12101532530700077023240) (lf 1117015860944175200) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16846266603) (lf 7305793433487435923464) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033385995) (lf 3211631) (lf 5033385995) (lf 5033385995)) (node (lf 59926403964941) (lf 11543150636) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297806) (lf 882786897200971796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 112434676543674628493180980) (lf 7453367388276404027404) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1204243) (lf 702640708586242064) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1008916274136809524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531287650685190164) (lf 12819300408) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 70926889558125) (lf 111060607123476) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698127515) (lf 1008885488885170192) (lf 14698127515) (lf 14698127515)) (node (lf 103916332482716) (lf 123159530176596) (lf 103916332482716) (lf 103916332482716)) (node (lf 1585337444088922144) (lf 1062972121565462608) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3219847) (lf 103366038880306) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 114362363281476) (lf 13221568645)) (node (lf 127005875314855) (lf 136349911810076) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044949476249747592) (lf 882780300131205128) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 110016824881924623630630956) (lf 8707800026287440527368) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1946263557) (lf 3506553) (lf 1946263557) (lf 1946263557)) (node (lf 61026049777679) (lf 8265069181109560524844) (lf 61026049777679) (lf 61026049777679)) (node (lf 7584096337) (lf 1004403883113906214) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 9002947933666353479692) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 774698304234946576) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136309) (lf 113261912113206) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 12819333180) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 97867675353126) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386186389) (lf 11543085080) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 138555109113976) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1062977068226936936) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 7674692312553558081592) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 134153707094086) (lf 13355786375)) (node (lf 7046766601) (lf 11274666024) (lf 7046766601) (lf 7046766601)) (node (lf 1053955576127045770) (lf 1004384090159480844) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856946281) (lf 8559955859918876213260) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 1597475) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 13825065006) (lf 1466419) (lf 1466419)) (node (lf 123159329702032) (lf 1004410480452206634) (lf 123159329702032) (lf 123159329702032)) (node (lf 13872528070710259515448) (lf 6789203541226405904404) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 954848892909928580) (lf 100065222246416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064487979) (lf 116560715481146) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 1004418178778546244) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 9002947947960004640806) (lf 974943) (lf 974943))) (node (node (lf 778273) (lf 13422362648) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 1117002666804641864) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040927463) (lf 8707493781512778776584) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 8707755016679445807160) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92918464454791) (lf 3490145) (lf 129756465823826) (lf 92918464454791)) (node (lf 90068884532267570048622626) (lf 119858042454056) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1495254455284170764) (lf 12818939916) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16443662547) (lf 8707664920497642422284) (lf 16443662547) (lf 16443662547))) (node (node (lf 5435957261) (lf 13087752250) (lf 5435957261) (lf 5435957261)) (node (lf 33538661834773) (lf 12214255668) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410819158163) (lf 1004413779524010034) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153058410180968632) (lf 103364025614356) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 31337759285257) (lf 900799097828081680) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 113263120072776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266031145116) (lf 1004417079669555274) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 1827007) (lf 107763548586026) (lf 1827007) (lf 1827007))) (node (node (lf 1237135) (lf 116555749425176) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 1117005965339525198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 8707628889501600137224) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195187) (lf 9003074058645175894072) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597587) (lf 3293509) (lf 9003074060844199149628) (lf 1597587)) (node (lf 11611218053) (lf 85769423585308) (lf 11611218053) (lf 11611218053)) (node (lf 110514274869385) (lf 860268901815189512) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 107761266884616) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 12684992683) (lf 109962706092076) (lf 12684992683) (lf 12684992683)) (node (lf 5436465225) (lf 1004413777510744084) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576213) (lf 8707745985290935238668) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 79172353589264) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 963883575726948404) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 1062954527768805432) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020102025499227619388) (lf 8560226080294565445652) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698111115) (lf 774704900767711256) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 119861129461846) (lf 516155) (lf 516155)) (node (lf 15101206689) (lf 1062964968028889170) (lf 15101206689) (lf 15101206689)) (node (lf 3350935) (lf 8707746006181656166450) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3440975) (lf 115461874925636) (lf 1220741)) (node (lf 126455112851590) (lf 9150485866255372320796) (lf 126455112851590) (lf 126455112851590)) (node (lf 7181295691) (lf 1004413776705437704) (lf 7181295691) (lf 7181295691)) (node (lf 15906717868) (lf 127552476479496) (lf 15906717868) (lf 15906717868))) (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583686701) (lf 426030) (lf 7583686701) (lf 7583686701)) (node (lf 53331750363153) (lf 945847187588923430) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 134149814779916) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801155093) (lf 8264916043329066860560) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638497305) (lf 12214730806) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108007568553951382) (lf 1062972120223285308) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549869) (lf 8560118003799113007142) (lf 16980549869) (lf 16980549869))) (node (node (lf 88521223348365) (lf 136347495284760) (lf 88521223348365) (lf 88521223348365)) (node (lf 6778593349) (lf 954873079682203720) (lf 6778593349) (lf 6778593349)) (node (lf 7852597349) (lf 1099008059235991647) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 9002857885863061717048) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 127556905664586) (lf 13355901063)) (node (lf 15637749927) (lf 92366493302824) (lf 15637749927) (lf 15637749927)) (node (lf 7315529803) (lf 860288693293219852) (lf 7315529803) (lf 7315529803)) (node (lf 8657969261) (lf 6936723446222775697420) (lf 8657969261) (lf 8657969261))) (node (node (lf 5301723147) (lf 954870333050617872) (lf 5301723147) (lf 5301723147)) (node (lf 102816619585683) (lf 15033172014) (lf 102816619585683) (lf 102816619585683)) (node (lf 47834460741651) (lf 12819185706) (lf 47834460741651) (lf 47834460741651)) (node (lf 136905775554793) (lf 9002812830075578630164) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910023) (lf 837748703044780048) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665770) (lf 12483166266) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101288661) (lf 1044942872669577284) (lf 15101288661) (lf 15101288661)) (node (lf 2105583) (lf 134151559610406) (lf 2105583) (lf 2105583))) (node (node (lf 778267) (lf 14630469656) (lf 778267) (lf 778267)) (node (lf 98531217821735768159698950) (lf 8265096221399022469198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 7231790284410349322248) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 9002920936257845018680) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110510650499205) (lf 3195235) (lf 134155988795496) (lf 110510650499205)) (node (lf 129205167038635) (lf 138549740404776) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929432590) (lf 1044912086343999500) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 7453313345080875483148) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697059469) (lf 14228676692) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325524332597) (lf 12482723892) (lf 64325524332597) (lf 64325524332597)) (node (lf 8929206034056162730178) (lf 14966734898) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980599027) (lf 7305793440084505690132) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428896601853558792) (lf 927820695592353808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860085) (lf 123158724870216) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 14966931530) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 8707800044979138199594) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 6346436651858344083484) (lf 1826959) (lf 1826959)) (node (lf 44535120453701) (lf 8265123246295321624660) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608430249) (lf 6936804508817045258248) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359031) (lf 8560172059089269456956) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p38407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdda1b8c3a506e10dbe1d2836e8a0f0ee42834501877214021fcc3b507f1150e2c685428a8316342a0453f8b1a14fa193c3a7064d0cae1d3832a87f70ed41fd43f7876a0fda1f9c3b507e50fd61da83f488af0edc22b4459876e1162282c3b90a0914ee2c6853a8a7b163429e455d8b161572852c3b7214946561da9194a2e30ee48b850d38b1a434a86fc3a721bd430601e90c0a17f010485f51ab82fa46a643987bf91661efa8d3c12502ad1f463e881e2a34b00bc1e14149829244d41e1485f90f2217a400c8b31001468e0ca81cea34308ec8cfc00d044d467634a83c3103e22a2767c1191eb13b1e7638ecea3371edc45451998bca1774377519780aa018421a519580c2179c1fd5193a21e46021e1c3ab078542560ce9094a3230b1c164896ca31f14242818f4b9e96143c2858f049e973c94288903e8a070ee42814ec99e9a14447654ec79d8e3b242888f4a9d8f143c2858ec6a08314442879040a31b1e148c0918b8412462643d81ad0f9b205c3e65187831e1bf426d8548a30b1c141b8459b8b02166a8c1c873116322cc45851818b0208242cb433b867626b419e8a6a86770d1419d89cea2ff2e645d184db175145a62ee86049d5f118c2378eae9eb30eac0178147226a0f0a281c6830a052d065a089e49e9f45a451b43e78b1a1b141f385409d9f3b3c7ac850d1e9d45f66598da30a1a35a2281c12f0a0545ee21a843909020fea8bcc3b70c4a16ea8b4d169155945de01d82ad04490dce1d283728fd720543f54b4194fa0ce45a0517580860f328b9c1250a09090602a8240a2e3162c2c684fea2df17942f0877885b7087416d516d8a1a387a8b5c2c515c545a61c08b60a2cf0ee40928502a2cb1c141b951638772140a8b0c5cd009617e4038915f911e1ea643687a88cdb16ec30a8746847b177411e43138ba619b418985ad04661e7c4434375874a0dd28aec3a50e0a0dd2144c62501560a228adc56f09ad45663be868d0e3d455e10880c7022139ce7398e6905263a52739c29b051e39ca7bac2991ee945562e085f884eb086c0488274a2a710e421a848707f545468a89043081240928a8c40f0806414a8a7ce8302ee39528a6c40f0b820f0a8a5c25b0656090a8a4c0f701f237228a3d0ad228e2bdc19e8b10a28f42b44e05145807e053a8a1c7650eb61bd28a0c3a50cea19e41bb513f874a19d433c8370a27b086c04c827aa2770aa489b481f90da207a89cc043044d1ede43687b6a26f00ec114513590421ee640a87b8a267010c11251318b5e16c4388512f828606b224bc589099203a424b512d8b021e1c2608598a257416c3c48778a2531b8c37587788feb026413c411591761fd2087c11503d2043a893c03f044d44961618944a24703a408651218b761a6c31d511f825e141a18bc3a1062d44763d1881aa237008485982e30655446681b846f1d61445e01d8224a22b028422a47ed919e1fb2889c1eb03fa0432888c5810b3206ac887c871221b230c3e3505b8e021bfc2dd40d58c3a1952068c0d1001e0352754c0a108ad3a66754903b1d3240aa754cea908ca118c75a4ea9a0b611bc7544e378c42114c38385ba9c5b386c71b84631c59442e0c6854a9d33119c2318e98a213028422c4dd19c3638dc2378dd0a20f186431f487790f221da882c03921860082881c6fd031e0d82880c58b074a1c3c3bc50ff80820f2a87ec5fb0dd943ee341812f05d543e633985bb0d761a9a87bc2fb0a2204640a450f58baa013c1ee50f3814e16cc2d7828b033200823d1c8bd0f4543c601c814e8def132c2d146f38dee1d7437947bb90b2233c3dd50ef8f262062876c7450c8543ae2328fda844300d411050e988de3fc244ac8ab1129439e2378e82a1cb0acc7b350e38e321a5a870c65d0bed1e663cc88a70d2d437e364816f065543762058feea1b703cc70350d9802a003c04350d7802a003c0828086a1ab143c08d8148a1a71b240b7853ea1a308240f185970f9e233c43747b591321ed2867c6df0dca1de2866c03d079505660b186b303021b6c0a9c7c110f222da046c1590022054a045c08d001a022a2d1c5890b4543261db90c8a197430c0a750c98c4a02ac22b50c78e1a0dc2861c121023e0802002c5cf000a17e43ecd0c30fb11f862c784968f3f1e7c3f0482b8fbe208e436882a8f271e4c4114005800a00042e78230a18b208c861c8bb111142fe1d990be8fc722ec3f1484d8f322132445c5cd07b51e5e3cb888a904b1e5c41247db917a1f6a860c3b3084e0f2a85fc52b079942f63ed88bd0fc942ee3c186d6a17322ec3ec47e791561f9a85bc8750f5f227c3d750b582d205b401050b382d6059c01050b182460baa857c07700fa0082856d0ad06860cdc4e750ad96820cd44f24f75853a0a447ba50ab86f62d5a854c6630cc23fd2853c67905d542960c9819708b1428e3b0875f076a0edc24d50a1a1423f742378fc2a143119c2328fcca13f11bc7fc4f8fa13e42847c782f91fd1428617f82f11f4d427e7ca8fb705ea405284ec0190b66090a84dc401081e38a284ccffd081a102c70950978b620b8412150958ec61d6c13e8374a127242c46e82c511d9424609180210b720bb2846c6610cc64072845d08b211a423e5e884b912ed423625884b5093e25f2845c4b3096e128c5dd508980b201741005087807a0f32842c03902ad) (ReplayFast.packedGroup 6 0x13042578bf2a53326642558980a4db05949365295893a15bc946821101d24a540418112a52f186c1435295a52a305c2598bd2a52b12dc2588bd6a44f0e4c91352938dfa4782948c4a117ed4a369468999096e266a947c19522c94a3625c84bb182d4a2e33c86a6a5130fe424d528789de14fa3e3c7c70f7e05e2942c04904654a0e09c820503594a0610484b7241949fe37c87209197232c0d95263a4c606b293ec033010d49ee0b38326a4f3210443a5277841a49c293ac12305cd49ce0b78540a4e346bc937d1250e3d476e3c091daa4db1adc18b5259897e4962903c017029d46e68dc81a8907f481c41f526b8f9e2112934c8bd0b75499e0cd8200a4cb1f340d752638f96203a930c7cd0e3d032e01c80caa4bf0e7c404879d06c2056c16b832aa4bb1e5c43e525b89de434a0c3c79b0fd104de09b8186a4b30cd490252578bf21e5c40d525580ca08ac2f5826ea4a701e401052518e1a09fc1ba521b874a486a927c03321fa0082926d01b1dee14447fe524ba24a46ba924c1f102251bde10a878b0ded491e2f183f8a353082409d91a9230149160918154a48708543c585a2a48316d4353523384fa48ca91fc035045148f609d81aaa477218c4385239a27e1a9a91bc1e90b4548d642c886f0b3548ce16f8020a46306440c990aea45f06440c98020a45b0f3c24d522b84560cb2914c8631079489e0ca915ca44b166c8d4d1a90305488e12f9126a4431b043bc521f887a4876326847ca4371c241b992198cfa1de290bc03f04514856311828aa4271c341ba52118ce61a9a907c7af10ea1652906c7810b35482e0c586fb06c5482630d8284a40f21742995205841e01ac901c59b235206028a5c787229644b2900c32d228d47fe01e83c8a3fb1bf421e854aa3f701f4062810ea3f342cc19651f78106043a8fac0e308fd47ce387855c830f061c0d651f1818a02fc01051ef8aba13bc2be51ed8d6e47ae0b28532a38b19248e251e980220baa8f3c0390199478e38491e2a3cb039c08951e383320b941bb51cf8c5e1dfc0c686f9087a1c848e7854a91971f243df817c8fa344343e847cd8f9a232a8f0c18f0a95477e1f185baa3bb08fc19751dba296166a8ecc5dd047d475e10985a2a3ab179c1fc51d383e204328e8c6f90a95473e41988c8a39b04ec0d651cb8eda15028e4c2090b35471e43b859aa38b036c23e51c38142034a8e0c1af221e166a8dfc64907a211fa8dec791103146ee01a8226a37344343de51b7899646d610a85a2882f0f4420b519d839a043a8c3c4db0a9109062ee8240a2f70aa488b5161909a20728a6c6f90a91452e3909125912e21c288dc81f0fa544463f587d4a217220443750fd80a2014c10050f78f361f4a868c5db0c0938de0f188849683171c8ce45ad910e16b246ac3e10a81234e37c888a91a31e048d748cf825e1a0c17648cd815e043a461c3b722f523068a5823e917b0e9c88d48bb8b024342189c219062522ce20491609157082488845978f0a165a453c583230d227e014914c86770cec5a0489d859a44923fac6130fe9222e2c1910a90f30eb4445486d876e38da434c02f21ed205e35d90fc84ef086c13b427b843609ea13cc21b04f111261d7844887af0eb41eb43dd875a0f7218cc3a1063108ce10c823284630864118422f843208ba18ac3a106290d7e1cf835e85730e8c15c42dd843a0b72274c3b109d10f661d683d887b70eb41ed43df875a0f7a272c3b109c913b61d884ec89cf0ec427345478b06151a2a5c5830a9511f62c3847c8f9f205c3e74811902e2042402c81710091f0e40b87c283c721e40f1485790f2215a3e5c8790f95210e43c8842906721e4434481590f220ca3e0c8790f81002e40a800a8f5720543d547fb902a1fea3cdc86d0f35226644f889c9083227c42048539166214a3fec8b30ff92176459885c906322cc418489791862302431c8c310c5214646188509073230c41c480b9186202a440c8cf11011e76467879c90c3233c4304859919e216241dc8cf1075202646788088fff233c3ff48879132229a403c899100d20d64558834902722ac40947f391561fca327c8bd0c9d211e45e88468fe322f43f847d791761f5a3c8c8bb0f21212645d88488eb323443ac488591aa1d62441c8d30eb1220646687588c9f225c32745ad910616b243fc8810b5921f643f85ac8faf21f42d647d5910e16b23e9c8850b59078e3ea81e28f9f1f5c0f147c78fa6078a3cec7cf03c5002e3ce800a8f371e6c00547958f2a002a3c8c7910015166610485810b3221c446187c7031606b446086fb0e3e21bc8d9c8cf10120bec1b051b18082149c1e6435d873e0d721b0c39f06c10d8e1cf83628a93160c2a445318b0a14c2299c5850a6511fe2c3847e89d70ec427551af8b02165a2c9c5810b2516562c08594844309741105185874a4612843c3b3210d45d61d99174a2cb0e948b25173877245ca896c20f225944f6309913ca22b0edc88a511f8d06447a884c3b72211440e1cf91029d530edc75450f5875a43d287fc3b321fd43361d990cca18f0e94863449b8b1e126a8d6c3b7210d0f2e1d983ca87930ecc1e443cd87660f321e3c3b3078d116e1db845a88ab0edc22a4453876e114a24ac58f0929124e2c784928933163c24c4329874e0ca2196c3a706590cbe1d3832e89ff0ee427f4377874a)) (q (ReplayFast.packedGroup 6 0x91412d82731a16351461a804b08120a1444787a90452008c01f807102ee3252142d32f1a8a4b7c61a84090b9a096c6858245189617e42fb86cf0cba24dc6b04273a65e4b7c49a827319ca096c1428c1f0451326e19e8a9a983f00a499792df126a339412d8245007e00ec60f8c9b01e631549a08c6c993701bc03a804b02ee326a60fcd1118be012c9a34285a5be30b411492df050a309401f803b183e306c99f829118520bcc54b4c3b8ec60e9c3b886ef228d24d6200840f187509ce1398023045109ce3d58891050a4b7c9978ce5048a096c13989351ae2332e39f8642926b1eac448893492870e9c8a34935874e24d449cc6cd228d24d66728245074e45542e482430d13003411442738f5620841e187630ee21bbc89b889107560e940fe81eb0216250c6928c2d1a22332c62f85cd25ee086c14880f30d1224e449a82730fa9250e0fe81eb02164ca4237846525ce36246ba8c3b19b21b3c14880f31285362697b86cf220e3622973cdbd25ce35ca994cc6d190a4b9e36792f69ae3347c68885cd266533961d3823b001a0892142c3a5074e0a14994828298974d6c6ae85c51b6e4cb46258ce51a030a8c9044c4ba6b635742e28db70b8e36ec9978d7125be312c20183a51a3a4cfc6808b011a7a0aac973535ba5be4cbc1d385bd0b8216fc6a28d61186a10248d08937a5be4cbc12d8d0b26b64d749048cd303fa07ac98582292676319c085803f052224dc1798c94a6bb0aac1518d2919a64cec580c2f116014d6e96f8c3526b603cc1568c66a5bf097496f535b844230d4079930b18cd4d662d7863aa6af1a8c9aac5b50c754d4e0b192af26a3054c0be534f858a2b629a6c6191d514d2e39f86a2a5cb153427f4a61a5ca2982767c5111d9d4d263678b10a68f03cc0374b01874a0d5c21a8b008f5b16d435240bb81e61e443d680baa68b00349a1c01702a94d06025817700e14cfe1d283a705d20b9c2d8933d802e090a99dc3a5074e359c9868cf0a673027c14553339a2210048704d838c4a02ac14548798b9a0eb43c987d710f2184c308847908ae360a92ed25d0bf14cc630887d6a65b096c97151c784b6449a889c5af08ad200e8e3880284c333043b183a70ee2098402183cb22264cc4213932d25c61bd419d8d16a65b33048899333265a311299bc3a5074e4c32996c26122ea010c1e591132662109c8d893370a4a3294025824507fa0e9c6d28db10b9a4ce42df8891265a17e299cc027048a0e9c3d5807102ee0d3468b53378ec61dc412d86f4a66b2134414533399824cbc6b55331a65e0e9c998823d086d4cc699783a7086e098c30091471a25444e130804322260f2a996c34d2659444e2148d8e84c345d424e81fd0eea4cbc24c876303d6098401b803d078a444c2d1908a84c309841e5532f874e4c9e2f380610485098624e932703f20e9c3b885250a3214fc8ca82612533097c11e4261893a1d8c0f585a3264e1dc4376843725be020c1309299265b345c6d886cf1b494cae1d3845308aa4ca62d7801504854c9e3ba81fd074e12641f183e504854c960439323802a0332990c48121910f5e2e683d6a63f1534884531d80ae0fe298dc04b0f354c6633b86a2a62f14948435315874a0e9c097868305dd4c4e30c863aa62300dc1e5530f912a18da97ec3a525f948261d29208a61b19e4174530b855a44da984c52903920232983c01b02a94c160e49084a6071cfc3545301839e4bfe0d38a18a5fb027c14152fb8812173402583dca5f31d8c3b886f4a5ef10042e69154a5eb176c1fc44e98ce2047427452f38a464bc60928154a5df1d8c3b886f0a5db0e941d382e70022089a975c03708560f2a974c03707994b9e3a08398a5cb299419c89c0a5c70e9c1a552e18ec61dc437652df874e015411d52dd873e1bec44052db96060dfc5a952198d024862969c6fb0e414b4635986d28a8b4b44512854516ba15ac96952d989921d7c2d152d7a3061b722a2c54515fd4b560f7855ca43b038c90e51df8fc2126422591de8a8b151425b8b5e8a8b4b44512838916c61cfc29485250a8a069c7958b5b88de3c122a2d2d1144a0e245b1856516b615144e952d396c60e2457f45458b2228942a2818d0af21a8457f8b6102721e1445552d18d0e15b42b8856716ba2d8c5ad87810df24b44101821125a94b462b88b630ace2d6c37c856d16ba1e0429483790d0e274c10692d1153a4b4c96ac95d09724b52969c6f90f02031c0e781f125a64b569068871112e1c6c3178b5ea5a712748ab52d1870e2bfa967c7890d421bc2938c78124e14b363c686f0a597083403584bf24494b2607280e700414b1e0588189035d4b160c586fb06c14b0e1c8915ca5831b1c19752bf8f1a13442d152bd82c61acc2985125a24a1c9295dc87310ea22c444c86db0eaa1992402c59b0632201443d52b9a16a1502882c09f22094ade04f80d2a55b0cf49564319867a058435a8318a56b05bc2a152b38df2476a958c20d03014abe35986d6a55b058494e52ab8322073a954d0190cba405a953c12d02520802952c4f70af14a8e8308ebd08ca4112950c4ef0a754a7e24d84cca53b1e14901c20d24052dce37d86f916e54a6e006801501a54a561d2819504014a460ca8374982f15bc94a8c172522128c5f95291896e305e2b79291182d4a6694c8c17133612b45fb5299a532) (q (ReplayFast.packedGroup 6 0x15ca435c04f0baa0f6a432c66922224352408c20d0f0a1a568d7866fa3061b6a026c66b0f72171c1d582fb10d2046434b8695040a063433782dd05b615241c1816110ca21ac40088110f9e0c64026920aa64b058c1068781261f46ac8d752ed8b1a163c97647998f322072976c057083e0fd2973c73f0b12162c2948572a5bf10a498852b58b620baa94cc2ab045147562c6858b0b1e1154229801b0b6a141a8e9c58b0b1e02ac312845aa3431d0c2bb519b8cf20bb2070c58b0b1e115400783cc81bf037c0708790a23f16342c58d74a23b0cbc1a65111a3361a5a871c32d05d1427615982309b1316342c58d889b7b048c8a24dbb8a1214442868c8718ea36de33b91709b43073c2ba4d89824a14026bac3b9223d35ce1558222983717dc60d806e9ae30aac90b4d418b16163c697c61908a5349602b83f49a3f1e043924d118e1e06841ba4d038706274a337c66f0df60b7267ac6d7230646ba676c06123a933a62c0868b0b2e339e8c186d699cb095c8704cdb83ca474a66cc04f046133262ed83f699634cd42724cad8c3618fa655c61908ad32463128458991f15cc2be81970ab922a62e6840900960f6a3dbc303183e069c45487b721a9322e2e79284990b1f6c3ca4c818c1e43da63ec0a901560dd2639c6c9256931be00a845698bf0fcc1fd80570871316e13e819d06dd316611882d318ab1fcc3ee4c518036034a627c11d189d2c062ed8b00989f19c42754c4b830e44f261dc00905b909de159827698370b141184abd84720e941ab82b315791fee16e87fb0fa92c0624083f2809b086404a804d00152bd6210860292b3312c98a823904320e941d3895f266e256417382e925da006c33385b505162bd45808cb1190a368467483ab227614343088d410566306c692826704d231446278dba98370bf455f4af5874a0e9c17382e90b6a006c1458959266e257c11c8af5183630ec89d8c5518b130ee4af933712b20e9c1d282e90b6a0b9c00d828b15ea306c314876b0ec61d1c62d8c3b199d316e11c8c5585660c0455f4c1b8c5208e43b5876318aa322c89d874719220bfc5644af5874a0e9c17382e90b6a006c14592ed12b218a499b895f04721dac3b18c1b18aa323c645913b04d21d1c6488cab0e320acc32e8af498370e941d382e705d216d400d828b0cce4bb44ac8629266e312c11c876b0ec6306c6338cd322761d1c62f8d2895931c641598ac89837144460d913b18b5317e15983030e322b2260dc3ab0472086462f8c5904ce09a43088c1b189e31f262dc511075618a411c82190ed61d8c3a38c3b1a12333c13382690c2230c469e8c4f913e173c88d4c3b86061c645894959a66e30ec4af8c5b18de32b46408511189e347c180895898db0a8497e495984720e941d382e90b6a25646368ce6989f0eac11c83a5074e0ba497685b5048a099c1348959189e36dc6648ce698df0eac4af9315047234049858c7318b2142c6378c5f25da09141338269183631f4664c049113e173c1598819217208c2660c2ab19431d141cc4c6f98aa0c046808c59047231b61598abe9897312c2e385c318b7319c9858d6098970e941d38b010b8a4c3461dcc85261636f2614c03126493096008801b0199307e287866921c52c0616b933a92bf0e941d3927485a30acc1684959874a4ce24a1c4810846134249cc4110b9a012c2fb806f095e0f6a49bc5cd0cb610142fb493580de457c2fb402d805a00a40128c66805b30d40168c1a91b30af457048798b9a17da220c2c5137910fe33b9162847333041d3929904710f762da828a84c300a41e1911d00dd08e61308cc10472307c12d8d16850b184c888913c84730e9c11c91a084e70964014882110361eac3cb8071067a455211cd32f25be3694142893504e64cfc11c8c2908820f7460d82a9054210fa220c2a3055610fe6128b0118610f762378c4e847309cc99f932f25be3694142893503fa07ac11c8cf5087e35cc32e83dd021631b4079844087bb0aa415083dc88830e941d3895512be0b644ac443f85460aac1eeccd9160234ba11cc273267e091499792df1b4a0a1449a8937189607f40f585cd04720f740858c5b088203cc46c43dd851a0e9415682a90542340c6768cc90cba18442fb8b0f16be22341bf930e84730a140148c4b265e4b7c6d28935048a09cc49c83c30a12012c2e683ab126e087422082ad054230ec11c80f100de1e843d5843f11221a9c366915484730874014932f126a091449c83c30a12012c2e6933f0756250c36692f7116622240bb879307b60f7423c852f087e1aa411c8879011e006c3c8815522c604746504879874e42740fc81f3004203340e4856909fe04c211cc3a7213a1dac3ba8015047203342dd85692656189a21fc5cd0f260f6c23c83a70b62199c2da82430fae3aa400a843f10f2336a220c029265e24d449c83c319ca110249cc5cd074e206c3cb8d1088830e9c28489390096173401483ab074e4bdc459888902ee1e4c62a83db02aa11e408b801b002e1e4412184410b5e115c6374c3b866230ea672c5cd265e24d41d38ce51a2324e48aa4ce5809600a444787a9268d0a161398da525be4cbc6a28c350096102412c8c1f050a4cfc4478cf10f5233946338025268d339615482a11a522c046694c1f874e468249bc3a7001a087c11d42739b4a312c96f932f19ca) (ReplayFast.packedGroup 6 0x236646c896c85770aec57042c7858e464449954318b3621cca15c7bf100222c4a1553cd804e4f32a15c31702fa0bec36b503b8cba40ea78fd42b1e3d50be84d8e22a85b41ac32e906ca857198c3308f2e9e3f3c8432e8f1ea85308442668112a84f04fc3478306a84b085426654238ebe1db437a54218efa1a3436b4e378d6a058471b541f8f0a5076106859aa837131c089541982ce0bb2a0bc56b011943d685e823090471f7c41190f498ab08c462a82cea82b15ac2664ab58c5e2ad2a09c4870ca95046243806107ed3a167e5846f1d09503e83f8f2905f63ea2a06c1cb0119502e09c9409a356166a529ca5305862a52a03c1f7021540a6204840f2051457e8af806ea80b1b3c84054038dfa442a465c2051195500654a82c512754ffe0e680d0a7fb4a9c28353fb8ebe1db4376466f8cde166a9fcca97068626da507c13f141d4fde35a86daa7eb109402b8cc8858f0b1c53d44ad895a2ae29f9c93b059a294a9f8d1830b354fbe1b98127215d4fae3c193eaa7db121c26653eb8d6a226e33286db1162226a9f4c875113219929f3cbb3161e0d0c4f153e5976a2ecc3468b0ea7c74f7c5d953e19622252c2f7808316054f7e15f8ae2a7bb2a5c9edca9d06fe2aba746ce8d08c63a2274ace9520014f6604f80cea7af38c42328dd6a7ab07940f8810aa0cf413483384651d854f4e2418654a7a3049c1754e959d2a119480553cf8052103c9e6c04924164d9c03753cb8422073a9e4c4831d514f1e02b83f6a78b19ac08c82dca78704ac17553818422042a7bfc1192701306e02488191042206c85c87ab0f2e306a63ec76718fa0a1c1b84f6f9ede0a6c1478f7e9edf404c1498f6e90cb143c4325225841a489245ec5b91179307e1818c1e99d31df467447b78b861eda672c5bd19c949de3c09276a40b12fc902459986fe16629ddc5d7274d4dfe2e0937e926f16f449b521f81c6487a8fec18f23f946fe25491be8b2f16042cb4297852e4eea715c16b1c55322e1288c8aa58b0e0c96253c18412483244fc3ab113d1fd610d87f4a75f00d49d740e1826603829dfc1e503e204429dec39d032a0dda9ddc0910c2209e29dcc54d08b14ede0758494a76b1b2493953b38bae17643bc43178d6a0c5a940c59b24f211fa892c7870c5e449494053b18036004408381c501994ebe1358224a75b017c1fa53aba75610342039024a75738a41ff8e1ea753187422d53a78c2a16ea9d2c5df07ed41463ba876d0b1a05b42a0902380b6080271ac4b1096a12cc4cb4e2b846a0cb2713ce2701f203dc6e94e279c6603cc7584e1b8422039c1004e179c2e386c71a84091c55386e70b8e271c3610147104e17a046385a045c2670115408e71a90231c55385e7138e16a04738d420890229c5738ac81c4e35881a38d2813c5cf046138d6207840320a138ae2088407204d389e7158e350802389a715c40b07fe38aa9d1c26b23754e8690c82eca73f163c0748200a73b0ed42f3905a949316042c28c08935326a409f8a48a7334e649cd8b070272276a9cdc143027627029ccc9a3143204fc51653978c4a02ac2b48458a72b19442dd53938ece1f829c8c0db095e192423f538f8152155422c538d8f121bb2933c58b24cd4e2e453923b0b294e2610481ac835f08240d753878f0a4aba9c2cd8b23a633aa9c1c25b1ae54e0633582daa46b1e14106923525794dfe20091a4899f368426742a7854e033a267c5eb099e4d7a9bad1151afd133e9ba84ce927313346c944cfa68e0f3c2f584351ab64cfc99885c1005e0f0c40d879710421eac40c8793005e4cfc2e093471892095c26789391b254df633c86a490b34abc42c88aca6f7096c113537984ce02229bbc50d1b394cfe9b9933f1ab614446da533fa6ee142499f5377a6e614346ad5375a6de33129a0c02726814dce2849174a6e30c049a4536f84ba46ea9b6c25b22710c6601783c31032045408c82db06323d629b5c6a107391ece3d187b2a6d307242ba5367a1721e829b2c5b50c814d8e04f8286a6c31eac416535f99520386070930b01c207242c4858b0aea0384294876103921da42c4858b22761d1c2bc53318802356a997cc25228903860708c7a9a83086c2de9330850b0bac1bb40e1850a35040708ca8a5cf091489c4db78a3636da070cdaf050a03849974d778b9e17349a340e18a4e03826a4c2b318b132f600d814e90ff048c0a74285a6be36bc6548285051a485a142cca9236236a497385bf1b1202bc3b481ff03ea35dc6a78d571a920ebc334803f1ae234b490b82a3015a0dd466b821b0c260a1443f83570fce33cc3fa812321220b9c1598227046a32f26bbc0af03fe16240f6858f08d611946bb84d3099a00fc0858083044d4b9e654935f1b5e4d849738d8aa6c311948d892e71ad14d7e654936108ce00fc1e6935ea6c332a4293846726bf11bc6a7535d834a1c4c2bb520b8b9e01241288230a343072c2c4858b0a524682139c40f04e5362628e8d889b4316242c58525241636829adcdb50d9e346a935d26b08f935262c6858f0b9e173465e91951a91133e02584010b8216242c784cf01e209829a3c58d0b1e33148ca8d6ea67f36dc6ce533b8c3618f299cc6792667048c176532f88de356a996c2a3242d4cae13391baa653162c2c791149b434c5c2c481ed03ea162c85f8da0a4171d0c2b951118e26)))) (q (q (ReplayFast.packedGroup 6 0x51b61f3946ca2e745cc5568aa310be2a92a83c8630eb1217e3c193f9152e04fc34792af26a622dc106820510be2aa450692bd09b6158c55352c58bae1812931d2c50706062c9315173aa0e2aa455186a7152e5434046856322e6434aa86d431155954262eb8602aa0f05bc5568aa3096e541c86f82d72a11542e36c874f0cba1c6a336c75f0eea1dcc3b3916f11d619b45575509841a1e1c2cd88730ffa4fe454b8305827e1a3c182550794a62a8c5568a97027e1a3c54b8331041a1e1c3b6859b10e61ff418282d72a0b096c197550395462ab49fc86a7011a53fc54b55018e8e462630a863e9533083454c91ab230207648c453958ca64e52a7fc68f1ddd53f63af876d0c021bb2a7dc77d0d161b5a776cf051e1a100c6f24eeb9dda197477554f987122832a7bcf2b0cba3ca2a7ac65d208953ce2f783bd1e0d396e0a180b31cb553c67f890e7a1ce3f22a77c13f0d1e52a2a76c1390db9502e0b0820d066a502aa75c55d154d4fde29f853b02da0fda9e6c3b9076a14ea64dcc9b155920160b092b1100a4f349fb54e987721a0c2dd51cb83ce472aa73c75f0eda539630086f4a4ab2014956925527ed538e0dd80d2a9c319dc29f54df80620222a6ed0d3069546ae106813b23564602a6dc163246a4abc287940896b71bf40c78548936b0fec21a499f941626d44dc8143133d1d2e16b86848dbb3cac5ad8e548db31b743a586d8a9b313c429d54c5a98a2b92a6bc00d048553561c394d38d1a1e14a694ce78f0a1a3c67354d38b26534643988711162225c36b874f22b152662a094990a75533e051828697872f6c5e1868f1635533683590370802413a914d1fd2452487aa65c55d03de150aa64c13f0276284241fc20d02c2528a0b2c0e302ca20faa63c7cd03595316571868b15b1530e3488b1090af0ef409f86912982145c42b88c8a9831a44392431386260ae2a41c0b9290520fe1e886b7107d49de1de813f0d2249dc0be4b3b8f022ceaa5fd363297b0a1c051810aa9771b3c8354fd19fca3f442008fc499cf339c2c954b9810610e2a5bc77d041a49c43a78cf4a96b083459554b3919e14b2a58c3bd08ed52be0b1817aa95b04fc1de817f24ef145c42887bc99d30834674868b0e9e49daa55c7850d1a1b5c3a7871aa9534d4436b54a7817204e4a53525f8df6497aa53c63503621f34392524b8272492aa52c7850b350d7e00d801701dd0c56439886f1002202418a82b306bd483e90780faa94746ac2ca549382720d0c3c2949328114fce0b7832ea78304e41c493c110e621c43df910d02f607649c4524b87124fca595d24b1a3d291e0b28530943f12f49f54a0f948e283c50f4a47827204ec5954a0f827e291a505ca99141e282a54cc13902762a629e6d3cd2811462e8c5859a927b1304255893ca6c3012c97d936100dd4fae2f793eaa94304e40be5481897a5202411c82319b14ac60b08783255a4ac433187c1116e4fdaa4fc4bd2935527609c89a8a91315045d1483f907e11fa789c4db0a613c2e108939e902b058ca4487bb030112a60c18f0b08023c4a20bc4a90f0617bc3328815082d526e10693e8a8032364a00549982d21412a3ecf051e1a1004794543fa87e51f2a4bc3cf2769525625e8a9ea913058ca44549383b222aaa48c1ef065d523e0b083168f4701bc3cac7a30f2952363c28804a91705848dcc139237152261e886b30a6520161068804a90f1e1c2cd54858f0e164a8dcc205237205f244dc783113545462d68696a137454484d543f857e51c4a1f8adea90704e40d854818bde4fa2a3fc9e328fb0afc4de547b8096457c43c5479a18605c2a3bc4a917192cee901815b02c2058c2a08b3aa87f0834322943f27d151d626491b4a8e71ad419e86daa8e30afca2085ef15c550fe25e943ea7d31e1c9f4859aa8df38fc32e8e40a8db4ed41f08654a5b3085496c546b82560802850c787240539fe8508e871cf6118c73f53d7a7ae51a62318e2ea8cf413c201903687bf17541ef54658a0a14fa0a9c7850302054c36b546382de0cb2a30c7bf02fd517e00b8086902b2054450545d91b2517285bc20f0b3642dc07d4cd98baa3362a2ed4011555516e0f38540a8b33f1470284031fa1515e8328ec108ca4122a2ad07d1d7611bc8215425821650940875453877a4112932c18d24ca49faa28ce41208a100c82a4a538576294c555544f8daa06c60d881d103651b56346877f0f921f2c45888c922b21c943a786d483a712742d141838dba22dc3e0817f8306074c0bf52d7a5ae166aa26c1d903594fce9e0910f03651b5632e86d4858f0b1c9f98aaa8b331e042cc5419a8320ca2a25c2cb12c92d4629f919495fb0664857494995fa246c19e834312912bf64ad8b11066a24824e8c9d116222bf419e89cc93a32d441a1833713a12d465a8833513f951269f382bf27be26f41a18abea88f42a47f3865d1fc937b6a238e09049637b2a23c25704923cfaa22c0a1019d510e467832e940f299c4d78139140d51065c0943f857e2b5215dc2bb057e0b2452b543d975a12845c7543b83420ddaa1cc63517b10aee15d8a7aa86f018411f5435971e129c5d648d9a86a2362163c2c7286b0afc1658944a867173c90589978fb217da4bfc97f0942265aa18c68f027e3cb284dce3f2136387a8c8c20d232149660b09258a3231ad40b087852861) (q (ReplayFast.packedGroup 6 0x19b60468ee882e71df40b94097812e26da0b9c2092a1d025ea00875f012e08540b9856d0b4628342b5855f09922abc5508a970712473c5534173812e05cc2b7875f2802025c8db8a9f078e2a8c506808d032304ec1de8f0482e718f45578aa30ebe500404b91b718962a7a09ec53b0a3e10d204bc66d02e615c454b8a53032205cc04b833129ce2abc554820d096e1e1c2cd886f10761d7c322876d066a23ac54d8e2b027a194c32885bb0d3a18bc37785eb293504f654a8a9f0eda2a849d280e3237e49cc5524097952e18f45578173155212dc0c8875f0c8a1db44758097027a194c32885bb0d3a18bca4d88e78bd61bb209eca9f152a2aa4106866d096e1e1c2cd886f10765004322876d1542038c8fa91bf079e2a942a093b503ee2cec0329428812f23a447388eb152a05cc554820d14a612dc3c3859b10de16041228191280203c432283fd01061804a7394fd069251bc34e8a9b02c2502409a813d012e4e545504097874620ec07191f5243a1e7402580970f4505ce0b98a9698970f1c3179452857316dc32a417395462aa41068a530cda12dc3c3859b10de21cc42987bf280208442c081910ebe19143b6813f189631f41988335152a2a6c0b9817b00ca0ae42f5860129362a7c3148d1f07262a7476f80e9039a042a76fca9507462a8407185690f3a063c5534d1f8ece1d7c3a38687077a145a15cc2110dde44dc90b93d50e86073a0b9c33114a61db4554820d0cda12dc3c3859b10de1fb44398831032219140f0815b02c605cc195832d154a08aca7382b9153e09c491388cf18e60f3c20ac3bd082931f66258aa3027e2aa41068a530cda12dc3c3859b10e6214c3df81910ece1d7c0be816115360d24a738a9f23120f1c1de85171dc61a1c0e5874698972a8c09f8aa9041a19b425b87870b3621c444b887310a61efc437940104221d9c55786910a2a23ac26c8c4b06620cd454d8c7d02f6019468f837927ba4a4430f94be9a3f18bc68f4c7d955e08342c0876d03c207648b98a9d27b6497a625caa3027e2aa4557820d096e1e1c2cd887310a61a4428a84d90eda217c992815b0a7e2a92336caa90cda2a5c506878714a606443b68c4b0d4253f4a4a940b15360d249674c4b941a04e41068787280219143b68aaf073a0e248d7944d10e621bc4388331066a1efc3f6910d152a2a6c9c481db031a062c5538a9d1a2244f413881e724560ae2336ca0d155208343c394010c8a1db4551813b230221cc43788710f7e1fb441d910d0cda0cc463e8a97011a0cd46df912f152a239c4748a9b1dbe4e240d8813703b607640c480af02f60194012810f021612740fb80e9065a2a8411591f5243a0ae40258c4a9dbf08343c3918110e2443409d866d06622a5c6df8a9d066a2a6c4758a9510de20ec439885303221d9c17882ff0a2a13648b992d71542194c32885bb0d360b8476f52d787461e1c25580e3243a22ec21d8185031a53aa8b9ca530eda38ac0c887750ece1dcc3af815b02c60cac1968aa505c245bca738c730b7619449d2513d841a1d9c9c481b103b20614057817b06ea019430f94bca25f079c0f2866d06621e1c8c08871221a21bc41d87ed10e61efc09d820d0eea1d9c3b9875f0c8a1db419a8a9511d6239c4748a9b06560cb4115916f1b7e2a7417085bb0ca2187c550915d0956038c8fa921d06f20ae49c481b1026e026489e81d90fd205ec012931a9b7f062c1be912e98fb2834551813b155e2a5c1c4839d011a3bda336c787230221c4886887310a604ec1068a53032250043ba87670ee61d7c3b691a92356513403281d902c2058c1bc81ab15362a94057834921be518c9ea810f29ce45bca088c7309b21a0ca7485150c3e1a1c1ba866d07062a7242fc20d027e4c3a0c8d4010ebe36fc2d885b50caa51d455693f9155a2aa4106885f096e5294438889710e622c40c88571155e2a5c54cc62f295506465568aa92a2e2a6c1068a5310be12dca5288731162500410887831b7e16c42da865501d216e43ba876d1546536c552816f273e064c0c890af0226121c2a0485f955a4fe45569517153628341068783280236fc2d885b50caa03a454b950115462a64347885f06f20df496b8aa5153a0f8426382e118fa12526dfd173155a326c54d95171552540c2b78aad22e6326c54d95171552540c2b68aad22e6326c54d95171552540c557862f23121ad41d087830c8a1a8c551868b29f636fc45688810ac61be45535503952e2ab48b98c9b1536545c5548a0d2a262abc09c834d0ad6540aa89d517155250043af8645236e544c54f5517896e464454b55138c5e12cc9f5463d8c2a18f28b9d1732a2e15b4554820d155a1e0ca8b84b70b3621cc458917327f215c454b8aad0f061a94557868d255e1b64552865d2a264202a8bd1732a2e46242b58a97141a2ab41ce86a5155e1a341c4862f203d545e55691732a022aa2a89c6450c521854a895501941a08143c1876d27f22a5c09c95010d0e4d4c552816f25ae51b429f861d0c2a147c2918f2b1e2e118c78252d78f062a7ca4a85ef25ad54568c186d8aa2751b4a408a9eaa031e0c506820527f22a5ca878aaf027254041bc944ca8db05bca3655018ece1d7ca80550f8712543aa88c8cf21a5513610291af10e621c43df910d289a05f2a87c68d29a353448d7550d841a04e40d681d92945) (ReplayFast.packedGroup 6 0x4aa45c05531a8ce54c45888a3707122edaa98d531161e17bc83e9533a086118c82f5531aa4253dc2f7830320fd54865da83891469519e80b8ffd081e38424f7cbbf099a194c32884870eda0b2427e80c72136548416480c7160628a49f689ee9f5719747d54bbf977e132410a810b01ce4e9407284fd261e1a9416494672a5e0ac41cd81cb0ada539e84d94e6aa5f187c145546781ce0ae4a03952f04de230410f946724e554be15c94070eda0d3412d9517043e519e16f92c8a7db28a41c48b84977f4fb484d93d509fa0b243b384cd01d2120ca93857d0af2157428e94ea93df2dfc5c089ef0272547227ec2c9177e47ec1e5950909f94eae9d594671c6554ae7199037081e41aa27ec2c9177e043c67480c7017e1d7c8da952b01d21944329876d09fa125470b83b722121594a90808d29ce54bc33c9394aa5f1db4a769447170113f63b3875f0eda0ed427e8ced2a2e0aa49ca86790e8d13f61da876d0a7e0fbc9ca84fd23e154aea55952aaa5b05dc78e552ba87a540e81b906d08c641625dfc2c9177e03a4a939503059254a610f83caaa4f0844063810aaa072efc24386510ca60b243b695032a125482a92c52d0ae9548ea8f828aaa430cc484d821f24d2006c05f814f29d5540e5df84872a065424046909b273253dc5c0550da3e2501aa81cbbf090e1324074849d2a1a5424328865305920aa4a81909b11f616eaa86c10b04065434a84909aaa3f006c176550d8ece1d7c5148b0316fe1654438910d2a1a0de43a3852929d55436a8689d6aa3b1e1ca26551b975a08344f154158bbe0fcaa03c1e7280d4ea6073816b00c52efe5df9415078d2efe987951b261e5424a8e93a5099a08542b0856f0ad6042c07293a9011a426c5148b0328aa4a8c36e865d02862efaa8ec0e7284a546e3b3875f099a15ac89d86a70e8d546600a800d046a42cc0315517a23a09baa89d5072a1e3bac1818f9385ee3e4aa87cbb5146a0e0c5af55079f7e3b8417d8f8a91831dd43b6919d118209ba8dcd1b902c62e8aa4ec9c113460e244f349f9a93a050c4fc4f159e2a3c842318f02aa071d9c3af869f0e8d516e087876d01d2121ca2d810aaa0338ac45e5269a28e44bc7159268a5734f3495c512f91e624341a188e085c716ec17191f099d3079c89749ef93de33a44f854fb93c2081451954edaa0a0d32a38c67928e153ae4eb8b0329da28a2a73cb7913ae2c0ca188b82a9c70ab40875153a2a6177c21a54db85620dcc14554d182465342a1ed43d096e128c5c654d59f1e2c42a69cb03161e4fac57b4b75831a062c5ba54d1a59252fe2dc82ea857316cc15c52738eea1d9c3b9875f24e552f61bb839aa957187422b54a7975a534c5da549581d21332a41cadb1712487c5cf5449813a026c100436782560d9c173542780b60fdaa01c09d29c549b616c926ca7bb029c1005273a2de090a924c50d113d46762eb85e104dd3cce1fd84368593025c164947e99d326940b989c28c7b079492442c994a618f46748571012e0b2431e8ce9176646745d6820d0f0a512458787670ebe2e64347813f28a649cc5d18b3f1e6646243a386a70cee434a799c2c919d22ecc5878b99233a2eb4799837927ba1274a01519d8ade18f2674c097059233a45d98b0f289228d45d68139070a1e14a264ce999d215ac31e4ce98592025c5d98b0f289228d45cc838529061f2442bc7fd284d18f6529863d012e0b247998bb517662c3ca2493e5070e525442b856d296e2eb242bcb0f176a0e1c5d9877d27ca1aac5cc8ce9175a18d480f8857233a5102a4acbb5070e2ecc3be93e5294e28d2a38d4e90a5950fe48284a111f9506e1a18a64a80708a489b807d021d50063be91aea7bf12842ca4d1f83ce347a799c8d9012d3bee09c82050efa1a3493948058b02500c8c047cd81d2020ca0d46318df206343e643c18d1a1e14a68415382c21ad4106868d232203e40a942c98c620b242b58097057e18c4164863323122b8c1e0856f14290f0656c813b034a2afc04683850d1e3bec3a18f328593025ca248097057e2b7c1068ae305960b2432293df15b20f0440253df812e0afc9ef8a150ae218c21e0c097057e2b8c56f820d0f060b2c16486450c665204a1f84b7290e4fa443988531162536c55f8adb041a1a3c09f94a3244a145c28a81e1078213649b08c7325020f8456b4805959a18cc40253df812e0afc5718adf157e1e0c1c2913c900b12dca4088048c63025c9ef8097057e1d7ca00949515ca18c431e91b72a1251c483e519d8996020c8ce4f33811a53247995495812e0afc56f8ae528920afc25b94d5157d514e0b186b3068653baa15c68b24e53b7e1028edea8531aac8404f758bde3fba7b5cf7505360a3c7b54f759ec60a4c7de4e739eea39caa08c6870cf21b641988328900b0834a52887311621e1c40253dd841a529443987fd0686509a8c6c13b23194f6e19e8c4aa713058435a942a98bf317c217485f8f02217a9a8c5df28214c6e2eb8606a61f16c42da8654a2b31d3c44b9158a5af161c8fe86fd2a0d1f360d687cd22b149ce0b086b52951497e0f3853ea4ab1eec95e522b8942487a8dfd117044a00d408751738f0244f609c944ca25f07dc0894edf82724d4268fc1f70221312e10694a52306312a04bc097155531f6032817898971e1492a4b3b89e214fa474c0f32781))) (q (ReplayFast.packedGroup 6 0x10641dd954728220de41c88aff03164634583825d06520cb40938dbd2a97466ca5954118ece1d7c3b682b10e8e0974a089549aa1a0ca2aa3d5290c8a2f5c5895545814e54baa98d3a304ce511aa73c2e32746099c7a95483975e54dca948bb305c627945d7808300ca1db43c3919d0662451c5c184bd0b3621cc3df817b28b7056c934c25d065946763c39225097a2e0a62ac9a9175a12c49014bd78c5e5202573c2e3020a2f5c07e8103059202fc063808300fa1db49d1826704ba0aa415090af262231540f78199065a2b9a62ac7750ece1dcc100837521662b9e8a3944713f23edc79c8f631f623eec159840b15cd2f5e1da8bd6900b28cc5ae838317610b8e17182c9100a538a5bac0491ea9201693482e30c2a03c412282c90ece1db424e84c709964c3c15c86550b92177c2f0919d066254c415582a327aa501c1ba94ed119e4ccc1768543003652ac2ae93cb05920a343228c5516ea07540f08805175e2794a9b8787281131564fc8f711c223d1415989ef18b12dd6164828d0c8a2dd4402c80513c22c34a2d8139146520163c195290b3621cc43788b11076520c35992af100a516c1818f711c2231547a2545b9bca3b4c7658c5593de0acc62a480595fe2c2c50c839f100949a61719545021e542430a82c924d2132432a863b0e7e177c10f856f0ad60f2c04694e6a0133a4480484651ff949a6aa2810f099a55149ea82c905c60a8c10f810f2a121274a0386150eea1db432980e9090e120c9cf945b2a4e02b41e582032136551c1989268aa8f2c0c5148b7f17021e1c4eb81392812058c5bd554585c60ab4164554382723bdaaa0d3991e3d54fe809865d202154865d7952113c954f602582611f9954e62328f08aa6f2c444f28139146d54861068bb71756547e31792b28f2b1e542ae55178c5e476aa86d2332a3e54ba5bac9e5146e2d845d28bab172208145ba839f0b0a058c21e84a324d551a6a908b0e97af0edc15c8b5181d212524fccb0f16be0df451a48cb919607640b191b9165d26a63c28bac912727e44d447d98316274a3cac4f70af913f6073806285c713f4164876d0fb20ed4171806124e6087c12d8795098e4e5408780bf2a011e5603092730bbe0ed432a80d5232a187c86990df025e233c8f892c90042067405642e396a21f642ef84fd05921d9c3b6826f0f2a043c674863d05420aa41ba834d2a2e0b8c467930f0a7e0bb400b83fa8f2b0b245a8821f04de0cc43ec85df076a13f43af91b701e209143b6849d098e106c987865501aa187c4498795280e0ac41a6832f2a1a2ecc5eb8017025e14fc8a94bd786f22c3c1768391294d1e56078841b0c3e224c1da875f236e0ff416487750ee61db406380bf01fe041c1548bbf069a0c24859832f040204ac8f882ed008a0fa468885070f29224e720904520fa3d7495493ce8f2b1e54a348e1e8f2b187c3ca860b05920a34a9985bd0af21c4c31b85751126142485c826119163d323cad46f2a7253dc32e8219004e410c82f8f8320ea01bc1d5809902361e525a8c7d9076a13f4164876d0842043c6748bd704c6018493991f106560b8c0978b5097af13f43ec842119d210743b68269065a451c460cfc910f33f8c2348ff085c7177c1da865107ca0b8a3ecc4fd07fa091416487750ece1dcc3af876d17ae10dc21a84c7261e087c8ba87d922de096c32a80d50c3e23049ea9407056221e4195953b2a6e374c72084671c5d54dea9b93e71fe23f6c2338e82aa6f3d4ca9b94f6aa7736f41c79332aa6f05dc4e083012a1a1494840550d8cba3aec233905e9ea73fc432e8fee90f303c43ba877324e621e400b8e1b029d23063ec825b0592087c27e8bd7086a0ecc21b83fd01e209143ba87730eda031c05f80ff020e2efc43c8e2b216654dc4604879a28e49cc7f88fd31c0e3fbc77480450b9a009c8af8ce48fb30b2427e8bd7086e131c21a83b3093a1d7c8db83fd01e209143b6826f06620d34184953127aa501ca8b953b1ea637c47208e3f1c52173c2de804f04661f6443c4f53a61e0b2414689ef2a1a3d4c158837917662c3ca5392c326662f6403787a50fe60b527a9c61f219219542e492851ea63d742338e62aa7751bc4f795392a1a322c11985d520a554363ef90b90f522224a8655399eb619747ae553181fe041ca9c550d93de01bc0128ebd1d463aec84cc5cd19c92f6601280271ca92f5e078824505920a343b68bd7021e33a4134825f05420cb48a38fe31fe23f4c7038f3d1ece198402585d51a912f5e3af87750ee61d9c9d984fd05921db4263842705720354134825f17ae451c1968e2b02ce54325ebcfdb1fe22c662318fc8947b017493949ef809601247a844fd859227bc08780c70ebe46d427e9509285a28f408791fb0796031c31e87672a560aa4150909906ea543a51ecbd9147a2f445eb89ed163205ce1a18172a09f413ca988411080a38a2a98ce3f080e414a827ce33209e1024835542da85a198c330907caa53082410689a2a5533d741598f8493df0b24a94950913dd2efe3ba8773219527be27e82c9177e031c06280bf13de1324a5592a92a6154e605f80c50eea1dcc3b6834d04b64ea4859832f2a6f51ac8f8553189fa0b2405f80c7213652ac58193ed2a6254d68048ffd08c64062a98c2a905914aa698786a50592177c1fb80170552053ca988b0327da) (q (ReplayFast.packedGroup 6 0x20c03b80650c8a06f431482b909521f0c9d289e313ca275c4ec8417276a27723e1c2e305720b243e180c7010606f4314864501d249c48ab849d102a4f9c4f289e10f0a275c2f78665114221dc2c948158572278c16487c301d2455c24e82e3057212a44f28211037a18a404187750c8a275c2f7889b11c21acc91889dd02de4e7a254c7c3057206f430a862905c6020c8a388a30c8a12a44f147c385c606f416489d1102a27440de82c9055a49c43e182c905c606f4041914700ee49cc15c950913ca275c1a685ef1e7e0a8c7b482b31379274615c82e3010606f4314864513c22794a9489e32902275a254c9e113ae279450f89ce857306f430a82b90952228e2b7863a89530ae40de82e3059212a440ac2670c2a1d9c3b692d9261e19542f082ab05460d7419481ef02ce0dd417644a9857206f416482ad24e212a43e1c2e313a206f430a86550b92020c03b93a524e603c412282c9051a1d9c1a682ab054620544fc8f391ec63ecc159804f18b112a63e182b905c606f4041862900fa0d348a384a890f70df45a944a98ebe46d410a8645093a0404a698bbf0952219609c8ee88f870ae416482e3037a020c03b82ad24e24e940328767228e28dca9b82ab054620545d244a994524fac51042b989520b8c04182b900ca1db49f38b81175a1f0c43d8c548f87019425887c2902b0dd41b88afd025652fa3e1d2ad167d12a65d982b985c6020c0de95090c520b2443282b909521f0c40a8f7516fd20563c182c9018e06f431482e301060194322876d041a5204958881506ba2cd23e1c0c7010601945888baf17061e1c25e87c3244a04fc2b88b9a89530b2415c80c705c619143b684a906ba451a15cc1bd0c520b8c04180f10c8a0ae4451834327c22c0ca4f8b0c91470b8c15c9147010601943b68a37175e54dc5c182050f0e12f42cd88730f7e05ec43dc15b06b9219613382e2902b056c68f849d24051f0e3c3820d0422019425e9225026604fc5cd890d176e48c42b381cf17560de495942b9837a0b8c04180650c8a20543c1862905722dfc5868a330bde12cc09c866502fe1f0c45142b9aa52520415c8a2910f62c0a40acbaf2a6e467215cc4b729490ad63ba8773024e51aa0dec81513c60b8c40a82b527ce020c03281bd0ade2c3c5c093e5295a15b45cc41bd85c620541648ae7056a4f9c10880830eea1dcc43281bd261e0ae41339231040204045eb86a527ca2eb45c08b8f094e3fa25ebc7670ebe0e543a385710d4d2196171881515ce4f9c032815b1a3e12745d9929d175920561648ae7056a0844171808300fa01dc32294e7228e0cc48979231102a07dc68f90b302ce05bc43284c9090612a405689e1138227944eb89dd04fa16043c285ef13a62f5c4f38395039e15c40aa4bd78d661a3496e88ad25a121963b6930f04ba0ca4a8682ed071e0ac2254cd1f093a451c0b7815b034a020c03280f109521e0c1a193e116062c34584949f041a48d42cd88730f7e20c4458817b08324b445eb862d005e2192254c4a9162120563b6835c89532ebc3c3820d0b3621cc3df815b02f60bf409f8b9b0ae2159ca9041bd81d208443ba8773273e4a54aa281bd05610ad67fa93e71fea278c15a8ae724e23fd4171807d010601dc9d284a9176601943b68b81146a2e3c1028815291112a65d99271042a01940ad81f7177e4c4425489e28f8f09f405644a9a61e0b24254946107222d7c5878ae1146a2e3c1cf818b040a04e42c387c689531a945878b81146a2ed49f281390efa12a27facae7056a49c498782e305921db49349461072250649f74e859d0a3fd29f7d269056a0b8c0419509042a01f4133953102022efc775856b27311f1e07187c6a4d3516c57382b524e20b8c04180650c8a1db4934914706ba05bca08834313ae27744ec93ef13cd50465818b13160a2c249f7c62f082d49a69f78ae7056a49c415c82e3042a0b243ba87670ee649a4a08839b053e54c40808afd06ee080409390af015a1874229855f27312bf60ce8afca7df2b9c15a927105724c3c16482e300fa01dc3b683790562099c12e93ef2a92451a9f7c2e300fa01dc1648ae706f20ac415a92710c3e19548798267261e1a9415c80832a12085407887750ece1dcca988101177e080498893ef2a5e006c176951327c251529f7c27d27dd516e57382b524e24c3c171808300ee4e9403282c90eda279451b953728b651841c88ba528330cc48a3825d28320d725d2c2050eda2b8c5c88b610746161c071818b0f8e056c0b18541174951863b3875f0e8e15ac353545b85c654dc041807715ce0ad493893a50eda5044198914717062edc5c8825d28c60ca45d28dbd07a218bc788541185c6020c15a9509042a01f413395311dd604045df5271842a03a42648110a4d34e8c133918d9f7a19747dd42b585c6520c15a93e713c626a40328b0f175a546c51a91af10f704e4a30887286bb099c93442b5a9062b9c171808300fa01dc164876d0f06539c198912f228e46344f089c113ae26f44d185812a5217bc25e83a30b3621cc437887b11622024938941106f20e444e9818b06ba0ad4a2d87ce86bb0d8c1ae874f05ea1b4a938d52913ce527434686d30e9e49c28c6c2e329ce451c89783310106520c3c18ae700fa01dc03280f105921db41a193e116062c3450c84bd2a52166c43988311162) (ReplayFast.packedGroup 6 0x3dd432281a90cba15b435582ad210106a634686d9116a2264317866482b306f422082c913fa06cc1578f3f0686082c05786450eda05649018ae102720364219837907222d7c0c5948b237206a4772816f0f921f143df883b02fe01ac4e893b511aa0f3c23f8b8e88670b240de80fb13fa06cc1578f3f0882480c09c8159184a43c41a18a1f08660ab410580af0ece1d7c3a3856b0ac21a1c5cc8ba9031a48f43e488530a2a1364869917e88670d347744159837a056407d89fd036630948788441055e3cfc1a18a1f240604e477581390f06082c3b6856b269e514c573816f29ee1854843819113a20f9c46a8654855f0b240de8159184a43c4220894b12da249c09c8433055e53da219c2c9037a03ec4fe81b3143e25bc61290f11eea11044a5896d124e04e477588cb0eda15ac4b2945312ce3ba40b782ad086653b433c9460a1530df477b4eeb82b20b241a682ad1dd5312e9a78b989197081449341b3837a27f40d98c2521e2232c854486590ca480a465cf3f015e1104625919d0d1a51a461290f10686082c90181390c62232c5d4925b0d563cb2625c343233a480c09c8c4aa15306f422082c913fa3cfc1a1834d233a480c154813907123b820d9c1bd13fa02bc4b7897112961a342208f7512da249c0d9820502720e24318935312d2259c92d8efb12ad312e1c4944e97af3f8c54cd4bb20dd261e32e92a8916f185431d47c1841e52923d7cae5157e0dfc5684775928a258c90f89688ee747d44b1448b85ae0b644ae8475832a0e3c1b944338ece1d7c15682a90e8d03ee34a81bd05921db42209093041a03ec2198f3f0686122c06480c109725294625887310e23b9445888971c5654048598021065a0cac11b82df08ea12e42c8919d1532529c25fc37f16bd122e0579204886703ec0de909308821a54164876d116e0324060894b12de33d4219950121660cb411b8475a74e2f5a219c2c90ece06f434a8159129633d41ca820d0f0a1d7c4ab86b502c2312c15694ef21521d1c5eb869f130d03ee16482ad0d2a06f4220820d059249a495884b9294a21d43d780af02b2424c19884bf13a20d3423a8ae101b203ec0328873116221c444b929d072a032406090b30f0a1dd43b387730ebe1d1c34393170376071495787c104022b9c1f0848b086511d616492690d2a06f4220820d256212e4a528873116221c444b834d212602bc19884bf13a23cfc94e80c9018242cc41c82c525a218a405787750ee606ec0e28571039215a439f847504022b6456e843d0d1e04fc9598ad6a5a30b241ca80c101920cc40ac81bd0eea1d9c3b9875f0e8e1a1c98b81bb038a15c40e486d90f82080456c865d091604fc790529d9e7e12e419885910ece467454c94a706f20dfc94e8b5ea5630b2493480c101920cc40de8441041a1a54849834d129633d41ca896d128a376c85994a510e621bc43888b1107620e49588629015e1dd43b981bb038a15c40e485690e7e11d4100896512d210f4347813f12c64ace2458f22a5631dd43b387730ebe1d1c2b48687037607142b881c912d21b641008965243e197409f896309163c8294ec2a1252133d6106878512da25c434694010c5e33d4438874f252b225c38d52698d2a06f422080af116e3cfc902d20309723fd61069492916f06f40578695088222dc6edc4b712d922de4a5820d2926249a3e0c7750ee60d34859820101de016c87e84348d2b06f44fe4159837a27f434a8f3f02b20ad61a1844082b30b2415682c9037a09a4a8489fd0d2a0564849876d116e38ac3e080c90182084ca8090b300424e5419580ef05691f06220820b1e7e27f42f5932f240604e43e08ae7276a10942108dda916f11041058f3f13fa22dc2b7856d0d5646743be868d1fee45ac7fa8b3e916f110479f920302724cbc77447c18d66058c0be87c1116e1b6c36c87830d1e4f942b58b989feb1ad40b094ef173105662f58441143e05645738f3f0eda49a425c91911dc92efe25c91908d2b06f44b781bd2a1227f42eb85eb08823fd434a92050c2a195431d856f177e49ce1f093b4a40b1a547fa81bd088209a42f5876d24e627f44a586b302c648144b64695837a287c0de844113fa3fd41348f750bd61db434a86b324e7259c934c25f28c51a5610686949feb0b2415681bd04d227f44a584411fea287c2f5896d12ae1ad40b09205974a15bc2b689710d5626243178ff69feb17ac322820d12da255c8c886611fe9226e44d89d6a16f04bc282496f929625bc1a1891a9dcb42dc59f4ddb9dca03e46ed5203946a0b1450a519d976a0b14572516b858a31521efc04f07bd44be0188086a16f0b1456649898d1a1a3c4c44ff5896e4fa27d9d28d28153dd63c1896c9ed30fbc0314f3f961e0b1455f41b3924e252c9cc8971040a0e2436a81b2897f1e1403584bf240a078485b4edf8806415a4e8c9d1170131563178ae4977f259c359816312da2e963c1892712963b7c36d4ba395ce259a50fca1f12d52b9e56d82c5174505663c2820d02b21acc07c866e943f287c5d649fd92de45ac5d949bf93fa26fc16289208883278c220891a943f0b1456f49d1858a2b52451c8a101e637d41598df09143398c1598e6e91370d0c58148159c6654b47f147c3801a4c8a254c7670eda532a20bcfe91dca0c0c7db42e385b2498a15ccfd31fde10047e441bd85c6))))) (q (q (q (ReplayFast.packedGroup 6 0x33d46ef8de30a1637aa67accf50a22143471e4cf59c4a143c70e4ce7807214748d34c518022314264dc6690d2d2efe16189bc97532eb41618ade91cb239448582c311d92e96328910916a12dce7e28e05081e3f924ccc3f3274a1dd44cc855120a12d065a08e131c1a102c7074b41968210442078ffa96833ffc206901095cf123406a49bfa08a4204285907693334e943ba80170a09256e0178511168125260bb947e925f1a0c85b490982ee3b52483ca29153e0e045a948e98c3e195246dcc9b136d1c7e38f8857896e12cc5bf47fd8946487a3f6cfd1081610147e047c9aa5253ea3cad2a70a011dd63b685df27ee50523b9c77516fe1dcc5c04775a86a12f4a3b477389562dda38fcb8109622eb238ed01b0d9e405a086c1e703ee043236ac3b5076610d234ac12f0a5919be37d818b0c63531c390448b83361e521b0c37527860dc218bc78527e24e1a189c4031d350c1e30e848308a50c168ce8389240508ce18b81d906c106f610781bc83c33afc2339062837b02cc8e041a9a7323ba20afce8101e638120aec9710712252a07dc20d01f505664678c7282a7013c11940fb91d2492a033c1bd059205644fe8441035203ec189820b048a1db43c284b9294a21cc43788531162218479f83430ae2054c0f08909120e2e64347813f19ce1b649659409244a1d3c358851703b205740af80670b8217dc2b4888917521e44222854a83c30d0c10584b9294a21bc430887310a61e14162934f15a21a3c09f945325965024573851513a2056c26c85690a862b741f091fd15ad054e1ca820b0972529443985710ffa1d9c0ca837305ae054c5cc83430609054e1a1820b294a21cc3fe8305269d03ee0d481bd02b211044fe80fb02a63cfc0f0848b233a12fc346877d068615b42b18b730e3e2e64462813f0ffa0c1a245c9fd0f923cfa0f0c21305921d9c0ca838f06e6073c2b681230cdd054e0de8441035227f450f81e1233a3cfc9f3868d02a612fca5b4153837a0b240ac844103523cfc50f89fd03c246749f381531dca1d9c1c7819506e60b8434690930d4a4e5425c84d320dd07863c2820b09824674a52887310e222c444b8f3f06861a34a859420835305640de81a903c20c4e2b78a1e83c306f44b681bd059205644fe896f035218c44ae84411eea252c1228645128a236c10684b7294a21bc43087ed10e622c442985710ad2122c4b289690d1e04fc28b8ce7031e1bf436c940910ae17042a581e102be0d5c22183128c6311044a583950ece06541b982d7096e122e10694a510e61ff42b8830512c906a60de82c902b2252c4b789fd0882122c772863106f20e3c4b689fd129625c43468f750c8a257437d86950e3a197433081a88d2b1a347ba88c5119222c442186d9255e198c2f78967128a25849da83cf07c21dca318c1bd12da06f44a589710c6225741bf89710c5e22dc80c463181f605640de82c913fa25bc3188a1f042611044a5848b1dca1d9c0ca8373039e15b416f866f843e0552318c94b19ea1102245c9710ece1ad4a1088ad0ffe122ca47415981f606f422081591e7e18c4046920302721a52318c159037a18c4220866f13fa15ac79f920302720d0c50f89a90daa15945d446d5841606348c0887310e21efc886817f01e606aa337c1bd0882056407d86311e7e480c09c866f0ad6023434ac0b31ca919be09c89fd0f060d0c50f84c1244a03cc7fa4631837a11040ac820b13fa1a5407d8f3f068619bc8ce94690efa1a3490181390c624d4c5d48ae724b602343558e5b173119be22089fd1e7e0d0c1058783058a4674901868d071204e49a9863115ce2b7492d808d0d56396c9a74159837a25b40de86950daa09144938441129604e44b788cb13fa3dd43b681590ad62594347945312ce05bc2b0866f107a22bc36c86630bde1dd446a89608cdf2594428851509b2434a0acc9270272232c4fe8f750c8a287c0ac8965235246048d5868f28a621cc43881e103b2259c42988b1221a48f428a85170db2009426c840f0cc64d84639896125020f844b14159924e232c7ba856502b24604439886f10e21efc41d8861221a05f40d5816312ce25a47ba86451bb61dd4328946d12c252042f7866f08ce1d3c44546d5837a11044fe897112de252c4b6868d11963dd4493813907121b540d681d902fa52a48ac87bc90cb18bc9694695837a1a544fe84411dca0d3449789491e7e110419e856b011a21924a4c695037a27f42208ee5125e3cfc8ce833d1df6480a497c1bd13fa3b944a588cb067a1ad40b08f7529de249c4b28efb0ad625c234ad147037a287c0de84410d2a24bc0de8ee5177e3cfa497c1bd143e06f44a4892f08823b944a586b502c246444b68663174924be0de8b11137e266c4cc895b125e1e1c7d94ee59dca255a775cecb05663b4a5f8c37d06fe28e245acfb11f7a118c7da4433871218c20d9c4db1e4905664b4818d124d03ee0ac849d01f606f43af81b323ae287a157c4a517e106ce0de80fb13fa056450f844103660abc79f80af09760d0c07c820b240604e40bf87bd221a15840d5818d1751056607d81bd02b2287c2b781bd02b2110421980fb143e22d479f89fd0ada1aac5cc81c9286122d60de815913fa10cc79f80fb143e1f268b5919d0d1a15b435588b7210110ce0ac81bd01f6287c4b7896d059227f44b8894b0d1a) (q (ReplayFast.packedGroup 6 0x2d3e29e853b03ee1db424c4af1aa12369a4b9c9731479262e8dc86bd24bd25ce2c3858317162bc424e85370a7e079c2d1875f237207dc29d898b0986160c1f083ed0fc225cc30193131b722d3c86693111f692d3e26184691abd2bc629b849d0eba168c0f3853d236a160c578498b893a36cc2c1856b0f1646d44c58b4f15e32bc41f0897295e3161c5dc498b8b0616144c584bb180514de29b8a3d8b0a160c5cf45378a6e127451e8af10b0e0f845dcc58317152bc62c3858315e2168c3ae875f17721502578c5870b062bc25a7c5870b062d3c578c1e703d215043b68af0969f46e42d1875d0ebe1e2c2a093cf169d2ee60fb8af189322e2a29bc537147a2bc41dc84c30b0e160c2c2849d132a1d7c3c6878b12e62fac5e28bb917962f3c2788497093218bc1f686030b7618646dc4beb8b0e160c24e8bdd0c06176c24c84b317d52f762618da6932b28f424e8583236a25ca29bc583093a36cc51e8af10a6e25ce4ca89731795265625a84b3132914de2bf91b5042a1d7c3b1878d0f164a9c5a7857b0a02141424b84990b6a14dc8528200969f161c2c18bed17b92bc62c3858315e212cc5dc80e912e712ec4b94af18b0e160c5f58bcb01d212d44ca4a3d8b02160ca7385810b06161c5f4849d298e2bc42c28c01276a2d3c60984bb132603a424c876d174a15040868a3d01062a2c1168cc2994703a425a8992992f325c6aa85111945325e2858c96aa5b124c24a876d2a5307dc2a155218b0a160460385850b0212745a884bb1319546e381855c992f143c64b51f3834247ca0a8c5810b0e290c28489f318e204ec6a68c9708c2054401c8c689b03360422e8d5eaa27261425d8bfc97db161c2c18bec993b117c6b14c718a1611ac22e851118e232746738d78895312a4249550d8e0e1c2c2dd54a781d2126299ac04b294e4cd41ec51618b8e4582a85c5850b022f1c2598c06a9f72644345898ea9cf2f24a5fc4b3182552ee074915697df176436085ba97db2fb43458bee908f1a2c5fa44c3a97e11a46ac94e709860ff420894ba898752fc32d8db30b0e160422f8d9b1afa46c4653850f294e212c4248847114a130c60f846d01e234e463c81cd29df00f405080cca9db00ec11354e7a97e11a46ac846d18f2146484354d987fa0f2aa5fcdad297e532e9858c78a97f52fca6c91750a1236cc28c8d9b294e212c42394caa9b335646d694d908d60ab463c54d988ba534e31f86191af9532e2c385810cc603dc26144498b0e160c04c86130891531e2c385830b0a160460083e117d1530e2d7863ea97f0ff42058411297635629bcc03526f152ee9888c46a95b1e349f754a988da31e28b0c50b07864584a53c5830b0a19a427254a59ab2102c6d354a381420082a49c4691b59523e99a9488a917094c000409b813602843f043d78b0e16141eb54898b06161408d84e6a907012c1ec42db8ce20b6aa40c2a3252d09d614c8357056609d2a3bc02500dd09ce2e78049103209cc85c9284a8d3010c11446378e32170c31b54638d364e52a30c3a70d7e1de2648c0ab1921510e0309442a8b71af4377544f81d21d7c24c5089a112090aa25d09b1781510e2f383f6a86f1b142a04bc3a4320ba25e0cbc3286e2c543468bc0a86f1a2ca6154358cfe19ec3bc49978b9e265aa0cc29f282b09a4111526f8cea19cc3bc4d1b8e0a0dda68bd1090e1a18941ba4b218df21c6a58fc7810d221bec9378592963b16342c5858f163e2c8426d8b1c8f77346c68b82008a6304ec0be87bb0a61504e35d86b90b75504631c85baa8033fac7f9850b1f9148963649224a7df1af437653e58d7a4f861f088d5279f07dc24c53c987c210da9e1c5fb20b54e9e350938ca70f1d149e540758d364e32039c6bd0a81000603a800100e524c64988a7aa69f312c4b2532387e6505496dc5e30ef14b669d98602a5a3099c89c52b3a5b62e1276fd0471dbe390a4e8c9d112c13cfe79f894a9263295c1628930a56319dc27f529d8bb6180a855caa321562c1a947caa328962e62798cf31209549ae02083c8a4d31884229523daa22437a912c16f276a434c8a99442a40b1d6c3b286eca3eb1d94394938ca383133c6d451b98f1a168a8d5c5af0c2e44a430251a9809619742de82570b9a102449a41db83b611f274cc3b51d312d565158b5507062e4a53fca0514fe0e0c5364fd18f0e1e045da4ba9975229e23f6cfd10fda3f2c1ff8fd4983f170c60f47b780561eda2f0c61f0bc1339e0e48ce69197082c4654b3b8d822cea4d4c7831351469e36094d8a30319348fa516b8f1a46da8acc6c928c5454e2f39436a24718749e450b787264a3a83dc58724d51fee10e87fa8dab1b548a94ead890e4e9274cc5df0b753a0674c8ead08d211b422f8e969cf73a04234846d1cf53a06740846f1f893f0e22f8fc2a0a315440d150118c3a114a756cead08c211ac8194ead9d3e11747564fed9d62416423290369fcb175c32a4fc794e22e041618ad48ab302a42ac81a29e6341ec2868f309f6b085426491229f67187c1584f758a3245d22f0c5e10ca93bee236845f1d553b9e7f18e0708223fba771c5df28253b5610694a29cb7013c87b4e31856637e2716cee31dde142c7734e1d823614347ac4e059c5a11742348e309bf309449e74deb9bd614442868fec9bd73f3c2878fc69bc719a43358df899eb) (ReplayFast.packedGroup 6 0x101e4c1868b130109b624e822d04da0f163af875d27c109b624e8537045a1d749e682e300d21e3413642e38b620fb496a426d8c062f72116c0690b0e1614116826d0ebe1e343c58be51822303425d862f078a263a136c069093a46d42c28ba2848331c464e8d4c810316140408990845b01a429b8db30b0e161424e824104da1a2c11685a30ac207a45f3810d0fc108b66d9826d0d16090403485370b0e16143c58be7045a125c086c10d05c509b603485370abe09b21e2c497262636b2136c5851729090603485371b66161424e875f236a15842af9513045b1b3434594fb010312ec6074069898636cc2c2858104da01a41168da701020f841208c090d1e2cb2120c3e10b0a16046038aef0c020b0c5444081893a01a46d98537010208b4171826d092612543b681f711aa5482116c08100d209b429b8db30b0a160424e822d04820ed41f083e507c62feca86852d091e15942b381331816292c1e2844b089a12342dd84070d0a504c2128c08880f16042c289fb02661d4c2bf81df03ae1d3416b812324c600845b8803300720e9417088c3165a2d343468389066a292431891291cf50f162c2858103ae47cc3f08b710eda4e543a59262848308b403485370b0a160424e8b4f17f6090422693b6848314dc24e826d00d2020421784310b0216145a789130a5a0904383803315de0f1424c876d180e1a1425d812324a626321e2c5850b0203a41e2898c848300cc9ca84930932112c07480ed0b7617fc042422d80d214dc2c28581093a0ee4120822d17f613d49ca854d092509061dc806904da14dc2c28581093a0f841f18bfb09ea4e542dd844b0fc22bbc0748241078b0b14603408180d209b429b85850b0212741d98081080e11441f083e517f613dc27a83c500424e5422680eb0fc111461d985850b0208b428c8bfa880f020413683fd098636cc2c38585080e369c20e8c471b364cd46b644258d1a2cb2203c42b1b4d02060408db30a6e01a408683b304da130c24e8da7083a124c5a884950eda09040fb88d50b0a160425d8c06848316142c0898d07c208b627c92d4810336cc8d88080821b14241e680410a9a0206653850f1b3501a613685370986161c2c28581093a2f8c4888081045a101c5ee810d210e01a2086c22d04da2f7420e85870b02130c29b858517c62444040810d07fa543412084f90b7635b46238d7d00960f6441388350892117c670861b1b5909062ae81ef048214f2086c22d0b0e1604488858517c609b429b84c3021a2f7c203c3c5080e090620e8da68337066c010410d8986369c29b854d048101a62c285810b0e2f8c1f385ff021a27cc542897d00d2311a120c26d045a107428491ad0102161c2c0858517c6127429e810d12fa311c07a8c78845b02042c0858704da14dc6d9849d087210c42ed822d17be0904171cd590a1615346cd42418b0e16046d98537010209b424e84390862176c1168bdf05c636cc2c385810a6e0204136849d087210c42ed858517c608b45ef824109f64a82171cbf50d222c8a120c5870b0236cc29b808104da127421c84310bb616145f1822d17be2444a86855d03de14fc35e8c12845b16042c3858517c6075c92d84ef0a5a159c5a485650266290c5fa822d23e62db493182d9164508b62c385810aca2fd4488950d0b0a2f8c2b38a430266496c5a484ef03ae43242aa822d08ae16d4120801116460bac1bb82e316d909062c38581122216145f190b50a7e1af4591868d17e508b62b38151801e32f2040c5870b0224442c28be304da14dc2618bbb010213bc2968033080e10946af8d8108d211ac6dc934d18fd02066d984c30a6e09b45dd85870b0224442c28be30afe2f7c6d393f510ae020429e853b192e07bc0f381f902d22fbc2ae8451249d02062c285810b0e2f8c29b8bdf1b6609b45dd849d276a10bc5a48151010200cc54282411d9208b457448578b0e160448887032a1a2fd42fd885682a316142c0858717c624445ef90a5216a05b40fb81ef1b6614dc1368bbb093a10bc27c84fb0a9a4a845fa868b17e617ec30085bb010a054405e8e810c3602b20a8c5870b022f7c0a88db2a54314dc6d9856902a142966d985850b02161c5f1807318272fcc3478b229777161c2c089110b0a2f8c20f8037080e0f3242bc68b17e5101e27791a7254214f43b286c503de42d42dd84510ab909b62c3858104da2eec42b925f262235b42038c4690af215c26190a490af16042c3826d17760fdc9e38c1284db14dc2c0849d10ae0ee4a8584f904da4e5496a83ed0b76112c3f080e917a325d425d8bd0a5ab4e542498499089607dca1b85ba84db215c29b950b09de09b41e3925f9ab20ffc6b6426d90ae14dca8584f907720fb44b9950b10ae14dc27783c717ba1274a8588570a6a35642068c4704da1f840748581143d09b63af931b2a1209b4378485790ae542a852c5db1b4d304e00683cb180735642068c4697db07bc0fb93930ab9215e29b849d169e215c3b68767091a2ee696a853e90af130c6d3849d169e2ee429c853703ee1f8422583ed076a16045f6885717a12fb60fc849d17da4334988810d1c692fb62bf860322562fae31d8bc5a92635625dcc49d169e0fb41da85370a7e1d94360848f0fc225ce22585ba891f07c4247855c8a6f16044b98583093a14dc2c28c010b0e2fa45a794c729cd))) (q (ReplayFast.packedGroup 6 0x358435192fd18ce0e9414484671a951a8e13a8d6119a618c41498a9484eb1a8c13a920919a618c41478a9484eb1a8c1bc81eb03e60a8c1568cd30c62319c13a8cf1266e257c6b38c95039e0c0c0d38a1084eb319c1bc8239074a07ac0f983a706ae09d456587e506161f6c685874b224e32540e781a714251d2e11c826704d230d49058d5c8daf173c2fb46a39a520aac69483a519411a2e07880f712863542318c2390566334a2d0c03504d602222bfd0c3006605522abcf2b208a143483b41658c9a059229bd4110e8d13de02183ca89eb086c048879089870cd477244b5828e1ecc03844a98432396a24bc0f32351125625b8ab6892312dca43448f8f022caa228cff31fd6142c2878fc923623ba2212c11b0a1e19a427542e3a1ea09e2120c9b1141204e45344233866e0b6435a86fb046622b4a1042338ffe2024119417b80d605ea116c6bd0a75074e431885a834304fc106817c833f1a742dd40818bb60fca034c0810b0e16145c48069033e0b8c116855f079a003c040849d0342168c0e9875d0eb616d433b8457177106860cf806905c608b42af83cd001e0f1c98b83b3010215fc0f281e703d616841f381a12a1a32ac2ae8677269616ec35e86150ef108b62c1858701022e2a0cfc0810b0e160c5c5849d05c60904034819f0b62074c0f380810b0e08b41f38b76845b02042c385851711067e04085870b0a08b45c482e30abe01a433986770cea16d424e82e30ac202044c5853f03de15747549357033d08b624e85850b0e01a404082e3084a0ee42b0950d0b76157c24e85850b0e01a404082e3084a074c0f5857f0d461e342a6822d0c2a1de435e8b88884b15842af86a313162e220e9c5a323721cd42af86a2833f074c2128d628337067c0cd444d8062528a203c5810b0e2e32171c5870b0202045c6426d8b6a1aa2120c081180652949fa925e83a711b42348c68834352a46d6408181021d7413693cd093a0f1412081d303421d7c2c082e30b76112c3f080e91c6a2f42136c5850482160448981d3034202043af849d180e12ec259898d178e03a48ef424183a6157c13641d38102160c2c28581093a074c6008241078a2f22120c1d30b061604a5f41d380d20684040878b03a61b3435241d38102090404081d30ebe160c2c0849d182a4f94a7342418b061e345d541d38b0616142c08c010f1a30120d0c1d3147a0204120878b0f1a074c03486770b621d7c3ae849d03420f8429f90d30c0607dc3f08407089a0f1ca52444d80d21a1c3ab87530b061d345e68bcb179e2d0c4f5833d0dae369c457865b2529101e2da8069093a14941a691470c76442473d8d20848316040e98583093a02043ae875f00d219dc2c28c0103420f845e485b5096a264c07487e122121d7424e8d1f0a7d074e04080690b6a074c29280690e6a2faa0e9c08100d21cd40e9826d0b0a16046038c0b0b6a18ec120426d810201a40ebc7350f1a1aaa0e9c08100d21cd433b875f0eb61d7424e81a107c2123c3f09313078e2f120d0d52909310206034849d010206840e981d70cee19cc203952d07c209b45f6853e84db01a42c1857f0b022ffc5e485250d3a09b4a5285eb15e1101e03481d70cee074c2bf849d04da12345a741d7893a074c0eb844d0afe101a226c3b9076e0ed42544407a72a0b8c96a950d0b76112c3f081fd089a1de20ebc1d30342020403485830afe160424e891517fe146c2928b4f07c20fb45e494a5272a16ec0eb87650ee21af496c41d78a7e07dc0fc87e10c421de20e9c1d70343074c0d0855f147906860e980810b0a2ff425984bb177a46dc4c2410d834247cc281810c848318bc6d641df8342043638783728103020408681d78b0a16045d04081821a160c2c2849d23ae46d45cf810d0b0a158404089dd021a01a43a981df03ae1d342c28a2f0d0e09041c48b08821b127408681e903ee03a420384510b46160c2c08993182a124425a8bc889231af446a4451880e04340fb850900d2160c2c086cd03a611445e4921111a91146203810d03a6160c2c08ca283a704340f481d2884b11ac6414407821a07f42bf8069080e49bc24e8425089a124c1db92d4889b1d9429a848e884b07f40fb857f093a1de421283b507da5432212c5430aae124a203c10d03ee1db42488540848349848e6410d80d2160c2c0849d021a101c3b682410cee2d3c29f83e103ce168ca734407821a127424c83e1132909b69378677080d0436086849d09320fb43f0844b076e01a42bf826d0b761094203c67303f214fa136c3b70cee16ea086c069093a043433b82418eda4f349ca422d889a361422e8d62821b1db45a7853f091a2fb2034c49d1b6614dc034822d04da168c0f381e90482101c08687e1092a1db43298651076a14fc27c85ba880f0904034849d04da168c0f581e903ce14dc2af91b5045a15fc20388df05c610943b6939509f214fa212d50d0ef21f843608972880f01a429b855f189509060348537093a09b42af91b50b0e1094034849d04da168c0f581e70a6e157c2b091b5045a36cc2c3857f080e1af403986ed1316153c3bc88b7048210741e342419b6614dc0868240880f101c25d8450884b2f8425d897a84db14dc034855f04da161c2128b8688a32fe43458bf6884b09b4034878b0f1a36cc2c384251725113622f84691a9910962c3868b1721) (q (ReplayFast.packedGroup 6 0x4b4a602c8f70df247cc4814c038d7a4f325ffc26b224d2ff639c872d0ef12feea1a850497f30e3c8d14bf5865a2fb62f186c926391f1e0ce87c697d708248c54be78f1a1bd25f2c5e30d7a4c72539ca57230229ca5f0c21523712f7619a8a6a97a3185430b8778859b0b345874bcf8cee1aa2166c94b059a299253bca7714da47f453949a7941e269c0a189cc979b1afc9674bcb8d7e2f263c486f4895b25042568aba978f290c09790d2978b118c7ec4bbd8f1a475a59fcb3f13c60cd45874bbba1a64c9a5dcc4f3174305a45244b9f8dea1e243544b958cee1412564c0eb15912e4e34d85ba971b2cc425c895497172e2c331903a971740e433090489713501483e4b87810646ea5b8c1391dd52d8e1c48b6296db4234a9f4b4f89e614b25a6cf2b0a2242025a4ceb90a163afa13cc5e30d7a0fea003c29305661844813800704f122b64568ec1115a2d2475944c3898611025a4c8ad08d23a725a1c54d0af12cb656c82c317312cae2be8579160315342964af1a54a15f2245c48b0af12276294940c8583227457082c112d92bbe30c8fda95d303a40728456959f439479e4acb959e2b2a569c2a126c52b3e22e84651d612b2e82c846b1d550d5e1ab8c3b04f52b2622787e0957b1cfc9894a898e7e18ea534c78d14b71af437a4a558f121d1c3b2938c94970b0c55f4a498d7a14fa521c6c927e528f62a6892e943b09fc454c70d06ed1fc665892fa8fcb12049d642d38fca1fc4169482b915220ac9054a178496197414e84e90fca1fc41684497804a125a509c6210aa61162508c481288527ee052848508a927ce1598a5a93d716c430149dd8aa649a24cac48107960034007911307ed257e15982308ff712041fb42dd884e0f1a13bc33d27d505660ac90de83f30b746d582771a6e07e40168239227651a489c829f18ee091466f82b3052e1f943ed8cd91ad611b427b841b1b1d0b7613b82dd1a6d0b6e155946884ef07e401681eb03e60de413b8ca505b6257c3fd81a7262e31da4afd317039d1fee3fd8a1892b314948ba47fb85b609dc65282f7266e33ea2e9ca1917e2289216dc277194a36c4181837903f200b411c876b0ec607ac0f9946905b61d1c68082ad19be31dc15981a7039e284216dc277194a0c0c11c82db261631b46d58ac919bd0b6e13b8ca506f207ac0f9930118ed09de0fc91b1005909d62e7925c83f30b6c6528277015e07e46d583bb03d607cc16e8d37039e09d40d38cfb266e4c546d8852d1e960c0c50e427583f236ac16e8d371a02337c1ab827485bb0e94660427585b6329413b80af074a07ac0f98d37039e09d216dc1f91b56340466f8239074a35c44af8d3719f60d5c1598ad084ef07e46d5930b18ed07e61d283a705b636c40fc930d19f507e611c81f903fa07ac0f982dd19be174c13b87e50fb600ec89d8d370ff60bc411387bb04d2099c6d28c450566482a3fdd13b157a34da13bc5d305ba337c4ca861104720a541ab82768ba711bc63b44e985660a5a16ec3a505b90d6e3a186a885b70b6c2858d990a223294092850908de4c1463b42db874a0b6c66f82dd9b06118c6bd42db8b8a08e40fc877105b6277429f846f08d2118c63b8d8f1af600e405081c9019a03c40828c45009209241308e3107fa100c6d28b011ad50b6e2378ca50c2217141dd83ab047231dc4ac803b19f619ac08c82fb08c61fec6bd8d9905b61ec44528869183e069469b82a923850b6e10c811510921f5c16d82dd189e13a42ea85d306b647840e991ea8ff70bec08c866b007618442e283ab0472086423484631b1e35ec050854d08aa12046b585d50fae1fec3d8835710d234dc0d282a901a52776092846f08c631dc6bd854d0a3a4c7c2da8504932b44ec69b499385b23e2a0eac58d2441063e21e86fd031e47f42a5886703aa210423e4991a77214b24c7c5250799263602582490baa01bc9b392848f9f0e840b087ce931712dca8f4985a35e145c428887093070d4c196454b8b3648ec2a541bd897206f2432c77f10c92606024897b8b82103c13049738b621aa2119c37f0465250e14180a327b9245635f86f49227153c27f49119bd638b2457c8af1d863a842348eb691bf047416d48af915e11ac2379072915f4134236903c915b22b4235846f20e122b6824846d2071215e2fe85ba8fff51e410047e98b8a17042e390828f673f247f5850d1dd11d5e88c846d08d23a6a3a9c7531df641642338eb08ea741b475e846120c11d362d786048e9716dc31d46a38b5e180a345c3a702ce51ac318c6bf06550a2691781ce84633214118427585ee069c50b402d84720e941d382890d46334c318802d18ce256467882750d1630d412482a91a520d5c5658a55061609a46854275805a256467886a30c6209d46b083a5074e357432e8ad3159e0b64563468b8d1600b44ac8cf118ce1a8c3188cd305120e94154826b1a520d5c52a468b8472092c3a5402d84721d343518cd304ea358431882970fca1f6c3f487a9015e08e40fe81eb19b235143a98d4b08da3544240868b186a042c016804901e601bc1fe84d08d171a8c66982751ac218c414b87e50fb608e466c8d450ea6352c2368d5109021fc4144828d27ea357432e868b05a51d4e13a84671ac11a8e13a8d61074a360c6a586a308ce319a3a6c249049630d43a5d3a31ab91a8e150828984ea) (ReplayFast.packedGroup 6 0x504242bc01310ad067e009819e889b004c2264537802614da65ec0132a192fbe0098bee8337004c0cd428980260a22658c013245d329600993c29947004ca094ca1802647e264ec01328c5325e009923295fb004c57e4c95802648c2642c0132a31320e009939498ff004c9dd4c7780264b22638c013220931b600991f098d3004c8954c6780264482627c01321f1312e009905a988b004c8594c3b802642d261ac013215d008600980208b77004c2dd4c158bde12cc33287550da5076e324862f0efe1be40ed88c90e35304e1c7814e8a8707cc2a14c11841236fa139c24d04e5244e10693de8cff19fc48940758d7201d2564c6511591265620d899480d301a46a94c0f80d23652606c0691b1930260348d90809b160c0264c07874238da4ccc5df133119be1c1866e980b16c4a384c03866e4e225d2c20927812d463c094b496930eec7024acb974a529a523c6c32a0124c61c49172921f0814925490d88124d8245ec6c31179242e1a19190920b03a43f04903817239a2453cd1b072d074e0e988a691a71acc46947498a120f343d947258d7e0d2a391c7250e921c8a480c0130d421d949e1938c91ff0dcc1b7862326c523f60e480a123cd0a4e1498d4891f71aec2f448f79bc637f43388e3c8953175425448f587062c4a479c209040e25aa160c2c1126123b62ae87030af923ae2e383c291cf10247e048e59c06100470448bf8806103c7ea46b78d6e22fa471c60104dd23863c694e491bb1afc19648d7a0ce3abc81a84671d41234e1cf87830c924b5a45fc4db148d219e2509228831f12840c748659e46142c7814841841a50223fbc5c126fe173488d479d867e0d1458841db908620cc251843d03b647423a5d29510e1193626684d70b7303a424d45b7895619249f445b38d7e1bc22c9c6bf2599150e0fa877889db2d2474d44e38d7e0ca2253c30b11be1fdc3ed80b088e7171c2e1904488e306541b743ffa006100480b43d5a99a0ffc205905287a716142c184ec87a30e841a343b98972083c90743b795963fb481784611d350ece95183b3205e119c74d43b58af247cc1cd43b388c611bc75543a98e8614b2188ce1f1c5e118c72041858b8e09820a9c7650eb61bc2058c5d502a5007e7a590471e5a143483c401d8dde00663b28746802702c4482801311c6082400c849d11da1654437883b003e240c90f88fd030a00742ba4185876a424c07483b70936019c472401d803a0f54487818511ee0e4484983b50162241400988e30412006424e859510de20ec476801f1206487c47e80e9076e126c48587870ece19143b690a310ea226435087470c52239c33241858162241400988e30412006424e8595003e240c479818d10e244341be928311c1007e05889050026238c1048019093a1654438910d07aa243c1db83b923e6159460788f6803b23ac47682bf1215004e476890b0e960f54487857107aa243c1ca9093018e061447e80e9076a0edc24d801d11ee15a448180b1120a006424e890b0f0e164c43788610eda007c00983b911fe229c480854303de05549e5401d8422007c00e85b70026489c1438571018e05545fc4185803202c41d483fd08f2133200cc3a90162241484983d5121e0ecc1da83b716a223f4253801911c615a4481843d205615c41de88fe803302c448283a9076a424c1db8b5111fa129c47680e30c9a16041ea890f074616e400f8019076616cc1dc82090b2a21bc41d847f243e0f44481890123e615942718c7305de23fc0c2824311ea0ef43ce8f4906223e6a1d4d09311f60ea41da83b7098e2d421d4c0b1120a0f5448783b7077250fc1d4890323e615a42b288f711c623fc10483d30b290ea6058943f11fa2414476921f107621bca42890a8163424c1ea890f0f1621941ea890f0ac2240c84983b5076e0ff41d4847307aa243c2b08903212623b424e84c9121623f421e921f107a20e443388e3016218a4420847090cf0f542b7890e88e702bc1ea890f21261e2c2398865a36e23ea239c3d5121e15844819093076a0edc1fe847307532d442b588fd11fe10f41d4447387aa243c2b08903212623b424e84c911fa487c21e883d107211cc420c3bd0ad623fa271c3b70772546a270c1cb0a590f561ea862f12150f5648583d5120a424c27188ed0c961e042c084e107462384106948723b621bc4388881112e302438d88f3121a0c0c17f932518051d2e15f88ea89c70ed41db849d09562d4447e43d587aa238c2b6871312161d2c31788ff0e2616e41d983b90d5226fa270c3b707721bec60243d58e261d2c48583d5120a08243c081a50e260edc1dc862f092221c444b8c0711ee47cc2bc43d591da0ed41db83b907aa0e0c47b91f309c623f448582c509c22372271c90311da10f446988671082487c251890a87ab242c47683b5076e0b1446e83d511fa13862648b5087ab23b416288dd0c5e192c3bf83b3076e0ee42c391cf0946240c8f988f710ca232445f88c710864b7444c918118121994486916b11f6100482243d390e2443460643a987660edc47d83bd205d02c646b83a907660ed41db83b90ad6158447f8903077a10f48109033205a3a5c1ea83d30c5618b427084e3016e02c487b4c0f91fe30366df88f29817083424847d182c20e843e8928298130ed41dc86b50d6623d463989009807300c4804c078706)))) (q (q (ReplayFast.packedGroup 6 0x33ac6298d6922fa0ec408d821b012235748de889e84430b5c995876903ea02ec1ba8d3b00160884021898f1b6908866d48d7705ae36940e98da3190e33ac6298d6922fa0ec401d930b113e4dec6e08819198e42e46a08251250a199c18482e883a736a416b867923360ba4008822706924a2c35285710e7e27e432e8dae817734ec00582d71b4a07b40fa84f5039e074c6d4935f1aee02ec99591c1044209141388c1d18ea009c6d08c6b0fa71704286879b881e306c44f427183fe0b5c0f6932b09ea042c8e98271187e1194169cda1187109c69af81a701e6249a110c1ff03da042c16040bb89ea09c416b9385190e024c9958c528127069c01580931b46046c1d882d71aba088412d8cc704320a6405d4221a27211946b441d389ea474c00582d704d244e411182a311ae0b5c374835280170b5c6d2858d0b160b4c6ba81d326be0c0c1108c6509ea334410d800a89eb00ec15082288017162c2c682d71b4a0b4c6ba81d326be0c0c1108c651a6a046c33483b11b5216fc6bb84f50faa184c61980271aba002c04c93291a65184e99582d68443162c2c682d71b4a0b4c6ba81d326be0c0c69a811b0cd20ec46d485bf1aee00ac1108cd10436024427a87d30f3635749958c3289eb162c2c786110c26361469f42218b16163416b8da505a635d40e9935f00560c0c69a811b0cd20ec46d485bf1aee474c6998093044234b4a34913926da0a8c1338cc51a7e30cc10c8049190108862c5858d05ae36941698d7503a64d7c18191d304410b4e0708cef060632320e9c2d704d2089c0068e0300764e8c6d291391c0a074c1818d35186634b46328d311b2a0ec408d850f0b8e012c1e1881905a634fc27a8cd123a6119c69942d38b16163c697822188ca34ca0e9c2d704d2089c01d8da52272162c2c78c9918ae11bc6578d2f08ca327a0c3c091043601240c340e183a607fc0fd81ed03ea0b4c17c82f701c231843dd40e1996608840704c61a6be13a6374826906a50b4e69d81d303fe07ec0f681f505a61eea185c26f22710b5e0e98d8085a74cac18584e905ae07ec3b782d3238208ac197834b061604cc8e08db71b5209146d08e05189230be61785c11ab530be6ad8c239aee103c60d9377113d1dde220813f269d0b4e2748da905f60b5c6298777048a096c663913b190e03cc4b28d6928d20a7c1558ceb1ad60acc32e82d292cb03cc718846527091dde17d82d7227245ec6b9877689d30bec16b8269227644e41138d73001a13a43bbcc871ad611bc6b444e983f61dbc3a186e90d4a0d3c2d891dc861734ec654821d03a636240708da51a2a0ec408e93a3242e35c49118c2f22760a7c6918cb718c2333402480250122061e0c384e884b3003490342218d82349a0e9c1ed04424e8c0ff81d3061625940858259195208849d182f31c6e30ac07981771235096664482210eee1da43b08c231a02097c12c4c23991219e40f68221274607fc0e9830b12ca042c0fd83310b121dbc2c7832d215a0bac00882270c02363c8458d9292cb322411083310ed207ec0fa876f007644ec89b82a1044e324c1ba825f05e60cb49868cee8617074c644822127460cc43b481fb03ea1dbc1bc82fd05e2323433c830b007644dc150822706ea097c871430b984607b419881ff18ae042c0798d911235074e0f68331191208849d1876903fe07ec2c681f50ede162c01f92230a524684196924506e60c2c1788c2b196a042c62e80f312ca255c4ae896903a6259a65ac5290b12162c9b4430b807e488c294924506621dbc0fd832d23424e8c2c4858b197233bc185936903da07fc0858ee4991307ec198876f191208ac19687610de242b2644c2211c5a0c0417a82ff1912488c65a8cb90246072c8a24c899a863222716c221198e350e12f85dd04b3089c006823e844336a4070935f06020bf471e91c1198a4cfc9a38d4304420aa41558c871b82125c9b78c52844351a46b4840126fe20843d58221066238b412c8c529c7b0cc43b781fb04560cb43b086f5215938de677913b18b935ee17d8ece84b309640138071268235ea716cd27196605dc6294e059c0a00bc0148c229c0b32640138c389c0716342c78dea9bfb07ec3b79127244618049004deb8bb60fea59ec3351679378e538833f13ad36460ff81fb03da07d46c84db99892100c6ad4db18066053a6d5c5dd0c0d369636080e09b3316342c780809b2b30cc2018d309acb19746b24d918f7631240bb8ca89b1f16242c7860109a936362c6858b022e046c2808da29b0b34bc6994d8183fe07ec0f681f50f7535ee02493469083058c4204d6b9a0a0bec6e04d678b6a18fa6b0c43721993576024804b268d340e6ab911f19e51c6668189a28d2f454c9da43578cd6170c38c86110d2e22943f1811506ad14ee29d81690a79354e374937c9aa31af43784d4b831a4a0a6a4c52508713516277853c9a6f017c8114d298bf616ea690c7872391342e0558625050d16ce3c485b29a0308ac8b785dd238133ee07680208a970634104854a854f027c15346c184d2449a29dc53b276a1b0417542d385220b4c14b44eb823613aa678c7030e8d059655f8b03160a2bdc0b28b0899bf28545108a2b02ca28ba66cc77f0c5e49fa669c76d0ebe1bba5c9c51d22cd148602081250a42055235bc5df25b5074e0e986b68027004c5c94cc18026) (q (ReplayFast.packedGroup 6 0x15fe005857e8c27002c34545f980161e522d4c00b2741169600592d88b1f002ca24458d801650d22c5c00b24dd162600593228a1f002c84444eb801646aa267c00b28c112d60058e1a8957002c9d9447b80164862223c00b18e10f4600592a6869f002c90d430f801643f2169c00b22dd09ce0059128849f002c634424d8016433a100c00b219507fe00590c283f7002c3bc41f5801608020f6c00b286a4ff20c4cca30de1060600581b5219505160058d3707ed024e72f825d1b95002e0c4800b08d60512026c26b22ed002e00581890776163c2c6809307fa34946b79331274636a2005c1890126002c0ff81fb03da07d41268d93084610b46b78da91aee17040268d9d26be3874286937f1032206c85c87970302470499587bb049e455419e80b0830336d40c4850b0b824dfc410881d0f72221c169404d849a024c6c9842d1b52108c6b78c190312019400585890b1a162c26c8db71b12447c6da8ca919fe00bc288937f04e619ac40c8821103a256c08a87b9110e1b3c0268f7f10d24ab40b08205180249540c042d38312144401781330776002c2c4858b09b2435464d852d26b909ce0c48db7223e36d406e8cfe849b16242c7893883a7015413291d88313356c1268d930ec2074c3b78d5b012609cc97586ed1b52163c2c58d2f25da35bc6bf847b031245dc133866326b62fda0c4c18918f509ce6ad824d1b5e364c22f8d7f265211b463d424d812616242c784290999074e6d08d5a8313162c2c7846d08c236bc6978d7e828b31ec2c5858f08ba4dd2070d0d1086103762e38d7a812703846c0809301c203748938d9081bb3124049800b04a626aa049c09301c2002c0fd87610ede1bc4588914726b60cb412f8da88127024c0708d808127024c06e8da91b6e03840ff81ed1b3a05146c8803f1bfa02341e481c90216074c4e84145801616342c589c51392136c4e34093989203840ff81fb03da07d43dd8db71b3a03746d4852503a614a470280e10a12002c0498049049a32a46c8811b0969024e07085290a4a381406e8da903a6024c28483b10016162c2c78ca91b224d1c08d8f590096051c2d485a70b4a17143d88daf0f2621243c88d2f07b613ac2238d7e81bb03842f5935f04e6024c07085eb26be09cc06e8da11a1d037607085eb26be09cc0c482d31b6e03748ba8d5681bb133c12885eb26be05dc6ae802700e21e9c3da800b0b12162c08d814501ba06942de85770e7e36ba0c4c3fd078e356a06ec11b076205dc26782511aba009c10c8d770016162403887a10f4e1eac85c87910f6a201c4488c8b241603740a283d10bf20c3c0c486d111762782169c0e10bd64d7c1698273899e36dc62481ff03f607b40fa87bb1b3a09cc92440e181c209a412d8da926be33146bb834f005e1704255850f1b6e0384122826926be096c662834f1b52002c2c586131886143458e8b2715860acc61391d3087a30fa309cdb70b8200bc611450f81c20914134935f04b633141a78da90b8200bc1dd8d771b4a143c6248d5d044214446c6917d12ca45c46dd91d50b6a2b4c6c5809919d5143e070826926be096c662834f1b5217040178d77095714241108c48869f0d3c2558ce303fe002c0f694690542042c79f44ab98920384134825b198a010c6d48d7726be09142c5858f004e35742558d2f079a14646bf8d9d02360262255c0e104d2096c66282b31b52482c3ee87e701c209a412d8cc5056607fc6d4800b0b1207b42c7946915822b14563828d0cba12ac3fa8d971b0e134c994810a81330ebc10c809912bd0d3e070825b04d233146d4800b069e4c2c6b28ac7056613d466b434f81c230e40ff8269001607b42c5858f021631ac1a780f31a5e25444a6843d1a9d0d3e61c8c6b1b52002c0ff81ed02163594079895485af0a8488b41d387fa36640e942cd8b621a9a0e9cdb91add03860f681ff044e00ec08582cd0017184c00540bb84d244e2005c0e105ae002c1348227001a4764662400b85ae038405d800b0ec21dbc6d486ed198a4d1c12d938322f60d3c18d81d281c30b5c005850f009209240709469227244ec155829f04d236a46bb8c7b1b5e338c079845b8cba0a4a070c45b04920b5c0058da51952009c05d80e10b1a162c6da8cff1ab6171c6ba8c230a5a36a4a0c826913e6338a287c2d72656312222dc2d71b4a02ec070858d0b16116c6838d7522f9116e16b8da51952038428785111a050886125879a83a70b5c6d28ca9017603846158d6b092e317205dc2d700161d0c22d8d531b5235dc8e086791b4208840e991a11b6e4cac9be86a91c0a1b3428486671872170412580ba8ccf36a41288c2e88b7038467f422187fa0884138c525078d0886005874305ae038467f8d5b1aa64cac6d4840f1891074e00591a1195102ee92b83c2812714946ad400b81c2002c0498db7223e341a049c00b05ae03840498d0719f24cac61580bb1b5247040e98da119e5074e1288d7705ae36940708c8d004e1f4a05dc2d701c209a489c822719e600ec62e858b0b1e11bc6828d2f08ca33da049c00b05ae1da40fa858b0b1e02ec1ba809304d244e4113800f002200ec176919b0b6a321c6b4845b08ca362a049c76903ea02ec1ba8d3b0016162c2c7935f044202bc30981d3008651a41588d2f131e362c0498c5283a74d7c01586131b520b5c6d281d31b46) (ReplayFast.packedGroup 6 0x3a0c14e8ff09933326414e8c9b02ee14447114c9baa723c6264ccc9302ee14446e64c939c9e39642318e5285233b4c1488e54991b3d9c1488e8299131adc1fb4c6998d23c1c6f384031e1d31a6634840f08023782635d51d145931a66ef84091dfd2d3636386c30b75262625b898895e718840fd4989897225fa4a9c98f0de522ee5a6904485971b8437381fa854f00c4153429b99da426a14cc61b0b75089600d8170817312dc4a940b59312253a04ec72f0e7607ea011c28d004602d404e80b9044a445c0078e73050e0a3e2d78606850722ec7fe40b580460a34a348c71013a39cc05c93af04be09a41148af3001a003c00882870b5e188c14c8c69016a0a3c2018c6b07f2456414193d505950a66638809d05360a6475e40b98172321e01a828d0451320615f8abe81730a3c04e8c71051a51a464080b90169320614d82991d3e375c2078ec0851f008ca20409d98e20a34114800f29020274638828d0452003ca40828f053239ba63dcb35066a275a63ac2bf159923fe47f8e1098d7401414e8e8a98d3400414e8e888a73017c29c4c6583d607f40894c5d9862333c7188d3c989330ec9d64c3f9bea3e0c2078f7692072bf41ba45f7a05250ba05cc0b9053a3a4c2078e888173407420790008127328c3774023851a088c146802318e2024c9d7945d242e248a049c0b9012617dc137471d8e3a3ee205cc09307fa0a34134826728d231c405c8229001e520448146418ed21b443204c1984ce09a421c4923a7aa4f2a141c283050e0dcc2da82ea920731746348c6512060a447b982bd1ed902e604983fd183202d46358903053a407415e9000810747a41144023851a517414680230c0209a49d7809328d244dc114940727aa00440418e73187e359c321914722ba0bb41934083851a342c65683b2804717dc041828d28d2091404983fd0046034462440b59c2a0a746e54023851a51a404983fd261608a40078023290231746328c69017202d4481ce93057a3a2205cc04900de1e8485c80b90566240c49340b99246482c05c8e9298bb0a3c14c8e5d1ce2371c15e8e6a836b31747474083851a51a404983fd010606d46388c499ce6342c6248c1985360a646eb8ec11cca3a7c15ecc19057e0af2638c28d226d06d6041828d261608a49ea80111ace18fc30d861706ea0bb40da861b26160272635ce5f053a3d1a04ec09d1ee131a679a82911cbd31966f982911b9506d61b781b498c343241d940938126236262ec0f701e6383a629c2ff16212bce579829b05323a1a61fcc3f051e0a6473342cb967e314c1658957066a252a62bc1771e55314e48d82cb13c5024e14687cd01252bce73c829d1f79024e15d828d28d2024a04ec2911d21024e579809d051a024c7398d0b18933a5414e8e8c8127096c0418af3013a08ac146863f0c3630fc90b947f18920a4404981771c9930fe73c82911ec52bce146946915e6041c08280ff0076131c1158239051a500c0fa8c3f02de310a624cdf302ee3b42621d195086930fe5798105176b4c9c21a4af3851a46fc146946929712526476857492130d0c9f148ff82ee3bda04ec28d013a1f3612f8222813b02743e6829b05320a342fb82bb1bae096c90b829b05323a1c4a48e588f9b027414686430c7e186c2fb93d522ba06d490b93ca836b2ed415f8c3e813b0a3488b87cd020e041407f84c705360a3c1158239051a096c985809d017a23fc0f781b5032a199c484947e91ff00ec14d828f045608e414681f500b230ec62288ff28fe1a2c484cdf712123daa04ec03b05360a3c146929b01a623fc04e80a11ef62ed415f8ad7142a30fc21e838b1a2245745794bb5976a28d261fcad10702285261cc22b047207d4622850e98671e243a347cda6de30cc14d828f051a18f421c913318723dbc7c48663176a28d410891750f9a15b4a1e4c39851a043c01d863d19d208ac11c809f11fe12d40694bb587160e045da915d16bd30ce14691bf010630be985810e97f731140fa426584ca2fea615c7650eb61bba613c1c5037607d2611c0272351307600f928e98371024a3d4c19857a0b2c6fc4c0182e207d25fec5cf1e852fee02a94de97ef0b942dd4bd19946093a5e7c49b09a5033e01e80ce9787162c2dd45f791b2020c15d42bd8092173c12b80290b8250cc2fb82bd22bd24d602485cf12692c9e9878c7e91ff4d8c04f85af11fe0a0a44dc89b170524a6169824291ff0084121819905be23fa492c1230041247628f8bce9233247449289190286245a492c13b027e249248ec91d129e04e44944b1da3360ba40b38992958b02a40fa4ac3948e451a560c0170a0d2ad6056802093e709fc31349c7824e05c24d5c5af0515264e46e832d0bb2180a4b2c6bd27ed257e0cf818892a311ec175455b8ab6150a4a6c19d1287066401049399c8241f47ae92a91bf114e629c9246917738442019002910f4ef41b8486981d6039426a4821866a264a40ec5350a9e15443ffc1fb00163ab202cc05d00b207d23f3c51b25611f5602194d8892b128c24a47d38b8e46923ddc2570b9e306a3dcc2fb1efd1ec62888869226a23aa3cdc529260900ce01982008f2f029c0fa47958f2a2ad455947958c6650e23bcc52505b9002e0058d368d6f002c35b476f80162f0a3b4c00b17a11d860058bfa8da3002c5fe468b80161ffa333c00b1285))) (q (ReplayFast.packedGroup 6 0x65e0cb87109ab7162c3534d5783f20932388c1f30a86065438848a7914e0e72169c23905a5354e9d68d5286cb1adc1b24d53a2a64b041f946978d2e290a6a7c1ef015a31126a0c387143134fe1c08a189a7b140c00f4c0186ea06644a883708f3b0e9c622802103ea04ac19744058e4a1bb21eac30f18010d16a6683d5204a101482143418f3a0d141a089e4868b0d1458846c58d8a17a2270c57909c215ca1a2c345138134ee1d281f496e72dcc69d8411081a3f2a69dce010816382269bc1ff07a214b269ac5af07f524d60128251126934ce19081709a6330ec6228d149a5f0fa40104d2d809601247a144a9875a12a2694cd291d1930ae615945b0b1134a6233909e9a4f33c42be4d23a8860fcc9d692c09a37290ca2193b49a2b17643654387870a0e1c51c4d0f8d7a05c2683c14b1a0b31dc9c04d018d920d324ddc103137524ae105892a99ef2d341954cb383162faa46ccb4d065d008e01188d88e131c343848d28857701e48f2402380460aea64fc1f903f526ee07e81ff18692686a6489a1028626ea395c72b0b4931c61bb8709196524e688781b08ccf162c2c6852c8627374c1898ea285231da431f40238cce31c4011825f00460a349d79407021e505449c84c7084e0ecca7890c9052124e6011828d282a264c1468023282a24e464f4cef8eda1d7c37848a18bb650da164c70906ed0a763b28cee85230a340119415053a485c14882c913790a76954829d1141320665186ec927351fc49c8c8099e7466437786bf048533be3138b4c990f31141a64023990e008a675c70f28751c463b48710999f01dc9bc4cc783f233ba2c7c58f01a532660cc81f5024e0dda112c015044910ce09c8432991b465c1214bd3a1be33b25b3c58d22c52d165c28b030d1a2e0a507cb67168a2f4c58b49f799d625424d3c1eb03fa042a484c00f0451221e50789a713ed1cbe91e91948c6b162c352436580160fe2123c253048e37c215eccff0b1e068a011c2bd09ee008a164ccc702ee0a7472040238c6a0e9c46c8c71021e0af4a2082bb0046426c39782c904de33b49a886c919510b261d388d927aa501c08782bb00460a3412d834905920d941cb9381096a122426687310f1632221b2c3a71a021a241b292c114860fe2397c2bd288231c484d88d9280e18d41d393d5021e008c146839d07324e0425a84891d5a0fdca2186c7176a07ec2ce84cc8ccf008c14690ec8c6b0af427b88d918e24f5408782bd28820aec011828d0c6a426c993826f0cce1cbc9c081fd0912509c26687310f161ada397c3970e0a346c87d8ccf1b7a1cbc93884810aba5492397c229001a004495a83f68ccf0a3401188d9021e199c1cb83a50e0a1a24756873d19521adc1fc86bd069918d615e944118e223649ea9407021e008c146909b07320e741d29381042212d424480e5028a0fd42d785b10bc608a4143801105d60ddc38784cd0ada5192319d32721350af615e828d00460aec46c8cf318e218d4443872f28d23204087947f12124e040e587430ae215a44fd88d71cfe0c0464c863317312426a3f863505760af4137802318e22364443828d19e64f541cb8d1b064a24243c487430ddd242615e8c7119e632044848c8c857b0a3401182bb11b233cc6388635110e1cbca348c8107fa096ca3f8d0503960af42b8813f19ed341614682bb0c6a0d241648cf318e2221c01188d9074e4f541cb8d019a360c7c654472f874e4f54397873b1ae246249c381fb072e346c675c325063e09ba443c635074e236415d8c71021e131c26593d5280e33cc011828d0c860e641ce938101ca34041378ceb046e221c1bb83250b763414a1186f30c4e1aa42b384549a0b0b243c781fa9a030e9c011828d0692096c164878f176a0ddc18f81fa976b1d941b4832e8c6b236415d8c7127aa008c5da9381042207f431a87310e7a3414680826e9a0b0b4c2874d01804618d463888d9176a043c2639381051a51a43a180e7069a10d463ac279271918d614682bb18e223649ea8bb504224e040fe946901ca320408784c70c8618d4137947f0a1e16bc22b8e7f12732cfc19a8c748c6b0aec6798c7111b24f545da825b07fa0a3432194690046072c15e8399190203c4a3f813f1a020ddc87d8ccf0a5a2e7431a89392089340663888d9176a4e04146864328d2039450983b2976b0a3415d94691a022ed2681c03f29a1340615d8cf318e22364011828d073a0e5c9ea8d1b04b63404667946921f60ff46de82bd0a5a4e62680cd6701052ed65da826e99ef33dc5cc4667a80e4e04108839303fa199a654c731195133fe08380ff03e932066408b0e99f3290c96089b499e733cc1468d0b18e251a41d94cf7857e2b62679c28d195933be5a681fa99d71d941b4832a910f0e64170888699c715b42694cd780160fd2628c3f921352f6e3c484ce968f3144878453ba1f614ea098c13100412cf65868b3d13c12c6e30b87090b7527c65ea89f117b507560ea86c50b7527c658d89f112162d1a668c30116212f4e1198bd2999b083448d42bd999a0a7415e4ccfa282020a662d1e306ee32ce38685ba857b32cc6628de9057a3c22666ccb31cae370c15e8e4e98af315c7204cc7a29e374a662ce57053a3cba65cc03b27b132de09f8cb58d223cb2319c6331936324a659ce49053a3b32657c3d122c532a639e81fa993f) (q (ReplayFast.packedGroup 6 0x1d1a81ec00b03ea05140758020836b06d407b80f91b952d9e1d28b6723e51e5e00b83f88147028c3cb4f7f869e3dfa81dc411213531be1f983f50b5e31ba473d0db1d0523961378a52917f239c45f88e49ab707e46ad4e019c0e38047e45039804635da206c6bb081931ee63d8b02a06b12140fa4bfd8b9a2ff2819c1df0ae503b60b680eca00f3fec80384632025371e6e282b31b8d3da61598dfc9c03100c7e940ed81da3da20aec15d124d37269f68b0297ef2fdc6e448e79f96239c7004f8d85f63e326a7c329064e2d340fb86191a9d2ebe0fb8d4e93c32c344f08343175d40be5508a9524562a9a816d15d1a22357276bc2f906063b5a48bc7650bd108261078209122d40ae01d9444a0531a7c2dd5027819203046504d9789c60cca5f7c8dd0665228645085bb17de365a811c58d09fd12a608d84a8a04309fc2dd500589ee3f227f6c0a10502189a278cceb0af10cfe278852c86670ccc19f4fc38aea2d9c4764bc5978a3f347e18fc48e331c644f34059802e0162345c9fb1aba115400a868a94c3131413c433f867e29827eece0b261e07b211fc2d3047d1046a2184109fb336341754fd583f612ac32a4f9b84aa38fa0afd14902bd3e2625585ba882345641f993ad0bc60cb2206c6bd07f1102ea95840d1c7e102c70f440d882210348214f7fa42616ea7bdc015002e41440054059802a068c02c4699969a0ca2349c61f0c4609320ffc1ff21090ce634c85a70d250cce19989c106722bda7bbc05923b13dce37286df049e162c35446758cea1ca43544ef38bb6181a5dbc12b06e92e866c682ec94ff0bac87d8ba0817312ec05c45f194fe543c2f88383946e2d841c18bb698d7276c9cc8c6a97632e0c2f88b8096bb2d741bf8bb0855f12ec1574e4d8f8e0082591c4b709462c8a230ce4d08c23bca7b7ce6f0bbe35927b5c6391ac9065e0cb81ce9eb31ccc3938cc68a8f06342a34d6b83de35aa77dcefb0a593d2e0cd855c998b06646624f49a40a122a7a1c3a71b1a49ea14ec76d05393cd6176930f0b5105260178148977f26b45df89e28943128455c4d8d824e3632148c2910c853c060ff815498cf1c9c1698c66922b1e3448a476386a60d2c3c686bf0dd90b3e3f982ce867f0cfc4d646ef8ee21d8c3774a4b94962992745ce97033d2f7659583b28beb17d4745433f867e2f72649cc931937326c233846f1e013b263b48ec89e5f2bcc2294f1b82aa3c660fc81fe8ab7156c6bf4f0fa14e19e469dc12b024e34ec1744f039c06507a77dc5510a0d273e579845886670cfc19989ce9497292c587486590ca3c6a769c7890ddd3b3e67792c49d9b12dc59f49e993d22c5409c8a3a9d931a8431d4ec38d523b06987858a95e718745794eb389f62922436d4ab10d93abe01b898e9d5b15342804bf98f5a18ea598c21117f12c9659884a11649378e6f18b029a4b349498e865312093aae136863a9d430d044d6941b14f93a7e5ed834a9d3b1a84379438b87162c4a34ac1230d293a5e311861f05953a3e1d386bf0ed138263738e089d1b28ac90e8a149c3b0a3c31d45f58bea38745d94e8b9c3a29ea744c78901253a1e2409113278d39ee3c686ec9ce71da431d4e718f120622737c075198121b643681fa9cd752ac22b84550e160b2a734c78d09a5386e70d8a349ccf458c00f4b2d8af635d429643dd86d60f741774a75965a29d2732cc9103be360a72ec5b10c0935963c48d649cb707ac0e74e5389d618fa71ed0c525ed38de64184989c5b1d943b385e89c3b17cc2f78a7c9c3728141618a1485231ccc1484e0f969a3282705c52d0abe141a69ec5091a7938263708769033d35ae0f381ce86af0be41ab433d8efa0cf2298c2050a610b4601182d0870f0e1c6b547b1805e1ec2602c5b518090b3e01182ce85ab008c16a4cb9854232e2468c20911a13816151933a8fa312bc8e242d384560b4a118c2050fa1086610c8230867b0cf4a154e038f064aea298c1630a6131660118c58963f0dfc58f44eb8c2a13aa6fec2512865025e01180969bef3a0c2308fda8eaf1d5c8228ebd08d641b25e2cdf708d22f126fbcfdd08ba3f9a6f3c02117e306645f84de19a2235d26e0c52d0ace141a219c205086536ee0c59282946728cc5d84db9988a0caa6dbc55d0a3215f26dac9d7027228a26d7c03f2121299e1a08de314cd28ce5868389146536a62be85790aa214b26d2cf871c8641fc8238e311ebd07860f090809b472d341964da18a321572433c9df13a627844de886713b1367655f8aff16162c344338b0487530e4446783a89b330d0c5cd4d978b1a14fa6cac29f2979364e13e83769b2307e41274d8f9f7a3edc2348fb097e32fc41ba4d8d825607d26c5c1f90b15362633c86a8850b006c0ce82849b0f3eec12b8dfe9a2b01242e7829297ef38042378e0a947f28cc586837d16b908ce50d8233147d2f566788574941f283c5ea4bf184fe2fdc1b948f591ea2bfa5b1cbf116c50b9613e837305ca30d2520cd1503f5289e61d853e94470a8489f86a887ab07e41ea4233944e29041198a229b0b029c1454d818afa153c2964d7f87a21d823a5c7810e96166a6bdc6bd179135de9fc8aac9ae3042408081f483ab07540fd4d6fa886426a6b5d4f9155d35a665193a69acb328c640872703f535760548454847f016411f4b499692387a388c3690b51) (ReplayFast.packedGroup 6 0x3dba38cc2150992042c9ac942721350e0e15582ad06a639bc033802d213600b4a3380b527aa269c1fe833105464d641c18215099205121c1c78f27aa12741fe862926b213347bf80e927020e0ca878719100a17bc7814e6f9cde426c0164e6f8c723b8c0fc86391cde0d326a9c9fd1e7e1a340cb4b559486354a05ac2ab016a0b020dcc1f90ed102d6134802d081602d41604197a33a25c205ac02d21363b14016908f016a1e341fe81f9212215b49a7821316aa134476d86bd037102d6016908f1d8a07e44fe825b05460ab48488f3f16aa065c2b680b49d8b00b484d86391dc63b141a681f91ed542ce2e99466816b1a3c05a509182ba519a847c02d07fa135c2054fa7978e0d327cbc51b26313e561348e1c962f07e43684af9990a1e72275c1f904e5016e02d80ee805b00b457c8b1706960e9c2754de79b0602ac6f34f5981fe4a7a58bc2ad162d3be669b82bc962f2be47e38b17021e269c57c8639005a131c77c86e30bf6093e32a824e9df3269c30292c5213d32be0fc8cae9deb2d34170949122c92c5e1608af984d200b204ec1f901392bb657c8b1691473b2480d8f2d05ee3eb205ac0b50d1a228c576498993123bd480a82fb1f293bc62d883fa95f3270c588948d15f125d684784bb096e25d2764cec906060bec7cb4ec99dba0be477b4dc189fe007a44fcd371b811eee0078226832f3afc72180f31b4900b615582ad0f763b240cb93550c762d5430d86a90ada00b23ddc2ad1de23be410f8ec91c0a065c9ac863b262622dc30b87bb2522227c08784cb2566402244fc9d10ada158c21a8439098a4d3c44f878d25c21bb435e82792046005c0aa801e913f4d3c2208f3f069a27f4852943126860fea3ddcec92626065c3dd810f0996372480447bb9d923be40ae8f4920363d147088ffd202e3a442df80250f76227a182c1252289057679f830502b93be677c819704b61d8a7a4c509011a4932791c78d19013be611582391d922d52778c763032d3b6e2ce8e728b47472c2d14ec99d92065c39f87629d93065c2b581970f1618e476490cb06993b460338f589d9301d49818c809d8b0e9c737cb4d0da138c66b483529a0b4f5468293ca832f0a8c15681969c1300e4878887f02420dba5aad35526b22d547554ddda1e2341e997811f024233fa67dce09069930c676086a697772eec6764b5d9da23bc477c8ddd1c623b125abcb0716ae0df45164ab5807e49124c4c9891db60c0c7d3498985ee0be479142af93120aba4bfcb4d03d736f48a2811f065d065e0cb82ab1cde4f540f5897f124615f24bfc03f02aa0494848857283d707ac0cb82ab124639bc9ea863b24264c4c2e9900883d7065c9ea8e6f007e341c0a78125212215e20cbce6f19f6065c73782ab06620d4c1a6825b214a3cfc3bb8f48832f0aac7378ab516ba25fc618869d0dc21b9c45b8ec903d6065a7a4cba313a2287c22084391fa212744204ec9a6b24d545aa4b5d956a0aac737897f262618ec30b929116ba33ee4e88a1f0582110421c84351fa20d24106849d09a60f3c2cd8ee507c221cc5d1885d23d92d7629684d9119e0d4c1a6825b148640249598b5d0872127422089fd246a2e8a4bfc97f1569317650f844110822e8a4bfc9d1087210d426983e512fd2ad61558e6f19f630c437086e71d9200b655a802c98634df43d68353069a4c4c5a6821f04b642ca016c239005a30c462e48d98f5a23641a64cfb9e9239bc160821f0a5a36a467d89d09e9339bc01f91c71b7a053c08f931321b63d241a650db865e1d9424550c383e207a40e750798872122421a4d05829605346824cfb887210d467d84d286ef48141bb4e6f8c72430c1a687891cde320483c89a7021e3dbc6b28435193a133283cd07913a143560528caaa187430c1a490cea1a3428c0aa8c4502460cba867c63921972d341d387390e5a019c0fd50c58d2a0cba861c639074e0d4c7b784351f8d38260338cc696c70c7418f90890a8607d25aace090d492ad61d285d291eb19245aa45d391ea2d8c2e948f591ea174a4bfc14d029632c455a497d81d6126a157c2af12fa128c4bf50b58c962212859cbaf065d33ee5788ab481d703ac67d50af8ed23b8c0fd50ad86361a1281ac25907f5296625b89f88d8b0b848c2467f8ebe17a21f6c3ed0d8914e6325864914b1070e1698cc08373122429c81c3003e06e404645f9a71e40d21b2c1d50a7d070e33f902106ca15442fc41b9838606e40fa4cf599ea3c9c6458ec6a14b290c2ac90d2a147003c98340e181c210e284fc5d90da1424e0568c3aa1234d64846d31320b52ad61f2848909022ad2845c4ab0c0942260fa836d1741420e622832e96bb2d745865079887210d41f184d28ab315644975073a4e6134a2accd11119d04b60968558a0cf13fc98790229fb33f64832c2e9261e1dba7ecc375180207c49878fd8a0c31a7c39386b7198113ae275863a83ab1d943b6877103a934ee69d82ea971b1adc2dd40b981722e32820c46508de4192798cabf15c60d0c4de4f279e624104793850b1e0d3f0e1fc8481002e3f0a82dccbd0ab90cde5838b39066e2e6a7fcc46908be3fe2810c1f103fa0d927ccca9523022a82631c44b169930c661880f318c53bf63c293f10f0a1b4a76ccefd06020bd476c4efd9dfa0bcc7cc434f869e40847bf505989361c3c88450519896)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11bc6e14e239fda0a041584e199c4638642338dcc89e7006c2798a268a774ed429d4eb783f21da205cc73f017138e630084389bf732b431f885918e1350634a895087170e2c6a04cf590565172666c74f1d25265e7638f27132e33d25c6c20f19992546847895094074b8c72947698ed22e3205cc74501710e16415864286f70e141bd8a0297c733ac18f910090570aac07544f189e20e6a098c131191915162c085850b0e2f8a247ce3901e63ada098d4d7079903ae075873f02610a663508ed10699064e6fd8fa91e6e3d844158fa0826303ac75580eb0a5203ac09882c1043e263a098c0eb1d5603ac5fc90730582180497c935526b20a6498986870c520ab410f8ee10ada430c25781311742080c0c98197091e287a0c9cf3f032e0dfc2a241318c02064c0988c8d00f6238a770c2c1043e0ab40758bf90c0218ec30b935526b20a6498990731dc2298c35f8e8f1c5614cc48a848b23353b865fc935926264d5414c81930c76431c2e98f3f08823b247728139066a3b820c9c6bf149d04c628d819b0af235ac0c981308cff1d7433f507381d600b42928eaa9d271df438d4131996204c272fcdcb1d26397c110c5c1044108c60c58230a05b44a4586494386de316c4a14eb383f617a465e4b29a28e4252075c0b901d63aca57dcafb165220fc4e24edb9bd610c2759cc4305813a1e31c8bd09c6f328c37a85fb12bd376e0528e369b431cfc7554d818a4a4d2a299c2df0a65064e86181929a2b2ebc46e4c438c021bca0e1c69f0e4e1ccc0e140938c721ce40494a23944644da39bc2490e6d06060f98180844300a411040078496001a388c7c31db50f76864902c814f029c1ee465388463a1a1abc75b0e210a5614a835687db194c1f64b31818e2cc2615c1691d65305630f94ce963b1c0c6c049f78eba27da58dc67916390b961728374857b041c15e47838f06305255bccbd1b41288e1548a228e6f197468a46ef8dde30aa395c7370e5506060f281808443173c1104187804a061a3fbc3ad0fed1c463b38710927f310c137493d8bfe16ea031c42100c512be58d9290895b12b449e893f095e2ada5dbc1ef03ee424a528c37d14a105360a6814b0041298e1758bb705d1293e5d7832a940312e46ed43819402293c1c08a62841308341044d5385d60ba4095915c9a7f2bfc69f8a969807300c25b84b91281300e49f84bb157502e6a2e80eb1e7e02e460182a30c76185c94882b5032e354c7df84bf06fe1ebc62ec2c512b902e60758c0318ba15bc94680b920e63fcc3478571269d07563ae81d4a0e7278425c896e98bb300c2b78c5c9ed700fc0aa4c5d9e7e300c7b58133224e287c4fe82b5088226a462e93db1dca41cc7f14f6b8ae20ad47b55129841e252a890c4210935300e60182c0a20b2d342dd8c830bfe08dc1f185e898073cfc0758c03056a4252601c21f054603ac601825910fe451493d801b0242097c11b88bd06de330488250cf96360dd2601d0cf0f923cfc50f89fd1dca11044d48c0310e6165a830ca271876418217ccfb91fe60be47c8511f8a164d3a88dc0b314293b6676c9506a19f03ac867901b1aa605747df511985d62fc417451138ba63ee2887c435087213141fd51058ba643f638e89fca1f32ebc19348d3944a28c45158a2f11a628d287bc7830cc9433e79f901b01d615ac04690959fe63ee4831c3031dd1406e4b782b52035408611b832c856b0ad44fe501b961e3e1e1628f309ed727f49a7877729fd3d7e6c682e6933b12fc4ce498983d240820c9c193015921661d3831f0ed103ae15580ea88c3124c15740eb855a216404c80eb005a3d7c31d878d1d1e0d2c30d861726aa22dc98983ff22ea09a42b692e108823cfc0ae8c0105d22624764813908c103ae0168f5f0c76186c30b9355116e4c4c42c809907fe0ab4021913906923cfc07590c325221f8417482af131103ae24580eb05d626227afc02d09ee026431c8ca3271a25f630082c090b30ab401684f7005a02641ff842727f648149708f6b262618ec30d913922ea0d2479f897d0f1a167c2b684c502ba3f6442c4ec9a406249a4becbcf218625f2075c48b01d60aba4bec4f70086122c4be4bcf979e135a075c0eb19061f8204cc35304d2026242ccec9203520ae159882a81330d4c01683ff048a096c1a682ad05460aac1338331008613dc867863b26aa4c4c1d38f3f032e27f42208d530efa026421b83cf026a2e8c5e38a430d920fa417687690a67425401041358d66058c42c85328133106c7218f871ebe3cb4831907f17b227bc2e78135013125d671a8974a1eb106c9da497d883625f426950e590fe43925e7c41b179d43960a7839b024222a21ffd1b1005907061ff8ffc836f07040db830ea1b7096493e50cb8022517a1b4c31f06d207ea848c0eb0931423e1d282e68337066c82d50618eba0d927cacf3f269e1104a1889fc95e32bc42964f7f8846135a7b7c57f039d3c0e3ce834c805b4cac0164edb984a1132762c057225d335e3999060816b4e7c66b402d816a00b4a7143839c12174a016c383005a0ff47ca82ad07063b1437180b5005a0ff44d3826926361b42762c02d07fa0e0c737c2690c111c666fd8f9d08063e821c1c2ab055a02d401683fd07061c641c182a3016a00b49ea83fd0c76133490980e9270242ca1c1c0b5134e0e0c016909b0c72) (ReplayFast.packedGroup 6 0xd2490290fb03260ea66ca839c83274fec296810f274e159403a86bd0d76141c00b8399164a13341fc81e90936324408784cd08f203c46d2909b03262c0c17d86dc8733131c4da439781aa096c1a68e7517ba14b42b2810f280e0e643338ca90d921b1c2838017072e0fe484d94ea872f131c1cb843487331db404b83a9065d0e5e39886b70cce32a4364839395820fea097c8d3146d03569ea917501aa4f2c097802d21d904be9ea80d52796501c108939f096a043c8ba825b025e0e4c2b784cb0ac616741cb92051cf6322435e906707dd0e5e1cc834d176a1e521c9c0d504220e4c592437786ee0d321c9d3d501aa4f2c097825b22ea08441c98399280e4e7c25a8473069231842b98435280e33ac1cb90fb05d629247784473886a043c1cc9407069a3f74474809706d10e4e9ea940704224e7c25a83930e7a1cc459284350d6e0fec2398c75069911ce5e38f3511d104be9ea80d52796501c108939f096a4e040879175043e0a7c1ca8c77025e48149fd84731e46158c4fd862688e708445928397a70210d42b98c2b07f616bc57483b2825f45d4a03825b048a03c41a68bc71696369409780b5289504be0788da508e60ff42b983b30a9a13b206ad175025e00b41148011001a0354321810f271a01d435e86bb22c60e5c1fc83ef803e426c54840d5a2ea04bc0168229001e003406a825b069a190c94b810f27aa03c48ae90a51b4a0e5c1f78f4f1a7e1a3c8554397898e10d4a6183fa825f03548ba812f240a30cc45492051866043c8ba93d5056223b410a84cb09923c8c2d7827f028a174c84d839691db4814619857c8d13519c5bc412f81aa45d412d812f0d1222a61c38f490e77008c5514689821e45d434482150ac2042c4fd8a448d130d348ba940713ea1d7419786891a162912344c023214a34f4551412f81aa043c8ba82b1025e08c62648c60825f096c8ba834d043e08c43c782b1043e0d340879175280e4f5412d8577025e0fbc2e980671d690fbea3383979e922de2118c2b1280e043c1cb859d280e0ac408793d5025e08c21cbc74720a21c0437f87052a464b02118cfff0562501c9ea810f13ea15d459284cd0eba1d6c0f4832f046212044768503119e0fbc64b423189fa126c2f48de6825f131c21a89f50aea43243ae88ed065e1a0c281812f05da0fa464b40d5a2ea4f5419880d506924fec118802d073a0e5c1148d650f12004430d8951115108c69fd810f22ea501c118839d0f124e3403a86bd0d761a2439d82150992158405a9067003e008c50589b88e77043c9ea8b25099a07a47e1873b09351a261ce938d098e10d4344827884634fec902810f22ea0a7c1188215099613243c68f2302161bb42d785b50c4e1af4a13873ba5ca007c84d8b7884630a7c8ba857d27f648141bc8789271a01d41c88c810d7a189c9728575003e112c2a2823081ab45d406a93d5005a0d341ce83970e76530c6fd40d5821e45d406a821502162dbc57547959912426c5e0879521012bae575839c96df035410a810b22ea096c10f829f18ee3e9c5a5c2150216043c265940701e202d484d8da517822bae2b0893593f60eca06ac0d5126a0d3473a8397073a043c59284cd0aea07a4575876d0d921b1c5f18d0b0d124a2249ac0d504b624d258ecaf315d124d60879175086a131ca03834d072e2ed41ce8e750d6e24d4575c097195124d6364868907f503561a6810f04b60a7c06a940727aa39d426685750afa0e4449a832f1952233c24184871c2524d6631829c8d9714d42f1867b0d950356122825b22ea0a7c21a810f098e501c9ea8e750aea15f458e83910d6e0d3449a832f1952233c06a88ec926b15d41fe829d0a9a24d2558cfff122d282e5588a0b18d129167d78fa093eb349c2ba4231960e2e646358aeb17be2dbc4fa8a451696038c11846d18c120a3c98d8e1d19461b4280ece5d0d4d404e85b90329fff1d7c3b387469f5f235c3cc830319252e6e3468b9a9f43008c54b4f418e0a3ace3c58746973f2e7c3794e9b8d6e0fe2474ca4325820fea43dc87b160509ce2fd88e904e52a460118ab0935727ac353498183be26ac82d493581e2369423984ed81e2515449a898108de19742768b98930339047ae89bf130124d674d8e1f1e9a383449a4a8f93522a443c38a8e9c334f5c70c4e758e7a1e3a5c5c0f1171627e41c54e459baa11bc72240938e7e024a528c705186527fe8cf83f48db317bc36c43818e6a1ca42a1437b87020dec52889fe9c2715743b38eb29be73ebc7d08e7487df0fbc9da4def8fd237bc82585c3209137be2de8f4088b70e2c22d826112f6171480e445b9bde384c6f98e150b9e116a1c5c38b20013dc67b890191c223d1439b90169e8316fc8264e0da9ea410a43dc87b14510e2e7ff8e0d1e821cdc7b64387870e0e2a7f6c40b25ea4eaa7eec59d0f1d35765f0877287170e2c54b45558aaa35727d0d04108ce40c27b0c5d30f313cde54e837d14193c9e29a90ae9e4324046194ee1802a34d274ad3a71a531d743b285290e8d1e666948e948b8f171c3cc40b5934e4f5405a4bb19fba14b2592cbb1021d2c8e5918b24976352540854abb8bea2ec2250cc6d280d125624a84a11575029e0fa8d8d014d3b46636810a9d8f07249974eb5a2020c7c0ef4de988d2375a48bc747122e41420d3ceb51e42069c8094dc39bd2)) (q (ReplayFast.packedGroup 6 0x36f4732940709960d3487f92c112fe11cc13f8f6086d302f4a0393d5000a0da404690a3268a08441c7939f069a13bc592825b22ea36bc67c44ef800a0da4046834d071e4d1485180bd099649ac12d829f1b5e290c5a5436986f202f4a0393d5000a0cc4277855902a2096412d829f1b7a177c1a692c114860da42b2852708aa0e64240812fa13604ba2efc005017a4f54a038559053e096c01f834d21ca25fa2acc4b52a4e03940a644ef817a001412d84ee8a8707ac1a644efa7aa501c10a81f501ca039c0a68dbd053e157c4fd8369069902f605e86c100090da614e832e817b4c2c00280bd007208a205ec005018e02f4277825b054238241b440bd800a00e407f81071bba06040fa80bd190d13be00281c709db0aa45a344a981a604e404744738f16414222dd16503be15e21f7c023155100161348004859f427415982cf0fb90fa627d857a872f14b433385790a9e13bc520438b842a03a4264811286ef12cc24f8ab886e70ddc1cd41938422336c0e740d58bbe2b9a04fc5190799013e10689c0800b00149858005226e027c31e80d5009e001401d825b048a031c05f82a106e60e2c1e581931a220dd43ad91b70af10e4e07380e91a6a2ba21c5c63d0726174c1c543939a220dd43ad91b50af10e2e674863d0a1203c45a0845b008a0084578821517c24e7c1a6855f222a0a74862437384b60a84063863d25860da6078942d13f23dc204fc0050076027c1144219988a4f42076cc271876227a069c0231419027e04f8005009e00ec06382a101a60f2c26580ed0327174c00282a1009e096c0788f7081a7001415080bf018e027c06a804f0076096c06985d31a2203b4264810701fe167469b8bb1067e4fbc61d834d00ce33fc52186c92112150a076cd11018e15e2069c00505420354027825b048a041c07f850901e234dca338c6d008a116a04fc0d5009e001401d825b0ae203b4a34940301a6027c8ae80f10046023c54b8f3700462d7409c8a0c81db03540278565000a041c07f803b04b602fc15080ed0796131c20d8f21222a0d3414e8af881db001405f80d5009e00ec076819314aa0d32076c005054202fc06a804f0ad63ffc08380ff0076096c8ae8705230a066461989f718da0d3457c86c51df60fa407684cc832715c42b2810701fe311477c40d581aa013c002803b04b6064c11480c7054215ec8ba8d110ba603c45b6888716b9064e002803b0452096c02780d50c7a001412280c705424b0c8ba924319d227d43ae8789069a0c241978559032655044fc419396822e2c5b687e9132e2e6206ac005009e00ec06a822922ea031c150857b0afa344426585d3249a1a2206ac005007608a40278fff000a041c07f803b04b602fc06a84cb09921e2c3a389170eca481437f870518920d345d0832e81ab001415080bf018e096c0279175020e03fc01d857513ea34443ae8789069a1e7457c8f7b003e03c45ab8f70809f44ec002c25b021e4f5406a80051a0a013c0c980430796132c20d821926260da210cc193009e0354a3487390e5a18e46b48cfa8327013c0168643009e00b406a810f0e5a1ce42b585651ace530c31f91890c3208642638192843300b4a618d67021e2c9426681e9093614b479387970a0d064e29684351e4e0e4a027c04f00860354002825b048a51a427b82b11a0a4f5408784cb098e106c864821906d2501c087841b09fa0ff41588d0501e23c845588519069a1d74184832f192e27e4a7b946f17b2064c83e8ebb20ea1edc83f4219821e106c2658d0527aa08641b4c5790a322adc6db867f0eca384a10cc10f08360ff40788f21069a0c247488ef71c22405c015819282830dcc3b292052239013e12d814101aa0014122804e811f008c4db404f9a0a14249ea810f01e229145808d0b009e131c26484811656457484d8907011d050606a800505620ecc05acb011921023e1c5845b1cbe11bc6968e14809f242422a4005800a0aac876400581aa00142b68211164a043c12d80f1009e023ca34841b053e12a46e98bd9072d013e06a80050ada0844592810f04b60914078808f28d2146420d829f00460da4239804e811f159c087893527010016122825b021e035405a808f28d20a7c28c84f707fa106c36680f1043212a41f781411baa375c6e28dc70b7a0012254cdcf1cda3a9473087371d4d0fbe07883979ba63aec8d48ebc84330a34078847304320da671490551ea2414c39b8f78843303c4027c04f01220e5c7c2404f87de08641b483970c22013a10cd0771f0a3cac7ae811b043111ce0a0802b1bc90b8e1d6804b0f45013e159804f05c50fbe2e685d51eb50e5e6fa91a91f050da67ad91a91be108661d682b3009e0862047c0b5011e13da0a0c025004e395c7248e590e6e392a097cb0316fe36d44eb8a292a3a2e02047c34d04b602d4a34810f280e4f54265808f07361e3c5da8d9500ce0da2047c10f099639d439880d5016a14642b2946907220d3408790f50836131c26583fd0612096c14f824500ce331c654860b0c4e0c7c22a808f01e204bc6ce940f072e2f640a08de4872f064c7218e3b11ee38a46f28df10b7e12a20c9c9ef00de1e8485c8c8b1ea246a47ae40b581aa501c9ea810f04b6064c10a856b0996042c1ce839b01ca039c10f829f00421a545a78cc51b2a02d4716419381aa14b49ea825b072e) (q (ReplayFast.packedGroup 6 0x10d48ca9079184d021e17c90d303f6024c0af8ea100fe064c075808702aa491493d823704ba4d141c6408783f615a41d3807f0326021a1c6c38d18a2226a1c6c8c307650be6750821f1d420be42b484ff0a02006c52342f9a1be15a4497409380fe064c07583951ffa07ec04992f11e0a0bf47068b0e83f7087c7504093832601fc1ca815f034a024a0afc9db1b322c1a049cffd06121c4c04993452146491445e8db90d4e0062049d03f1e0a007c17e86a7012619e47ce4093851a237c3fc88130719021e2ab846f08d2118c049850d1e3a3c5c04386dc812741a475c905d010f03040dd81c513f62fea03fc3950ade01e403f815f010e133426b80e90422031c64a93cb0ae207e42bf4087812601e40af807f032603ac31c821f21b200b4043805700aa383c4e883ff0fd9024e2b7807902be07ec03f819301d600b431c8395018e32548fd807722ae4f2c0728a89012624945eb94d483f712743b994bb12e9057e8dd807f855a01e42b7807f09ae064c07581fb005a18e413782dd02be406c5b9415f9136057c4b042dd8f12319c74441fb80f215bc03f84d712ea064c075802d01263f8c2058a6680ff01e42b78211018e2c9203cc3951056031c0fd8923042201fc03c828883f720ac5c3873903f64d1441580c7032603ac0168639280e269c396803f224e49141378cf7125107ee41580c7072a34120c9c57122e903ae0fd8193072a03ac17c874d0392031c3b880190ae2097c1349027228e3cfc20b8777182e53fc9a741fb83260e5407582f90e9a072406080c9018e1dc400c85690ae2127416e915b08424ae40fd825f04d2409c59441fb8ade2c1c69e90b703f51dc63c485fd20a11d361ca80eb05f20ac49cb8fff0ade1dc486188d30fc2134c3a6915a91a74e8ca9347e181d60e5415893970ea51dc61ca80eb05624e5c8d883b28e9b44843f042f983260be42b887350c021a9c349c0671b15126ea8a941e891f4ae42798d2e88a31ddc79f42f9832615bc17c85fd0dd21b7c6258451018e07148ad897504be09ac813848f0d420f1c34d824d193a26649d589d088a30be40758395032604cc2b7845122b625d437482b10d260e9c247c3ff1a25114610893a316490be62b889aa81d71cfc07541338d36215a075c63903260e542b780eb0422031c9d18d052a4e043c4d38b2512460014074849d0c0224f4099872d0e723f94663858d08f6451c17c845115f503ae0c9821f0ade0e54075897509ae18e40c983cb005a0ab424d85fd0ae23cfc7c794e904be09ac151848f1f8a3fa488f8fe0891f123c80a8ffb223e4032247c2ff1f023d5c24782b31289126e1ca80eb079600b42b7897509ae18e430189eb0bba0a8c9138f3f1f1e0bb40938da305d100663ae80188327064c06382c0832715c40c941fb961a2bfc8168b0b27162c220c9d3a3224e0e54113800f03f6126c2ed86070c0a312c2108789032507ee1ca81fb03e6396a0fdd01d0dbe0e5439487350e7e07ec2558fb30025126e1ca874d0f12126c3b2876d0ee21aec743874689370e548618569227215bc3c486f1005a4b8c7ff8c33139e329424d84cd1d011d361ca90c30ad244e42b7874d0c124b1422c849b01c2248c26948a98e6a1ca42c58f888327064c0758746913f52646e04883859a2f0a42dc9a700091fee95f84d4880b1fec002840506a51fee1d392e106991fa65b18d3a8fbb3ba47968f290b471bcc9a443c58b460f123dbd51114851e8e0c691868f3b133c68741ff839207fa2a7c54f1afd10661de84188d6710f43e841a182c20cd40d044998d7e23821e2c4c507c20f1491b849883bb1acc37c84db257a216c42e8863110607748a645a3898a0f843af85a28f2f310c529479580ee46ea3b7d1f72376043a362cedb08711b060e48ddc8d1f03fc0c08cfe8d1715bca0b436986d207ea344c51d25e1188e19486790b75177e5798fd484f7184413d45599b2e3a822a1c73b011e04ec06944efa28e39fa276c1f90d25130e5e8860288b7176c21087fa87ff130c79f437383f60c7c3b74279873615ec8f990c919d5050617d93c4825f081c05981aa824b29bc5428a5d24522a2a05ed15316a9001600280bd07fe485a05ec0050d8204940878005017a031c90b40bd824a02f4002812f021e02342768e9509da00e4878812110fe10e45f0845b0816174c5b68b80825f0dcc0024125800a485c09280bd06920014063952727aa501c07280e90ab2050409782b1219200fc68192f12026260414585730e0230ca0a0c005024a031c9ea94070ab2549c07480e7017a0d248b594ad24d60fd4097825b056215bc8648d0302821e6484d92b2825f04940e58004824b001490b8005017a3774092812f056236f47329145011a481474a848a825f02f40028ddd27aa0964046812f098e48141b9843504f24e9c6de8d9486e7149c046412f86f2049405e80051bba4f54046825906920cc427b91451b7a0a7c5dc920506e61cf474d812e824b02f40028ddd27aa02341a482151f6a1e34a56856b0dda481435d86b90a4e157c858868b228a36545f88f60809f013c58640bd800a1b0405e8125021d0da63118286824b049490b8004824b00141ff80bd000a0da412d82b1007e04948ba92451cca0eca092cd05228a36f427781251a52150a092c2b1024a3414732815127aa26042bc44ef8562) (ReplayFast.packedGroup 6 0x1d445818db514522df40c68b7f13ae08345c08787016e2b5438f8491115621bc057883b245613dc5bb80e902960794961916512ee32446de8c9a8297087c38283a5164a044457e890305ca35c48b2827d043104de4e880b700462a7c7e3871302f22d4c09b80c70db62cc4928821f0e424444682814b0c7630d413e82b08e43159c92281de826f2c0c4e889d716fe28a40b98b831b6a1c4c9f6820d17021e1c56a864b1f8e1c7c3178491224a243c5f593e910e61a1c09b417993a2275c5bf820d17021e1c0118a9f160605e424e86610ee652ec5148db50cdd05e6389835525662c0c4eb820d1702166458f8a2916f2159c4c58b7c816f27445c08023153e02dc1ca8b850c5e0e3c5a986fb0efe031c1bc89d715aa1c844648877108605e46058b7e82f32e04938856316ee1ff45be40b786f2275c5c08023153e28a410280b7170a0e445818b5303164a0c3e2910d10c221c42488b7f0e8615ac2b08b79011a2df44458b5a816f27445c0877f0e26275c514820506f22b543258fc70c5e2c0c1cd8db5016e3364a60872316fa2de43438b450abe2dfc38f8491121e2fac9f48873026f07642f587bf015e1bcc1988c7d10b502de58189d113ae08145c08ad50c9623e47e3824501e2231446488c70f7e21dc3e58843113212449639283026e06c45bf81d9031a02bc05b927116fa2ddc38784a32302199417185eb02f20cc444d8c7b28461e3426747518ade1d42445c4d9078e007a3a8c211018e021c1338b248db732549ea43f185663ce20d6c6db1dfa0c0417f81ac86bb0d742dd83f11909036e06d818d087a04bc3e2883b10c211f43a8888a850f028c143498188b2376c22949619ace190c84389610ad61252103c205040e246a4bfc005069525de1518cac85330a6431c8e3085330ab44158b870c720a6442d46058e7e18124b0d1070bc7320c482453d8a7e14f42f183f6926b14247334917a286508c3134909a63e15342da89fb0a0a4ec41e84907821e25da47bc481278d1f7612282268f9b18642a693b9060e006c3b0873926251da62338f168e3b07e40024053aa12180c84f935880a344bc614805100a6309a333c39b228e174c7db465385e20bfc7d645b9869a0d4c12d90d08a572e3450f447b8142194a1d3c52b24d50cfe841832f018a501a131c5250d5108e62e28260830b00141a94125830a049419f822b04721cb439c82d304c6422c72986e3198200b41a5851921590cfe0c281250f9a1ce40c281250c7238dc127c25f22d106165c3818529c61d143968739024a0b4c0c28cc10c7223dc74e85710ad62e1c15682a327aa45745c39407098e093c8d89127167624fa127c4c7093a18a4127833f16221f245c384350fba1c741dd89f9147e1244438883925fe11da19fc41b067e4652127c4c7045608e4987847b198e451c17c4185970e51a421a94691ace1ce4092872d00c208ac11c82d3170e10e41cc87690d92090a092c125074e15c42b2856b2312441c2dc87c900460fbc24a80230b2a21bc41d902e824b0e9c39c872d170e18e40c2824f1c6e199c21b849d0e5a1ce40c2824f0e8a18e471b86670ae215ac3e48565170e131c8bb82a3280e4f546d1915d067637b454781250b3621bc4308a768ccf2e1c8459177134d093e0c283a70e7215943968b87005a18142138639021e3194565908b09561b8c12746058e7210120c2cb87030a001415689a6830b091431c83a70e7214245c380f107fa38dc13782ad185e501c2138da3228e381c7e48ff313de06121d3c3a70c0a2e1c1378421185d18168938745074e181474e8ea1170e241c20d8a530a5a199c11c8d1d185a342498a825101262992333c6390e721cb435b8cc11dc6199a302c5db1d9e181452992ef1d0d241e5c39177021d0e9e39c8b87120e00141d3834d0c021012483c739120e2e1c016841d0809241e9718e5311ef1ce45c384048fd311ec3f448ed8a7e0fea46fc123182649d245ecd8d117a39345d048bd9b1a0c8c5628020902725348ae47f9a326304216ec2dd0c751fde11280a28fdb1e245ea47e7a0b647cc6c247d38a221f4a3f0c08d018e021c75582b08e9b097c6d547498096100ca3b434782ee0d1a2c5c6bf1da515fe1348226882f109c27b43b98a9a32420dfc0230cc62aca0c0c25900a200340c081bf061d0e36133800486b3390c823840f20fd0c364e7801b0ec1032612d8352810f021c03f819329e201fc043830d06b203ac7f781931f923fc40fc83950192030446084631fb615a439a81bb038a07243f3939713f6448c22a84590902162c68b8ba11dd23fac3a48f670c163f4c7c8867104361fda1acc359032653c21acc0eb1af60324060857124821a9c6278677144d0c361ca807f0ae2021c0c98fc91fe653c40e490951dd2144458342f99db2024e76b8f931ddd021e03f80eb072a021c8a38789012600720fdc435090210e206bcaff25262c2a049c395010e451c34d80930b5e1c0488c90b700fe15bc59e8b3f0f0e16040c980eb01ae0ac49cb8e81093a1e640fd82f1009e2bfc55f8af70b360e7c1ac864b061a442a0fdcdf30cba3e8c73b84651f3d035e06383fe8127021c8a3857101d6313c5e440878ae203ac5e5815f0ade278475083a7032603ac04982f921a607ec04380af018e03044b78c45077a226c1c680650772035c613438d84de)))) (q (q (ReplayFast.packedGroup 6 0x7e47b948af83f22e8202cc1f900b122ae0fc89ce914f07e46c648a583f23a5a445c1f91e6921b60fc886c90c707e4579484983f23cba422c1f91d81210e0fc8e6a852307e4148481d83f235fa40dc1f91ae1203e0fc8ca88e5707e439542bd83f20af231ac1f90c69151e0fc85468b1f07e42c7480d83f233fa405c1f9191120060fc881c8c8307e432047ff83f21ffa019c1f9006507b60fc81ec828b07e40a2400b83f2002a35bc1f90d6d1d860fc87608b5307e42d445a583f216922c4c1f90b11143e0fc850e8ffb07e49cf47f983f2499a25ac1f9096912ae0fc84aa87a307e41e8430f83f20c3a100c1f9040107d60fc81f48b1b07e4987858c8fc3050c77b47d79aa64612077c1f9268a03bc78045f5957617d453847238e4646ea3e7c63b05611f160fc8b8712fd1ee635e928681f704e41c480fb11a203dc49c449b8bde126a1f4c4f307d214fa002c7890d4207e435e93ef0de24e8c00242df80220b7c6dc47b183f23b0a3c8c1f909560b4c1374759890231ba125c2452376092c12b82491eb5092e71f824b1be11d26010827d045109360fc873f151222dc30b824d17f11c5e99390d323291ad664b82350745199e44480078fc642e400345e5a746043a239c49d0cc6241a143c1f9050d0e8e13f827d1c1d0e1e1c88f40833b0e8c85a419983f206642e98379070e11cc3af876d1ce60ac20ccc5d3070e0de4a76803b03f21d9c2398375033a06640f283710ebe1db40108fd904d238aa031c42d00c511ce13f8fe487e31ba4a8441c78d6a00ec07e80ff12b215fc0e38295881602da0e3cc19044d048e0e39137007631dc09181f109ea0dbc38b84730e92039c07e80e901fe0394063808d052a2f848da856b0eba174c6dc8667228e3d8c7de86610bca0fc45634295824613d4591850905291d2690b80c70a52023238bd3090d6b07e401d80fd0d6911ce0fc803b01fa11cc98486b5800a089a239c4f508e6485c89d866b8a521f82239c03b18ee048c07380fd01d203fc07281c71f1e1794113826f01fe03f40e384f5007631dc09181f106de44dc06381f701ca03a40738f8f0bca0c9c33594ed0d6a238c8a3943d08e6444a35acd5d0c0519ae2d7912715d209bc2ff85fd09ee451c5e245e5a44617946dc9327086e43fc70b80b68bcb07e43ae87650bca46d4494877321be3cca0e3c4f5007631dc09181f10552071c453465783f20e34137436983f230541b4464fa13602da306c6cf1e59081e10388cb13450a5e1be895c82af055c14b45cb89561bd2111d139005a088a165c1f90595171e52c8a3e8a231a9c74c82ca86c719e41314319a9da0ac215bc57f001a09a48ec41e381e6092406f93670e910506457932111ad011e2e1866b004e171c3e9895b0e2e1c5440c8047103504562408ea881db00ec15092b681bf012c2ea8249213903760e280a10a9a4c7c48489fb0b6a03b204ac03b222a02841c580cc808f1ec406e8205022a05040c587b90cd6046410e8511005e0eac06f83630c221f5c02387c50b96301a023c047012a1e4206fc6b50742058408c821d005e0eac406880f1016200445881e30eb20c64a3980df0b96195c30682b70c9d1f2e07c8940805700ac3e54295a0de3df47d2906d052a403a3e5c027005e37323e2c7cf117251ca2e3c5c711d50c362a6830706191e6e0138c1a8ed739fc70c817719250d9e2bc857512021a840928c3285cf0b9c1b39065024e4e7a2d5d1451b7a047c3184445824a190a21ec6e70f1d10960e48d070f3500f601e953287b719dc1aac51b0d5108be1aa88ce82af42f4117403da0be117c835803d25be38fa04fc1050852014201ed05f08ce3aec01e809f0a4e07e40e48d0702ad027e82f8f2908ce3aec866841b20a64c5c01e809f219a0ff483a804b004e0ebc08d907f0ed61e4c4248425088a10f43c885ab07b51dae4528c1f2276405a3a8c17729150b9615493fe83e707cc172472383f226ea092c73f02491b060fc86c0830307e40c043a5874a32620fec1fd163913ce00884f284331dac10c4721970e3492223c1f9088d1b6e21188f6854f0414153466f833a364a1abc76b06ad156e9be88d887070de41c145478eda27da251c61d27a50d761d28c0085cb07942ad42198d0242220bcc1f91bb9052e1a48bcc816f27447e38023153e2e0409b814b16ee2c0c05b8b7d02f228a43a88b850ada076c3488b7882f327440118a9f016e3f1c56a8b8116fa04dc0a58b770ffa20f44318845087a128c07185830c960e8c4eb8205031a41ec3e7854702c62cd426c90d316f5052e10a838b01d2132493893a300ee099c12e930b18da3d0c63d9446816f27445c08023153e02dc09b8561170a1dfc58189d709ee18bc0a58179018e0a845148db51a2208143378b5282f349c42b182b1219237243cc414b970218bc3bf89d712ee34442b18b53145236d4102866e826f27445c08023153e3f1c5bf8787026e2e143a88a29029608645a98b030ff205e2170cdb51605086601189d1153e052c05b8d1103be3f1c09b8b8513ae2dfc1068b810f0e1c7c2cd88730f7e086413e82df186a0b8413f821f05422d3464b8c4518ee0d74a12421996062cd40d081798aca2de20a5c9d11f8e008c54f8137170a1d445148b7d031a2dfc5c0878702962c0c43d8db50e3e2faa0a5c9d11f8e008c54f8137170a) (q (ReplayFast.packedGroup 6 0x6041e7909b08021e4c40c8509078617046d3426580a2099403442a7854e01a4018800300a2366c9798ca6854f0f4c026800300d2366c6048da714e20f9c4138509106a0f5c23184491b5a0a9c670426580724bca026c181079e0144132804d0cee0e9c607809f08622e1c67a43a780a2013433b83a707be027e63f809f0b5e17649ac850b0e4e327a04fcc7f0c06027c2dd43df84ca36b21d3c2651b5a0144665882b14b2132c203404d84ca06040018d55181a367c0268c4114ba209c41a83a707be35e4224897719b90f7e034858126990e9e00181811aaa01346208a5d104e20d4416879f00a225dc66e80df089232fc1d38d78809b01340344265a746060460483df1ab217142848265000601442128545078620643c98a5d0a363102212c52900a10f7e1e984630006366c1ebc069121235f21e9c1811ab109960c08d590806311a0c0c051000601a4843851f1b35000e0348051262e35640348051000614346048425194d000e00188190f260992001c5830b0a0f5ca4483d309ce139400185a707860ff420180691812329c6238cfd0072435c0c0892487af212c412826594ba0f7c53880691812311c6618da7085a0992034c3d700d22a4463c458194b2441a285c7330c750f5e028806918f211bc55e8dac80d335643ea8068874f177430386030c3204cc31d406f8902015c53740699ab23024034806e828b13142b1845480df014496f806f0836109c8ba85090a3e05146108c3d1882523c2004145994e35b40a28829109a366a037c27100a101a6028806918f201bc63c8051074e0f5c0288d4d0a52142c2338d628a17368402843d7a642014490b8587113a0ac21d3c41b074d01be028806f217e351a034d0bf00d101be1eb850b00de2ffc61b406f804a012c0a2882d0f5603cc0378245224d0f5e2858d5f0b9a0f5c3c988890fa6358c2c08ce5186d1f4e2858d5f07ae1f4c2c38d4c8fa7209c41a8449265a33522c3c619151201422c0cd5f07ae1e4c44485cd1abe4dbc533450ba17e0142200c3d7028a31321e9c671023a0f4a1f3c401150a4dfa1ecc9dd0b3a327a04fc6171aad01461ec8c7900a24dcc028917500a214640288c092182027c6d38051181236cc2c185851b3619a43f88d6d03ab106c866409f9812014404f8c46828b161c2c2948280a335641f38c091b6601446238029028a329c28581d522c21f4c6cd88190a9a1e4c88a8a5d090235b20eac3fd0806103c6b680dd1b4d0516623802903aa36b4604858107fa100c2078d6d1b4e176c2318d7d11fa120408381448b0336cc8b08ce71b351516014802f184105162aa814481bb120422d8555099a167c005405187ce302408280dd07fa0142285c1d51b5a10a62318d7c8393041402840dd83aa36b460483e7020a00c46d981c9194e00bc8b084631b3603746be41c9806207244da814e81bb037438843e798f20f6660483e708de35641ec84f687bf161c2c283de87b307541ec8dac87cf07546d643d987ce106c21384291ada0f646d343e788de35621ecc497188d07569858c7903aa441c1ec8a911ab10f6660483e703aa534c213841b07fa35b496f85870b0a142c1eb83d900963132285c827106a11246568ce087cf13dc6ac930b07ce119463c44f98e72190a1f3cd7d0c3218fc0ead30b0a1630241f38619132a13dc96f882b098e132ca03854503aa15021f3c50b1b664c2c60483e709ee142a1f3d2df0b0e160c2c0882b098e106c265940727aa2fa42a283e720b62adc03984f919822f7c4238bf28b471dbc415450b9812532c2d184651afa00b468c850b1b4e36cc2d1850b005a09543678a8b1ada120437985871721168e1558db3005a343469582ff0a16168c6af450ba616142c54780530fd600b4738863a8fd74c2c2858a8f051a186430d828f153e353466a8449106e1fac3fa82b304be32ea54fc61929962a462328d7c951f161c2c1858110562e1c26384210996501c2a28bdf1a8a2fa2545c4011c7a0f5a285d30b1b66356463c850b181214242328d7d0f9a366a542d0ef07ad29de3c68d5094e310041eb4a6f899a27742ce880a909b2134a444a678b7a092c8704a5d8b0e1614025840307b108663b2821906552966263882a948b0ccc3188ea0948310b426b4a3f807a515a506ccef0c2a004c45b4a0b807a41c2493c00b07e90a5e4938297129527dea4b939093eb215c8a149d78d1a04e479649d1801633224e7c16918d924061088c95020a24024ddc735193d26e664f8703109126de1be8dba8c5718ac8a8430d99da09ba0fcc1f9061910960fc8424921307e4484409f83f2027a4bfc1f912fd14460fc85108b9707e42e540dd83f203724dac1f91a0d0b9e0fc82e68f9b07e43e649ab83f23c2a3fbc1f90fed22f60fc88bc830b07e40c2405183f20142029c1f900a507fe0fc81fe836f07e40db40a383f2028a441c1f91105153e0fc854e871b07e41c648a983f222a2347c1f90d1d177e0fc85de872f07e41cb44c383f2130a1b9c1f906e5269e0fc8e9a8fd307e43f4499783f230c2368c1f90da125760fc906684e707e4139495b83f23a2a49cc1f91ebd24a60fc9064814f07e4053490783f23a1a480c1f91edd23e60fc8cd691ef07e47ec45f983f217e2450c1f9114123ae0fc902291b307e461348d183f240f211fc1f9047d232e0fc8f769173) (ReplayFast.packedGroup 6 0xbb41cb824f21f11116155800c8703185c31d42f9801a01e467a8b87087e00b421382f90a4a11ea17cc6050af9003667a8b87199613e4006871d14061012006ccf500f211140468cf500f243b46658381170e1e5c21f84451ace530c00690ed12ee15d46888d67049e08a489b8011280e0bb419391470a863ba2006c4f912ee10fc22285751a2246243208b87086a1e5c114800d00220e6417686c90a6a451ca0082f9160d0e06222917480f3112403c8cf5010e4d640638211098e2e1c21f810b27aa039c07290d5070205342b9803f0d12416a1c0ccf5018e2e1c155892280f333d45c38449005a01e41c0818480f301e431d8617170e22dc01682cb08f71c7489c444980a2190a21fc43f236e33d221fc78d01722e1c37b84cb29c6190a05cc0b9070910a614e8328884b008c33087ca8847104464243a187420e7c5994407936618bc4d84401a76a434c400892f0d2d01be211806e87ef53a467b43f1897a521a18dc6df10c6013209dc31b027626921f3d23d228d0f962df88b287af0d0c5c843d382c63c4a1dbcb0513b20cd459b43ad8e5226ea1d5c205068652821d3c82b013d0e066c0873f26a90dee281915921f504ee09d814313850dae6f2916d1c750c6e09d813f143507fe0ff819906360d6e32884cc86371d9ca8481990bae067c00985bb0cee0c746474199a7460c6c0cc431f8a1232bc00f4199833207fe3af876d27464c6ca84871d0de1066604b82150992175c3af876d27460fc4a848a0d063e07fc967856d12be066430e83b3016e0aa414141ffa746025ca8483f10bae132410a831f141a0d6c07f81ff018e02dc9cc8eec86b7175c32a930f0c3e0d6c1584369a80e05b44e7431f8ebe0fdc1f98775002e146c4008b948637542498d831b0dd21c7218ec48309990c6e3bc8cee858f218c227878d0999045643181148533327c65e88aa85170eac1d69024850f1d6422d8481001a005c0b684cd0aaa167c46841e994ca28141be8a6c83cb206c080810915fa22ba0e3c729038e4cac274810f262e077621c8294838f071c0f481e703ca19e4406881b03ba1cd42748287069a1a9c18f8525193e320c30f8ee3086a5092143c1dd09d2071c0f281e7103619e435088a522ea14440e541dd838e07940f3880d03ba1d0c1ba82b10e6a025c1b941dd838e07943a186790e661c9c4bb8d5306ea0dcc1438222838f1d0c33c81c70e661c9c4bb828b11ee0c7c42c8eb7193e3f940ee837505da004404b802d22ea0a641e541dd863625dc0f8812b115e07749ea93a918da18fa0e3c6790e86071c78788af063e0c7438281f506d607749ea94ed07020a1e1a4806683bb240c8dd41c7838e077407389590cf21d0c158932b050e1c1413f85bb058e1e2437482cb0d6e14ec36a864e858f0d341a9821f192d0a1e3a181dd05620394a9792150e6a0dca0eec1f10046256402887430cf20a1c6a9915d06364ce416381dd0d421ba41a4899f04960dec77b41dd8cf20394353856503b90b1e33c81f10e860a1c8ae82ed002201440fb858e850f03940fb8287114a0d3418f873506d10a9e32e803c8517320c07487e883bb0c7c39a88ab0765064e35386bf0692064c5cf419da0d63d547be906d142e3ac20c9c6010d4d06061e68011087d000e001819c808f000c023413780060772088c0031109030e001888080a3014408840699aae356a028c08701d6064c03480510ade0cc42b887350e524cac06181370d4e1b841a481810d6e072e84d8435016d06063538d91143e11042288c9d1dca0abc41f4137818601a439a869b0d25030e02882c081334904884406980d2044203fc9251b7101a60438099032601a412d826904ce01fc06180510ade04dc26984d702220e5410f85710032060406081c5086a41e41f28f028303134c26b8d6b069a49cc1978d3d269d04de09b8c1900d104de27b806904d2099c205856f026d026603f80510132517203fc051030201fca2e418180d2060407585fd0dc6025c6c841818f12030c02893fb271a006435e83950ad215c447594691839030e0618111007e03ac2b88181271a16e20c0c1cb00310446028945c8187064c028802d28b901a60348051058d01a61ca80eb010e01fc52a835280a301440c980c30ae2072c034938101ca485c03f8087056200fc92290b70516089c42d88a5248101a606181cb0ae201a48dd81011201030e03485690ae2030c5c3938127aa248c4fd9387072a008c0478a970e7604fc64940c38ae215a403482110ade2c948dd807d00ee040414483950e7a1d0c04b873b103a007a034c1930422014408880e501d215a422a83b680a3031c0618228809b362c2dd4003874e01a46d68c09000601340288181054e146c1e983e6854f3024001804d03020a9c1eb83e78006013460484210bb6259404043d780d236b4604800307a7120421442a780d236b4604846307ad01a6026824d00a1000e0018d6c809b0e9c1e982a700d244ec6048d391a320134653817705fa27021efcbd3264d0f4e03480031ada3024623847b1afa118c9858dac854f4cac6238069261613d401d937b074e369c6618ce1054e36b21d3c00300d235b460481d51ab10a9e2e0840f0cba3da2132c4231d8906062ed8af4809b1b0403440038006366c60480510cee0f4c132804d26060f5c2318dac809b0a9c1e98545009a))) (q (ReplayFast.packedGroup 6 0xb02042cfe300c2437201bc08500ba381c0488fc925be00dc97583cd26223f8c2b6828b1fe211b422f8e8329de3f6a048c08501223fc441580b681230eec02e8e070c52118c46094f11fb6028438881450391021602e8e07010a290496f8f7f09ae134c7f78fc905720a2c2e08ff129e2118c0188fdb090a028438888fd039a06ec0e288d9034a3ba47dc830f187631140b889c70252045c7c887b305ee0522042cfe300c238d44ba82af0516230423c805d1c0e107c7e9803700c20a2c7f88fef1fc6021403d91ba810b01747038085048a24dc444825d0f2621ac79e402580c201747038037012200941e540919d063f8c07b80611fde198c011805d1c0e00dc4a083cb1fc60184145820480c301749d18e0680bb026c7e480911fe201742348fe280bb01847f7805d01363f2406f8fdb016e100c06e8fd281bf02447f8809b16310246985809080bb02442738629012200ec04d8fc900c23fbc43c846300ba3f6c65c80a1288a284c17280cd1f7203ac94881970c5e12fc587409f813e27ac34d9354813701847f784f7083a02448608fe30046026c7f882ad220e10fc4b0809708c1026e0308fef09ee10747e9913904be3cf42ea804b012243047f180f9048a198414984f51ecd0246741809b1fc60244067c46b1f91024604d80911fe251a42d184f6813701847f7841700c23fbc0488ff11d063f2404d82a3001a3d9c3a68f3d03c63f4c2ed8fc91d0611941438fda813702447f884a11d05024674180611fde037c87340618bd602447a980610bd6033c01280911fe2019412b809b1266239c146809b019e094479e85eb00ca454c21a409b80c217ac0678025013602447f8806501ea087c20d8fc908c653c47ed80a103f606fc066406181223fc47f1806108da3a0a030c065019e17ac21c804304a23cf421b80610bce02447f88fe30cb6009404d82a91d8e3ee477480f9123e255417b8139212a3e444968679196201442dd92511339033e067809109ee2302067c0b7081e3f240488ff1219a3a0c23382491fb5026e04d80910bd6033c2079004819f3d4c0118ab2813717ac01280cf013506fe0a284d2819f033c7ed85eb004a02447f880f5132a3f24237902b1d05033e0488ff1019e03d420d8b1881eb02447f885eb00ca3f4c21a8497051a3a0a067c5eb004a026e7f18091084a3fc2048c0911fc603d404d91071bed026e07a85eb00ca02447738fe30046025c0df8025087210fc067809b095903d607a82ad1d0503d60488fe301ea02bc2f5828b00ca3b9c239409184a23cf42f5806508123f24014840f09560a2c15182ad1ece3a0c4738257043602442328fdb14223f4c025890d05c625ec297811709be14247568fea895710247e484a126163a0a250c46515de18fa204c5eb09ee010c145822884a3094425084ab1fe10946204849d0b9e0124128822b0bd6019413788e501f2198c62c8acf0542043c49944099fb6173c0248251045617ac0328fe3081223942558ff11ea616f46728dfd111e2b3c3d482a11d06239ca3b44ab845617ac03288e504de0a2c27b82a322ee3f2456788e71bf11026204840f1fa626547e444a18bd6119c741845f08c63f8c7e4828d9fde43340ea83fd004a3f4c65c8f670c2251a414682a91f72197484c888d112a18dc98b8ff2851700944154249932a125c7e9420588da3fc206fc41708da3f8a02ec025001a109ca788025084e3f240068ff10b8a2e1c70384211fa6012c14584c707fa03c42318fdb0aaa3aa48649115101a182c7b3854d00ba086c7f58f3d159e092406f85d5104609843ed84dd10f900965c38e0701e23fbc10284a1001a131c0128ff1020e03fc137803b09ca10d47e485e708c63f6c0508555187112862508e830956139e9858ff089573fbc7f18663170e18f42508e830956031c05f82a105523ee422f89f91fb6284c1ba44ab894244dc74144a1970e2332012ce83001a3fc4012824188de3f22012c0251fdd08162508b871fde081421c824122ee3fc2120cfe30cb62e1c52980c71c0e095c8d882411dd108165c38a53018e3fbc70380f1093a003426584c71fe2197412b8a0913622a3454382050b2a21bc41d84ab09cb07548d88fd318463ba2255ce071fde095c32e849d086a0f3c8c08a5e89432e1c74184a108723f2400690e889433a0c7f7876f004b2e1c703802501e2003420d8ff123523f4a1ecc4c507b1017612f805d23b1122e58989c9139a262c4e5447b9d42162c19944498046236a1cbc05101190e0674f835286cb4ea417cc167094101e65c3847a801b33d403c82f9001a0494046400d801a33d45c382f9087e01e42be851d0af24d6415693d521190be6006807919ea2e1c21f82f90e7e4c4c2bc93590afa146c1cb905a85f333d45c384c7001a0be44bb83810e721cb4092863922ea111424587cd269a32ac00f9407002a2b641b2839908922c9c621825f198e451c567448b8702003467a8b870e721cb40929175088a330403c843f098e0ab49ea858d129111266608ecf120e3972222c4ab0d6e10d21c0c43f19ea2e1c03c800d0af24d642be838126262adc1cbc2ad27a90e0621f80790af215f41c08cf512ee111468884c7001a0be424e8da91656122c8f782ad26aa10fc3e48977170e18a445b839720122014a8788f527d217ac37985f0872f310c49f821f0f1e) (q (ReplayFast.packedGroup 6 0x824495401d8f121dc400e452f811a2464774451f87224592026c04d0dca180a28ec3ff1c011446006882a8a1b43ec46791591bc1142e19892008173007c0af40538172014a200c401069514169f384b713c113e625d896e89cf107494e44e5801a33d226fc7070e1627d20dbd0cb24fa06dc6d844dd9d7e11bc82343d585fa051a1d2cafd074a0f5225fcb87030912ae5df8e1b0272292a208c55f071611521f8c8ff1f7109de53d800d237612748a983cf0c522efc52b864b04ee29e43c3941d293621bc2fa883b14e603a418688dd05fe079c02f83f084ef2efc00684c904ee104453543f1824e3b4213bc49d001a3bcc31484c90a7209dc53e8a690f1a0fcc37785890e4e4d62186c333006d00365c3800d185d0afe4f18a3502722c3a0d6c0cf0031000e3ae830d0eca451c44d93e70d8e1b0c79882bf1aee14dc1c893e71e6215ac4f087870d5a01443e483f110ee000c438910d10e622c425e8565095617bc2568343035a268a256cb0b0dfa2bfa0d6c3430fb206b2255cb1116c228dc4db89e4861b451c3b68ea11e621b1c9f3889b0eba1d942d284ab019e1d0c29282bf205235dc71184ad17da0c32256d09b068a04040848c3526de3d0a255c6c9228d076636481d902e512966e68de91ba1024e0498ed88943426c102c3650765078e0f1820488bb401c7fc900b08ba400224dcbb900410f4e3d1874f07a51216394857688f7235c6498e7f26e228fa23ccbef1d4111de21b877288e70a74841446da55e460c2cb4469971200da232c72b01f90b5e16b9116854b0a9468544618e1a27ca224c3891a95111e35d85ca81b7129406d44038eb6100a049c05d012507ce2da8ef483e307c40f9406180c246ea0a4cb870291099638682648303147c0c0419989960662222c74326f90b7e00d82de8247048c7634433a5220654340836e835b1e140d64425917a34ea20fc509113d0e665c38398868f0bf41a344098f3a327a201c7670a9d0f361988558873b0ff47f6403980721a3a1a8d1530495076638e83508357079c0fb88ae82fb21cc43887bf221a05f40ec81aa85af0aa416b8d1086ef1e247908bd486cb1204266855513ba167c2ce800b101501860818060854b0a94732430f970e02da17fcbd309c50bde04f92cc85cb44c422242e399da072a157cea1006d08ce7508024828b092416041298466283c576812902890a6699381ca85271afc6c8429180462aba146c4c70e2e10d2145c4830531099613f837084af16c435d8b9e84a317f445c424986ca2372120c6bf1941086e34e8c831aad08162c6850483c70d7c1e841cd88a63b8422a41c9805a033a0dfc0c310dd06e67c68fce824b003427b404785f6011a065c023155606e41a1868d0046032c0928aa88197032c0df81b9819606e20dfc0230e261a340df86ab0c8642043178aaa837f15b42af80d308662a9a0dcc0231559032e0df80cb037215b40e480231555072604b871307fa18bc94786430d220ef48408973078e22e470641bf819606e42b680230e260ff439d923f0c861a4409f838b077a0ddc28b884f10aa20ec44c8aab152a3e643bf864b0c5e0f3c33283c70bed06e638980cb07de083401183fd037206fc55583f110e220e454a864b097a084491f8643164a18bc057949f08ee17ac207946e837f008c49d41b981e25172065c02301a604e41c480cb0e260fbc1ce89311dee0cc419a85ab1535032e01180d302720e24389878d073a3bdc0a8808d019624ec8da855f28ea190c36084550a4e1e62065c15104b21c4c1ce80d307fa03c403580cb24fa02cc6e541a99e32111c61a810a834b1c7401b4173a28e00da0b8c56d0799052666791ba828b27545b5817316d104a62c8859913e1049625e849a81fb27ac35240f9a19218942fc40f5a5a24ba497580f501ef149437940f5a5d213dc2158b870a4a43f2070d42311f5037e5c3931081bb5174067c72d01ba1ce439f80cf0de600dc06f8cef099e1bc435c85eb12ee1d146a98c7b167e01443a2873f0c5203842b587c9167a12f43c393e90c96008c069808f1f42502c54940e1811a228c7d040cf81ba00dc02887390e7e03840dc80cf0ad61584a3a83c7228e02340af86c912ba007a067c0e10c3203743518739037218542da85af01be00dc3a2873f08921b24067864d263a33b447240cf8bc61dcc067906f1532314a070c63f01bf037401b87390e7e18e40c4805301be2c5c033847a81bf2d348a340dd8e721cfc06e86390312037431c800d170e049401b91750872038449e91fb0bca02fc56140dd806e1cfc3cb9038819f50f48074091827627a2044c08d0351021632186bf0522162a037c185006d018661a80fd114d017617f82fd1e5901564ed8b07066a2ce201bc02500ba48fc7034025806e01847f78fe300ba381c331805507fa2e1c4158ff10b7a01bc79e824b004a1b5c1508889000e3d9a037c05d26de381a02ac05d1c0e00d4037805504ba0222037c03700c23fbc79e85cf00de009415682a11fe23d9c3338a66804b3f8c7418025019d01be01b805d1c0e02149888fc8806f017470393a300ba381c037803725be0414a78406f80ba381c01a828b055a0f2c7418fc921d6017470382411fe20a2c03782b9016d00de02e8e07006e0ff49888fc9010a134404882b909023f6c23282651d05024602e8e0704d6) (ReplayFast.packedGroup 6 0x325440d807700fa041408081090042053462288a72556159c1bc8213026e037c0828b87274602dc1648b3f0dba51541798faa842704dc01980df0d0e04149d1804f006e515459e8b3f1626122c32e8b5084071a748dd803300ee01f4082810102122e1c9d182030692184c35f9423228630d4109839b26d62bf433787c7103610943f285e9058e16ea109c137020a070a101d1bb04ce46ec09b8033020a040408493a322860e941cd81c3856248fa0e0d1bb026e00cc082810102124e8c2b6923f0562099c1cd9143122a0e9209bc03301be46ec03b810102122e1c9d189772626070c09b8f0f0c764d6432188b71d56185c05b82ab06e2080c1fc864d038215b42e942038066070c4bb91bb1d564c4c03e81050d7a07465db851b0a7d070e0198bf8826f00cc98991bb005a25dc03e81050d7e2ebc527867903c900ce09b869b00661c9c0168789247e111c66040338e8604140808109237601f491f872900ee0ac4019874904fa2bf413f8155914e536a019c105026e48fc15891bb00fa2e1c35083c90202042402880331b06052e9cc8c92826f46ec133814b026e1a7c5c391bb0202042403b807d020a48fc0aa936f006e451c001832882ab111445788a70e920ac20a5c1370d3e04040848741237601f403b8977102622bc0168105247e00dc0e18d4f228d04de8dd92412516099c9b7814b006d03be284803f011a055492290a300a2047c0cb813703a2080c5d18163067a217c50f821301de49dc05b84c517790cf6198863107fd080e09b8509007e055408f83471491074609b8509011a01440cb8691007e055408f834703a214ac105896d0efe158c4b4862f0df21c6c46488330a92136c5248ba2826f14240468051032e1a44851803f13fa1df419e82030a56082c077894512da192c2b189690df204dc3178ba31d260f1446288c7016e22c444c8782867b14240468051032e27f43be8347027e0cf4a298ee521a62e8a1a3c03f25e10c4e5688c5d16bd0a1e00f8d3d02de48f41fb8a3d08c1086e961887a837718bc32189be816324a40748938809b13a4058804d006e46ec23c8ce9058102c610d80b1068e086c0dd804d09d200dc2fe828722760c4a143c4e9006e0a1c8dc81e713260ffa143c4e9006e4e8c2fe86df09d244ec1b5828708190dae40a8440868f086c0dd9317009a13a401b93a319d244ec4c99137228e2cfc63d80c70966027c40a949d201d086e0dd9317009a13a401b86870bd618042ff914727ce3cc410d93a319d206b419689e108b61ab402887c9096e205477e89e4843700dc162896e837713a489d91370cd63b1a026d137068e00a4079821b0dbe1b9486084e9006e01349d184d718f615b410981bb0cea1ffc28e4347818e013686080f30dbe00a4274803704360ccc63d85fd068e4e8c07f8107018a02fc0ff913b1e1e355c6c88251009a099426f851b0af2174c51384c901020a0a1a3c4e9048f0ffc01b421b89d2138c46e91590cf22c6c09381ef03ce07dc0b592f518da4b0c35487fb0436320c3869058828b28644d18335144103ce01480b18d46542445480fc805f28644d18343146d00a62168421005213a43008d4314a600dc0a28332805313a401b824f049a13a41fe8421085a109c8a384bd0612091c2568029005e02c46f88f5d26821e9c23788071cc60d1c89d8f44805f00bc82a8e2913de05dc03887a708de201c75183472276400a058c02f01621f7c3d4881f268239042e2846f0786374c231850906d62424717402989d2451c25683fd084210b421384bd0612091c7658de51e563c3405880290b8a1f7c4c6881f01e60f0c72a8509094e53b225ec309048e387c8128f4d01621f7c3d493411e0a12b6256937d00a236f2256d27b08b601448a244a7a28e064c92086790295116e9be87ad0295103663d84bd16790c5e2fe86e509d213b44af43138dbe13a459f82879326138c31181ef163613b490941d78d461c046ab41ad89961bdc1c591b5042a10c4674875d1f2e0aec4764189807e08020a9ca1f13fa0c5c5d1414b8d32451a099c0510ae903ae0eb899681871584a4c409f806e1e24075818927460a1c05b83130bfa312c04f86a1029615ac6a892cf12be33bc0a98b3f0f922cf435686b9035a18e46a087870a8615941d0913b1726141c14f85e50922005c313845b10de514477687190cb20bcc25680c2813f03ac1438313016e4e8c3c4809f0de235440a986b922c6005c2068544813f0624075808d050e0c4c3c4809f02660944328861d03fe46d43b993991e290c4e05b93a30f120ccc14784ab0d7e2f34378808d0a76176c776428781d61804288833309562f3404694ed0db906264be82c10312052c1ff4189816e0b042fe80eb1d923cfc9a7814307fe023414986bf19de38ac64e93a50b423bb20a9c7890de21afc35c85fd0a860ba40a9853719de03ac89d82ab053e062431383ff04be09ac30080b70bfa09142f58b3f0bca1274143871928a2197c2a2856b167a1f242cd887310620c4c76f846f05ea3d3420984a7207d15169cc808d1dd90ade2ee8602847b097c11e82b70b6645a22a1c705072214da29dc0130c050b263798271057106360168036825f06340974223a12e0b22016c02d0c861cfc016853b044648fc38e453ba8ba00b628884f7005914e6a038a488a6b0e24aa1420991e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1162658033008a1c74274800b042a132403e82710156017c84d40ab899602da03ec07d099600cc022871d09920d3468d81c726f901f601980450e3a002c10a84cb09921e34370807d193e02ac28d8775045902ae422899901861ec203ec71d0f1a13a48fa85390a361ec2022c215099613241a9804500fa0664275834b244a4ed405e836d13a101f62658353042a01143c694ad29ba146c2004045899601f402282710ec5017e9ea8926808b132410a83530f1a01142af805f010327742aa8455060e27ec0fa80150036102203ec0450abe132c264828f082e114c02fc02d00160eca022ca75042a002c019804501ca042a022c02d0016132c2648045051e105c22b83b2808b0d4c3c6802d0016132c264803309ee27fc3b1909b108a210c89386a90ade04ec649400b8016294c06282268027450c2c4400ba26e091407f82150996132401980c7017e0314005871d09d24334009818901da0aa402f878d0dc20d2442280450f621ca416589990395011626584c9006612742b5851b144e072c1fa83f3008a172405b946702ca30fc078949d19be0b3c09c8eca80bf0d340758c450ad6156a009c4c90996510c00580330e3a433427481ca8017031c07f82150996132401984f7001609bc15082ad0552510c0c4909b002624543c69143284631ec1ae887b00bd004e13794432136004a02fd01907e202ac7dd4013913600da005c4cb0e9a0664265803309ee031405f80c701fe132489d80ed055a01f400b84230016344488a84610026020427e81ef06de0dd43ad89508027418461d88a10a1a1d6c1b8400b8066132426580ff09ee44ec06380ed00fa108c00b82ad042a062405f80130ba63bdc0c38fb90016017c040914727321ee40d1401381fe08542658017033213dc2b0856b00260af42d885fd059a05b418f819d82be00da03ec0c5017e031c10a8c6d00fa37ac4538943030e174c43d856b0a89004e301878d20a2075c0094187850602da0b7c61318d9059e81b8527072d055e5c3871c82ab00341c2411d89ee40da020d03700824db481b90bf206e01049118527006e41bc5eb86f3156a2c4417a8fa4808340dc09b8041023a00b407a921722760a7c8358f5520da38cc71387371ef9047681b8137008203d41854041a27617947588041085606da020c52120d20ec47aa80411c6608a416d829f009241b47be82b3030e055c08e830911be3e9209bd2e7206d04960088356821300fc492400785a2001c3f741058e3a13a421c41018fa249e489640f5a8d24dbc995803725d6256437980f509ee2e1c288810120d641bc0ce93711d8e3c72080c4f7170e4bac995803712b21bcc27c93e681eb4bac995895928d20a7c07a82a3236200dc379805d16222f5c234866127cd038680d803681970384065903881c315ac9f391470ada157c070915908b62cb4194927b0d86382a070d1471d423cc411b823500460b146bb896f0716085426581ad0d8a044c5a791fb18ed032e75093e70d46451c12f8b4d0a163cc471581e703ee059c1628ed112dd02ae32e89ec80fb03141c582151da230ec1e8853c806746ec019838d00fa00cc9d186f2814702dc04780cb052102761eb8b0480fb48fc05191bb00fa04140808109013a00b49b782ab01564d543e78617120605cc4578d4e815704940e4409d813a00cc8dd8105170e4e8c13384f7006e515423486cf09b902760518105013a4dbc8dd8b8709ee099c9d1803728aa4f9c4c38f30813b2c4491f8033237601f40808109005a019c05580510c72080401b805d146e451c5a6809d2a862792055d1bb014601f4082810102124d540558d3b03ca4c4c5d740aba37600b4051807d020a06348a3936f1a9d028e01991bb2746028c1c686f281474b7c4bb91bb00ee04140808109014606a405583b2814725dc08280a3076502d65838b9b1739028e01991bb00ee01f408281010212127403290c90156324405a92710042028c3fc8b9713b62e640af815b2141037e296814a814700840d483d1003d00ce01980a323764dbc133923f08b60092054cc7b006d028e8dd81010212037c0198973015201dc5c393a301c20d243099423122a30d405580a302de0fe432640e182020424787803301be09b48dd807d1e3625cc0548077020a48fc354829f0cee399414487e70af5037e054813701be0414118869d01524e8c995942301c245e40cf91bb00ee01f45c3923f0c9a0a0424d931c81c34e8c99591430d3a02a48dd813700ee01f4082810102122e1c2d781c1247e43cc9b780e1053e05543fb827d115e0bfa0aac155004107069d1932b284602a48dd8b87177230d405581c10bce19320e0d3a3170e080a054c30f038200cc054826d237601f408081091e3625cc09b80df2746099c9b786a91946188c33b87b3077a383459f41c181522e1c5bc80a9006625cc0e0813701be46ec08293a304ce0ae436d8e7e838302a4019826d12e60cc49b78ca30c460152054d1bb170e4e8c0e08bb90d7a30d40e880a9058e206c0cf816f038615b49b7820387da13320e1d1bb026e00cc08293a303861a741cd828504ce450a0e8d1bb00fa04140e841c1826e037c08281c104060ecc8dd8c9510362e1c9d187e50426067c16482250ace1162164c349046e0382109d1bb192a206c5c387e50c4218741658213044a1afc1634213a376) (q (ReplayFast.packedGroup 6 0xbec51291030aca28c2002c49d00161f242ca8871221a21cc3df8ed502fe058c0368147136e28dc51780051409051e5b08b59000a29b2088ca250aca4a4c518403d898e03a424e843b08c600f420981ff2459035e00587c90a1204ec26380970e26017c004849d1606270447888ef15fe2c3c1cf8787092221cc4378877106221840a385651616035c5ad86fd088605dc0c6818f0bda191c088949f08c61744209418d812e04ec00587c9161e1244437886100be131c58189c10aca035c21d8009006605940c6871d08c629940368e24831f0ce433485ac831b017c8404177877e18b4822414790e622c436c85ef028e20420b5ce2b21be087c29941479c061abc35885c30c5504ee0a3808f00be00240b5813b1ffe27741c0808702ee15342b2808d030f244453a413b82d6051c04b8033030e1e2409d897f0d7e26e43dd94aa8277023c1ca83910112159409d418782d6051c0198185011e0e54044856502ef1eec22a416d8f0e32ca0b5c05100be00cc0b58185001613341bb837900a2017c04780a3012e12740b68b0f160a286457f87870c92062c0c78beb161615949cc416d812e014402f808f014605b45c78b5f146a278c4db910d10e2244a0b6c097093a051c02f808f014601440b6800b0f92521c161886f10e22184886817713b2268c4e98dbf23fa2b642b289de82ef127400580510f92025ca43886f10c21e1c1bc805f011e028c004913d144a28ac8fe8a310aca02349cc82a9192505b600587c9093a29eca43887114da299450289ad221a26da0b5c147011e017c00480871cfe05e407541659fee3f3c2318fde828f00cc0d2413b8876002c3e4849d08aa05447748d9d10ce0afc09c948724f23a32098c16b05f10466012808e812f025c01b40a38722294204bc0330e3a002c5d4408f8146017c004800b006612740118a53012e3e84555808f00a20fbc10680d309521e1c2cd8871221a26dc54e8705023204c454d8bdb155a3fd4a2680af06f24f548ae91651a1639fc0e3871c8263008c7d08aab011e002c1f780a300a2034c24e84a90f0e025c106859b10e244344db8a9d0e0a04644208aa510e61efc529890b03422ab4002873a823335dc19a8bdb1535028e7d08009001600cc24e802305220fbc555808f1fa2083431780a3098e2a54550864b01c64a042db83cf0bd6072a025c3fd06ca426a015c04b005605dc7848f071dfe125c727402b9d0a3ba408c8fc10056306a025c261009604c40bb8e7d08de3f5a098cf1108de394208dcbf7023604c46e193711c8904c6723846f1bb1046e7128e2126e2377a08cce8517ee1974a9e8fd6821702fca0340ed8e5e4c9a067c05f00120eca042c4e90e39017e01680cf0c86003402f81ff010a00b4019930b1a86501c4c980ed0c72130c2fe817281db4d6498980332616042c9ea82ab12ee002486785d326164022042c05f001a00b401986091de636ac529808504920cca042c00d00be3bcc0048033005a380400680b680bf4c2c01680090066501c02f808501da291423c810b1b7a454c2558c6881db00346f14085810a017c076800d005a092c893810b140e3ba2042c05f01da0034016800b093a042c0428a7b135e2a0c50387871dd2210401f825910fe2a0486f823a810b017c076803327aa02144bb800d005a35cc6c3821b1b9103b6042802d001200cc45f835101d9017e0c68033001a25dc042802d055609bc9ea94070016017c63d889b046e0b7431890cf0c2a18644678bbb0c99017e006800b099a0214019810b27aa25dc004811900be120484d405f805a0aac1378237219e087c02f8a47198242ca08cc033005a09bc0048632810b02140c6410b801a02aa042c0231aee023c7d0802d066a021454d40ed805a00240198277117d03ae2558ee8818700cc01481a480f301e413940bd8422002c59240ab8422002c0198b2480fb39943cc40798e12485202fc869015901160ff8cd2801313dc4ac8079006e45d420d84c7001a0ff420b803301e20114234852700fa002432e85bd0d9e390c796879b20ad002601191750a1238fc794907f007a009c3a88177060243243d087a71f061f8c3da81470012046408d827b1f5208bc83a40458066105c27b895900f200dc006841b2362011402f407d84a63e6a022c0370de601147948cd120fd017e795907d1c82420482a8c57004e09541f240458cba4f9a009c1930261002e26584f7008a004c05e805f0156002c26580330941017e265805f0d46105c022800b099200cc03e942480bf004c5298045002602f42fe84170016017c1d940bd819e190a02fc0130066105c26484cb001650940118aab01ca08543c681990102104418d854d0ac21cec0dd8290802702ac005821509961324019942527aa0394009841713a202f43c6805f010210442b1854480bf085405e800b008a00cc26484cb002602ac9ea89d1082e00dc3c6849d00be0ecc2da86391d1e25dc30b82ab06c2298c0c387190ba60bc457f87af076e158c9148b0a817b002c01984cb0992004c20b9425008a1a8c03ecae900bf0ecc067863a8027132401984cb00260114055826f09ee35ba009c05f0666132c00986090992002c20b878d0332133c36889dd0765004e26584f700be02ac02284cb099200cc009903b0675004e055804509961324019878d14d2004c84d405f806e) (ReplayFast.packedGroup 6 0x451a043c579076a47cc7b0406d898e115a009cd870025016638e9020808b0ccc075403d811e0aa404780c70006002c01e80590012017c04780c7007a03fc08381891dee0114019806d09d2519c17084c71d5254d2036c03d1f72002402f9535011e041c00480331d52120426385f9050604c463d4045807a023c07f80c7020e062405f800300be0024005804500da3bdc2bc80872732264445a4087811e031401987dd07e23bdc047810701fe000c02f89c101260c0415088a7203e344463684071c5624e2036c08f018e000c00580598af2023c06380030ba62b4c6884045811e03fc06381070312031405f803312fe3114406800b000600246d4403d811e031c001800b0afa53b400180450f5a16d407f808f018e041c02f8009007a1b9c1a488631a7609942e99534807b000c02287ad007a023c063805f001600cc13788e3062e1b940ff886300b1011601e85af011e02fc0628033010e1c74650826f008a451c0618602808b00cc043871d008a01b2043c08f01fe031c08381890006017c18c827f0ba612ac77b406d81fe002c04780c7020e0624001805f00120a8459580598c4e1c2c2bc403d80da16bc04780ff018e041c05f80c50006017c005803329da1c7461c81ef007a1e3c03388630b5e327c230870b04320164121403d811e03fca7680330e3a097c0838cd3007a0012036c08f018a041c07f80030012002c01987ad29da097c9bd803d264e001421a835a807b08d40b740058b6a16bc04780c7020e03fc004800b00664c9c69d8243086a099402c84cd08963d62001c003000a13a4004800b0066014401e87890d421a6c37081cb010e07bc0f381f7280e01b408a8caf1291021e0028003007a13a400480330396023c02f80871dc6229404b87430561025e0028003007a13a400480330396021c06a869b19063b8c02886a1011a071c047805f001644ec40684cd04ca0d9c2a88097013f4e6477b409793f22d5c1538556810f0014001803d0dc20eb201ec003007a00141a9834d038e00cc0338097010e501ca824097a4821d744414087811e02fc0018005038e00cc12d833e807b00141a9834d0006071c0478033007a04c4a82403d800a0d4c001808f00ce0d3427481c700be002401987650d922d3401e81cb1a46120431382a1076500f6002834d169a1b24363832100a2131c001800509d2071c047805f00120e6400a80170e8615941328455057a0eca009ca7b03d24632002c013000a0aba009c005011e021c00186a1011a03ac0018013000a023c02f803306661d0c64e81310632178423c4013800a004c014c6bf0619004e047808700061a843c4800b193e1c0c24240058006001400987890d421bd4128860103fd004e0028003002601b401494e10d4d00a6009808f0066001401e8029043e000c13784c7027a123c07680e5017e0e441ee87c6802700cc01e8029098e004a014c029000500f600180f3000a023c0198003001209bc10f802b007a510c243939d137501b6047803306d100f604780330a82042c95c402b804a33b484d889a800b0024019875d0eca1e440028119228e1b24015860311360a6c137402b800600a426380050232451c36480330027002449f40058eba00cc3b28791000619cc00486a10d7e1b7c35e826f002633b484d80a88007023c02f8051012e00f4001809f0032159414f8005053a054422a4005811e017c04f80190722025c3ae8565007a1b24002806d27ce127400589e100a200bc690886f1076000c26683fd06623cc401981310682142400480f105520a7c14e843b039a115490e801b11160c9c11e8def023600ac4ec409f8006002c266806d000a00cc0478ea1066200f4098809700a2017c0048e2b065a0cac6de809f07220f7416f90971ffe1184636893d08f5027e0288dbd2965000e019808f000a01b4198803d0262025c00484c7013e000c19682b705c5027e0368005098e00cc0478ea1066200f4098805100be437c8ac8dbd046e08d415b8c4b043e027c1c885330e8d027e86f80e900be00240ac88cf09023d2c23d8107114e0af201ec08f000a0cc401e9146808b53f40224097800a0cc402f8097013e451c00e8332813f017c04b805100161fb402f809700320014028808d0662023c00480331d42057c098832b003e233c281892f02d633c204bc00500da451c1988ea10066057c9f38051011a017c00487310e7a1e4404b86c30d9224d445d809f1a7a49ec32e9399056e3ca204fc005228e1b243b68033011e3a84198813102be0144046805f0012131c49f823d050e0c9a04bc067101d01b60028331011e00f6004809f0de50016019813b000a014401e808912fe061435f808d098e0024019880f03fe121c9cc8c69016d00f6028800500be002c0198bd50f1201ba002c571011e017c0198005014601ba002c13b098e025c24e80d7000a28a45a98b8110f636d40b6400581ae025c02f803d000a01b4840403d80661b34037400581ae002c3e4813b012e017c0048033093a01b40a380050b2a0afc09c887310de20c44308111087600f40b285f30e3a28120a3c00b0f9212744f189a313a615943c3849106fa062c4ef88710dfa44342a58467035d01b600587c9093a01b44f189a313a615943c3849106fa062c4ef886f17d61bf48d9406d80161f2424e859510de202400283030272))) (q (ReplayFast.packedGroup 6 0xc3ae8635000a023c02f800918c24aa415884dd2a76463c29680b4807b10842d2402b806600943b680030eba18d40ec4029806600943b680030eba18d40c282ae8027004c0149127005500a603c8013004a1db43ae80030ce618d401e8028805700ac00983531d4203aa015c013004a1db43b2875d011e00cc108952701ca039c022802b02122cc405883730d7e08ca022c0250eda1d7400186350d760112015c013004a00cc015872503090116019808f2a4e039c0638211004a1db43ae80030012002c31a86bd07322c92015c2110026023c01980250eba1d9406393d5047e0f340028009044e00fc488852d14e9004e01287650eba023c004803300261c7432b8791008a0844063952727aa039c074850f19e61b2449f802a808b01b401980250eca1d74009871d0f22195c02f8009008a01640318ee9008e3f2c0dc8fcd0cba2c3a036c033004a1d943ae80130e3a1e4432b8325267a151a023c033004a1d943ae80130e3a1e44047876d0006011c1bc85d3069e09941b88ad327a9011e012808f002600cc32b87650eba1c743c8804500b2018c7748009000a244402f806d05523efc7de8dff1f163eec207804680db00943b2800300be00cc9ea83a91f7a11bc73c4063804a023c10f80130066195c3b2875d0e3a1e4402280590006017c0048dbd029e048408f880d07522fc42e98e791f7a11bc7d8405980661c740478009228e1b2411a83990055011601980130e3a1bca009c0250eda1d740018009006619cc31a803d0d7e0a64137400580c600140478059018e009433d876d0eca1d7400182a905421a94022801306ba0b5c1b886c91ae90116012876d011e0164150867b0552018c02280ff020e0f4405f80c7018a1d943ae805f00661e442a3826f06e230e42dd812d0c4d018e002805901fe041c1e8808f017e0314012867b00661764a76825f1da234c40318602808b0014012876d0eba000c019863503090016012875d0066001437086e308090016012876d011e016407f8107008a1d7435e81ed0cf632bc35f80c703121d9402f800900660aa41508ca30c4e03b4002826e808b009402c810701fe1afc04780c703120d2c02240138006174c1cd805f00660614750801280b301f402c8ea100d9016602c803300fa0614037808f27aa009433d87650eba002413787910b76025c364802b098e24fa04bc22b0006023c004800b0066127436590fb228e143c1218a1d117e08448cb812880fb01bc02c80798066009435f897f0de501be012806f0d7e1b8c186802500de1afc87d805f011e00cc9ea867b000600243008857143a02ac1cd85d300fa0ac2037c05f00b200cc0c282af004a023c9ea94070cf61db4004806d228e1b2412f83271b460dec6ba88cf08c24944a9d8b0080db0164019806e80b3000c012867b06a900f637086a4804b000c02c83db00be023c01e80250066549c072805900f202f49ea9407135608440018009001601b42b380a308aa1a9404b86011cfe232c23c4097806600f4a0393d5004a02f429f89ab00f200241468097006d01b6001800b0ae625cc1368cbd00da157202cc079017a00cc012803d27aa0844001800b00b21e3c0548c43001200cc8a988cb086902a6001800b00b21e3c03c80bd0066023c0129527042200f4a03805f00120cb447183331cfe03e44fd82b10ace1534a06818680b301e4019808f004a549c01e940700be00240fe8059015203cc5228e7e81e701e405e8033007a501c47180d78a1600da054c033007a501c03c80590656023c012952703fa08449ea805f0012143c8cc84ee80b302f4019808f004a549c0fe807901ca00f49ea9407096a26ac10880030012002c08481cf16620b9c467888b065a0044054805903361382054c03304220024465828c80f302f4019808f004a549c072803d27aa501c25a89ab00be02a406b87c50e3a06140798c9f021601e48ec82b1065e0494113410b81e600cc06b840481e700cc06b81850e3a02f43e2808f004a549c072803d27aa501c25a89ab00060024005875b0dd610d48a988e902122cc446792250a5a0e4c64740d7817a00cc04780252a4e039401e93d5280e12d44d58003001613a421e808f0066000c00487b1029a159c28d8435166214fc17283fa815302f4019803d27aa501c01284b51356000c004875f01521ec4274851b0a7e1b52054c7670ebe02f4019808f004a549c072803d27aa501c25a89ab04221f1438e823f065e042459880a8817b00cc01e80bd004902a63af82270022222a043c5b10bba438a012c0030012002c0198025010e02a42be831d0af2154c64f878f01ae012c076cd571601035e04380b6819f0e6c2e98ef681872afc4de8139142902a601e80ce8147211434e878e810f002402f803d0766000c047803d00be131c86482b1001613c44ee8b430afa0094019940700123014296853f0d4a021c21a828d012e03541658ee9127e12aa04bc331127e11e2043c6e50bbd009601e8003011e017c0058dbd010e009426390c909e20ac2012c03f0d1236f4046852902a2021c50986850016000c2bc8259007a00cca0384cd004a112c04b8331148a215c3794097806e00fc0a88259011a053c2798529004a021c3ac800b063a284c004803309d6072a043c03f0d12002c02f803d000600240434025811e00cc0c2802500fe) (q (ReplayFast.packedGroup 6 0xc4042871d008600b40008003007218f40318041038e147c2e3803c808300ac031800d008200c40428043005a000c519803c80c701040218bac8083000402084b713c501060208008807b00f45b640418082000425b8bb3000b00ac018800d0e3a001400193171c7101060318031001a00ac38e8687010a0cc4000800300de12dc25880b7086e01e41e78041149901be3c2820d00c600c4006802b0e3a1a1c00280af0662165c236817d027201bc0048079801a00c40428003279101be00084b7165d018e021943d000101063c2813480570034002802b00c601bc12580430006454c03c944f0081018e002806f001a00c400184e90496018c8a98d6080f30034018840480ef4eac21880b680db0004018800300d901be0008a7b096e010c53c40638062000c0ee40438006490c0018be1001200ce0068031000612fc2748d490d5500360048033001a010c01b40338062018c001803328d238e2036cce90c7a008c3fe849480c7294c019c033016e001406280bf006e003400080631d9a2cf2031c00d00860904018800329da350c4a98e3880871414000400d801200c4001810f008600c40018431008600ec006916b042a00c40019243236a10e43ae85db035a33a4089838b057631dc09186c5169e14fc27d9137018e15ea021d13922d600c4001804300c6093c21b4063a2d600c40018ce9236a1d7406b4043808645ac018800302e2043c00191b50ebe139c0188f75210e157c04a89050e2e09ba030cc5515c1017e0188c2880b300c4045803521b24dbc02c8241048d0166018808b01c1015e764934f0626050c854404fa5be03d2026c057009300c493e4047811a024477b40458006135a020c0010062000c23b403d8062000c89d810e807300c40019137021d00060188003021e000489b403387fa0022002c00500632e1c004402b807615fa014c0b3005d00966a7861b0d31004e1c289748013004c05b80010966000c0048d1f021e05249b780b70bca03d41a28bf5167e00da009c003001248fc0874009a26e0004009800907161c7a004c001016e12cc0048a7b002603a408180bf00c201dc00080b709660314063800302920aa4985936f09ee0a8461a8f4312862cfc4fc8d8e80270004005c0b70966127c5c74009816e091452991bb000212c424f84b317520e2c5c7400180060024032810f00120194000800309ee004c20580c5044e0094000874d05420aa4156804d0ee2002a012c001001201940018ce9018a15fc3a68993002613dc30191470bb65162005c003000213dc3a682a10552013400580c7201e2f841c18b2a8017000c156800109ee540a004c009000640dc00084f6801300248dd825d0776002c01280bf00c20a941568003018e1e5400091bb00624e8c15482670042250c93d80b7068a00a4a2389f91f6d00a613393a30006451c59f8be516da2f242e94025855a02fc0308003018e1e548dd803127464dbc15482a104ce1c8c22e894308522f144fc8f1f0ba6451c9cc86a10039004e00080b680174e8c1dd800100064dbc9df8d1f029200dc00580e5016e0ef41a28bf5228e01540098e8112ee02b2009c3bb068a1d5c989861911f23a22005c001077646ec61a81490006347c9b793a3001602dc1de834517ea451c02a8be517722f24989872080170eec001875680032e1c0008009800638ca000c00300022e1c00584388003002415082a900062e1c6748001001640dc05f80c7018a00341fe80f10bd615fc009822704be1804012802f228e3cc452383270c9636f4286802902be032c3e489e116ea08e49f44029800614249cd86a710c9009600180f11fce3d9479d85c5056601241308509134219b2009c009018a1f72000c009018a089c0058009018e00341fe8001002600943008245000640dc078808d27ce14247f385c504be09840248f3a804b2e1c00184388003002c0008013970e000c0824001800609145c383fd01e20002005c00b227200940098003077604dc5c383fd01e2055c000c81500021e943f982d4804b000c1dd8009018e01040b3900f05420e0a009d1390016055c0048c4300060034154801316da3c7c5eb944705fa2c42009c00922ea142489c815705520ff40788003077604dc5c3881500021e9c3da8ce9083a097c27e8c6d022e3c7404d900f004e0f52005d31700132e1c002c10f0007000c0478009001612740128005002600a436f802b015e031c0bc852d003e2e5c51689db173a243c583402b804a004c01486df0d7a176400287650eba023c02f8009006600e4015898907f20fcca93848104b2037a01cc025002600a437186bf0c020c32015c025002600a43718037004a00a435f86b9005642c402f808f00664f5400986df0d5a000c004800b093a0ccc59f8b3d18f6215c7e8871928a23b7c50e865905ea0e840278b13290e1c540df402b804a004c01486e30dbe1afc00280090a5a007c02a8036805300cc012876d00061d740098635030a001404780090052079c0fb813111a606248a3852d011100a60098025011e00a412f875d0eca00cc3b680030c6a061401e8005001213f401580ff020e0aa401c8c6d114e14b400f8093160d00ae012876d0066000c3ae8635030a00dc00980250eda00a412f803300061d7431a8185228e3cc43618327002600942ec8603098e1db4014825f0056) (ReplayFast.packedGroup 6 0x1bb479686ad0d22001451c89e7174e02cc29884d91caa007c06691f2808300ac00e8509011a000c03a856109fe45d400f401d8a124e6400e802b8c02032a00ec3c50d7a0234272878d14b652b4001826d0af6033c041801d012a429c0ef8ceb227609e41dc891d192500763c686bd0006033c880946d0695005e0c581bc801b00ec04d400b8006002c016801901961dc49c6400b8196000c000801c8007000c3a186a100a2023477b80510d424e62001c0030d3604346418561202202fc08480af027e0144350808d0e7e1d0c3c486cd0196091400584e906923cac7948f170b7a0ebc307800d07fa117c78e859f014e045c76e8f2504b6087433882751d950036023800d078e3a02005c69b021a0144350808d017e02bc084813f0006032c641876d11c200340058f1c8007000c0578051023602fc084813f0d36043464186450e861a8434380ff06fa50f4056859510e621bc3df885d10a620ec43081a10a2a136400b8ae115a22b3456b8101272210ec1e791f318e62b741e98ada802f13642ca886f1076023406c82c500ae031c5c7847f243a0f3c21d8c7323e645fa001c0af017e1a6c0868c830c8a0424028868701fe046c09f802b00de50f4085807d00f21e1c2ca940b01c621cc43780412502214c41d83cf0a2a11f426c843b23e631cc00b8002814f354c17593d10226029a086c6a10e521e2464f86bd0e86047465184cf0d361f5c312810d25620464087810900a22c2458593990365047608c87291aae1cfc350805113f24e64a7b41198d420e5a087c7290f12327c35d82cb099e1d0c34d86a100a2034488c808d01124e641788edc82131a8406240dd811a04ea05cc0c7025202b4058926d1fa2200a04ac3490931024e016904480cf019c0654085851621b2041c16907d101fe2748b1a80bf12dca8b40538bf6450a021cb4d0c4500c64569037081e017a012c0bf01ca1a34055401789b600c2008c0bd0231000605f8043005a004498580530a221d3400b82ab012600fc012800080a7005c008802d242e43b4049404389ca0044029802d0086032a029c4f700b2072a00bc73f0c864d540878155005a032c0a1801702aa4c9c3219355021e4dbc024c4f70395005e016801326aa190c5fc810f12290046009802d087e005c029891500224df402484f70106233c1769333003e01fa041c0110c860aac9ac843f002e014c016891526fa38142578dbd025901269aa8011805a10fc00b8053122a15bc6de80110cf21a0c27b8c05009100463c5802d087e016400b8053122a03740168cc105560a8c363801105da1c148ae879105a607bc4c140118d8e004400d8227046e328200bc083010a0bac1748011002e08a494c82a310250216016867d0cf24b3404190fb087e13dc2b58037066e2ad400f4083a6aa020c15582eb05d204ac928863a81074d94041407f8d2a0672036c0bf00c7039c01b4053805a014c35f82f68093023405c80368027004c068404387be050a009c511008a00b40218049055a00dc713801280934e8c021c0cb0a22010c10f813d07960a52021c51100b100e6022904e802717ac05685110c52051c009804300da00e4a4f864b00c5004e0098033810a00cc19a80408027032c35f8511005a09342fe8e2b19de0a4c02482ff07f245640e981490212004c0228122809300b41268cef0bfa0a4c35f8e2b0a22012403f8773012a02bc9d1881480ff00b467780452626124a024c511005a00fc024807f003604740229090823b1dcc04a811d077601da0a4c51128862eeca7480451591051e36680bc82870164137413d8a22011206fc60d1dd1022e1f1867e80bf12942358dd0808f037c89d856f0ad6028c04b85610f160e1c7ff8eb30ec216a438091092276017c8ff80a3210a007c02388a3138a022c0358310808f011c51d8b1506fa2d9206fc56f00be037c98b84e90e6a1ca42b780b5134e193a06fd13b01be00ec27a8051016a204a06fc0df29d904ee9cc8b571ded037e12d80510146466c52180df22760d34350805780ae02fa09bc0450e3e02dc81b8a0b081e2d22098c0ad01ca0f04055412d815e03fc07280bf13ae02aa000c001048d015e00080568027000400940ef800203ba094c001062504960008152824700041b5405b8002016a090c00121b5046e000820880a700040294119800214ba08bc00103c504560008e68822700041af411180023e52087c001074d042e0008296820f000410341058002338a081c00108a103fe0008ec881f3000476340f580020ffa079c0010a5503c60008b8c81db000460140eb80022802074c001179d039e00082b481cb00040cb40e18002057206fc001265d035e000877681a30004a2e40cd800253ba065c0010581031e0008ee4818b00049a740bf80023cfa05ec00112dd02d600087c2816300045d140af80021102056c001143d02ae00089fc8153000471a40a38002309204dc0010199025e00080d0812b000426a408f8002085a045c001129d0216000894a80fb00044a240798002258a037c00112d901b6000897880c700044a3404380022482020c00112ad00f6000892c807300044cd40338002246a018c00112cd00ae000896a801b000426840098002134a002c00112e1000e4b480018012001400180010ade00ca001c0030062043c0008211018e01b2000c02b001a)))) (q (q (ReplayFast.packedGroup 6 0x15432e80af006602fa02cc4c1041e483202ac4c10f021c4c3e088751132009438986d30eaa018487b40338d1a33340194053817e13dc065860101ce02ec01b404b8bb206ac0434031816e004c02280a90061011e02980c48083446c03e402f827e02fa014c917033d007e00d826e8033023410f874880230e24932400d8d161e2c00680290032000c39480110b490066017808b00523ba400c800d00f6105c000856b0f16007c37881f9192600042b0856b0ade025c051838707ce1402017c0190116003403d8417000215842cf856b0f1615bc3b2876d00d2007c40e876113f6028c6494029803201ec00684170ac215ac3c584e9003e00a43b686e31a0223aa014c5610ad601ec0068417003213a400f808b0002167c3c58029082e1d1c7ff86ff080607c420f84210912274200cc07b000200340458417003244ec36e401980320034000856b09d215bc7a080dc805344ec407806319250066045856b1dd2057c02a80030b2500362b5800d078e15ac006856f005e02440008029008e006403d801b009500be03d8001001a00a4023802f19260d94a3e80b6805f15ac1e34029801a0104774801d00b215ac2b7889b02be00bc01489e5032247fc72a4059801a0104774801d0ad60224138889b02be53cc9f34041803a15ac2b78887010602442f7803702be00a41de904323fe3aea006c00d003a00462b7856b002201ec262856100b2020c774802f0082036c5d540598ade15ac008807b098a15840458ee9005e010406d80bf0686277a006c0810ade15ac02c8001001a0194000814a80b3020402c807b098a15842cf913b0032018c1ec855508aa340403a40818ad645d202cc00b227601ec2b585610f16167c26280810ade00049cc806e8037006c02c401980020eca006c07b001a018c00c83d8811b001c158408b8ad615bc9cc408391262c4203dc56b22ea15bc000875700cb001c04b404f99221d4a00dd32b006e006c3668035a7ce3e1c05e401b811a02ac041932b247e46ec135807b26de19e4003804f006a139400e8d8900360ac407a88dd192e049c999954a8037020c99591bb04d600746c4936f0cf248fc02780352a760194986954b00360902032d23f053e0e3c07a808323764dbc135932b2846450c00e923f0cf2001c027803500ca34541209159122a133c049808b287a02fc07f80e5015a2e94057408d806a023411340938b76113c0048c5e811b02ac12e932b09c603d2044c0df1e51020e041932b2376310c05540838d9a4cac036403b87220092019c3432175003600187430e6a00342b280670105003664887430e7e000c04492410ae200cc00682b08067000c04492410ae21494294803b00661d0c39f80970046034c0768eb1206e11bc0d34089807600cc394873502661a7c81486b713010036050800c807715842b58003013215843a1873f192200ea019c05100661d0c39f808900770ac40684033807600ca044c0630e6a1d0c64885650105003600682b080c7120c18385610011015e29480c5017e014e07780ae800f001c02882a100760aa407c80b5102602bc05f80ff025204e485440078552014c03180cb048a015c28482a100760ab404980e5011215fc12d8267202e3844046862f000e3d12044c0f900ae0aa40298ef700c60a8401d82ad017e02bc09c809501fe031c07a80c1116a363c509808925222084094409581960aa405f86bf01f23bdc09c80ff204e09741f8409380a6018c065805700760aa415680f9012a02fc01280e7116a024c7df87ad2211025677b833104ce384405780bf027205d407f856d0261001e11080071ed9024e45a85670065023604982211e8d014e029805b817e0234072405381c2030403180cb00ae0a8415482ad1a2211c42199291032a484c68b85bb0ada1d9c3b2805b012a4cac0298058812b17f409b8e39086a0f8c004405b817e00ec07c802526fa01740b2857f04b6099c09b85e907d60f8c02d8021038a229a031d31700c502361bf812880c7032c86680bf011a096c6218062811b032c04680bf219a015c28c804f05420aa407c826f012a12740ea809b004a0cc41a6812d21a615b4079812481370cc40729205069208b4057853501fe15b494880f30171025607280bf00ae0a8415480f9086e0f3c04a9205015e14d407f856d252202b4094837f01d6403a04ac0e5004a02ac3be80ab066202bc1a6813521a602c2046c0bf219a00ec2bf860100c502260508a1300664a442b381c513f6442445388d90b6a3114177405785420aa407c808900ae01446c4847101ca04a408180bf06fe3bda02bc089054200ec15480f90136025404e808d00ad02766c48c5b0ba5025615480f9013d0236005923881130aa407c808d018a022407c82a900160442046c05101f2031408180e5196a02fa044c0bf01c21f8407f4085811e0802041cd8b1ab6002c3544079872a002a03ac0150036029469981f480df39543b48f2a808302744ec4029805202f2019c0a10135007600186f2800b142404693990f1a00740158005122a02245f386f304ae508c01981450d72000c05982630af6033c72a80b50146443c2268b66800b00ac00e8509011a4e643c680bf066201042bd80cf0e1e00144b986e10596288c03781811d5e263c1b191f3001e077c13c8085091a10da037c4e51926128c06a842e800b) (q (ReplayFast.packedGroup 6 0x14016801b000e07740018204800b00dc007800504be087c00580f50006000404686bf09c60e8c03f92cc801f00142fe800b053e0aa412f821f01ea1e3435f8d1510c6010c966400b800a006c12f80f500061afc8ac8e2b00a6017a002c00309ee0014001821f0016006c00f86330d7e08d4a33909b0dea0bfc299805a800b007c001800514d233b427b80098036426a002c00309ee00141c7801b003e000c319923d0535001600184f7011e087c154829f0036007c319800517960e6a002c0030d7e0b7c11b82350042253463882230646109446888690689000e0018005005601b2002c00304d2032a001c00f00060014379801d001225cc00f8023232e00fc9228f6b023e18c41214009801e000c00286f30046007c8cb803f0a22006c11384350bce067c00b8c8d029a0a040084005800602fc023800301f2003c065800300ae008c288801b1832072c002878d0ada52b426288172069001600481fb0765000e00380030046003c00d8439003e465c06584350032144400481fb0ed602ba001c023001e0014065801b002a1b9c001826d0d5230640e58ee31b15005600780cb04b6001405f802f053e002c01440058046001400d8438800b003c01185110036001c21a803300060014046895b07c6023400a810501c10016007803300061b84373801b0196001c1a4849d066200140638023086a02fc288802707660e6c06a81fb22022122019c00f0046006c0038511086a0ecc58081fb022a4fbc0e64023804602fc02385270047003c01186f3017e1a1ca11801d0776032c01986a90d72362c470877b01e6035c0628985015900ce00780f70047008c8ba4029818a02bc65b80e48047149428880bf0036001c014800f0016023401180330ace013a019c0e11dee06d45b680af027200f2011c00f27f6144400d8007005202349b680cb048a106c01190c30ada159c64880e88047003c00580bf0a220ff40708ef7004604e407f402f800a035c7754029a2ea003c9b68005017e032c1a480c7066200a42b6802701d602b2014c29f000a02bc01480be804f02bc0b0837900a20e3c2b680e5025203cc05682d90df60c549064017887210d412c8019002e0212007c035001d007e00f80ca801f00dc05f800f008e003c02b80bf0192001c00d8353069a1444013808d0a4e30640e5849d005e01440128140805f02bc00d8107060a07ac12c90d30d8e443c0194027801e0d4c10f80c900360d3414f80af0156149c0e583cf004e01441c7802501ca1edc3be81350161009e28881511b7a0964622847303f623a2007c00f00ce044401386aa801f1444017808d017e0d4c0648007069a003c07f80510ace35ac012855b19220782007c0af0a2204e429a8ef701ca0df4094800f03e609fc037910508ad00ce05589a9015a02c40928841004a04e402880fe805f02fc064829f000a0de405580af005e01442b6802501ca52dc056402f815e00a65b880fe802b00543cc4027a4220eb2011ce11202e3bdc696802717fa01c43d5889119ca406200cca6111c1005e83c8008802b072c99081dc8027011403b40118de600a429190d311850016009800d00fa2b8400a84bb000a2b8c0088ad9298a26f400b8ad50bde01ac1de84190a2e2144417401780220014009800d298a01840118511285100460028ae30026003400a8ae115ca1dfc03e80bf0d1a004456a85ef137a01ac1a18182802300145718013001a2b9405f868d002a2b843bf807d137a3cc4105935315b6157c1e28016800b01f45708013001a0184572877f002226f410580bf00322854020800507122b64932855f15b9006600c883d00260044570807d177a158c2628add0d662b5a00cc0bf112e4434009800d00c200545708ae50efe01f40178a150066158c56c8add0d222c82008c0cb00260034572807d15aa02fc4de820b0022443402a803306620d2456c8acd02c249da008c0bf15aa004c006806115c22b943bf807d0416006456c856d0abe2854020801115b9006641787bd00fa2b8425d8015041601ac0bd84150032056c1e7807315b5015656a807d15c212ec009800d00c20054572877f221a20e4428889700662b641de94b10082158c56e8b210a261a1c26d8a7715b500ce00a807d002615b42af8a15025e2b72017c0b3071206c200cc20b00d652ba00ac01515b200bc4de401795ba076c56b4015802615b4061401395be004c1bc807d15c2008c3c3801500aa0e5400b401580322b9456f807d0046004c00a838f142a02fc07d89bc80332b7c03e8ae10f0e008c009837900f2005e1c88a15002e04a2009cadf00b21c4c00a80330026032c03186bf069238ac16f80190045018e56f805901e226f40318add017e01f457084c1241a21c48868449142a21bc41d86f900661e04566925915aa0cd40b0885f15b2032c30080230e260054030914b0e961acc181868715ae4c949028adb08ea0f848d38a7e80c72b3405f833502c2217c56c807d0ace03ec50a405995be2b94005805880bf01141ce401595ca01f4570820f02521bec3d7805e801f003c00a827d1025016679880bf00b201f45718785137a507c485887310de2b343df883b00a2285406183ab10824b2c0ad8adb15aa1b2457088d513ee2b5a02cc4b900f90156072803380fa00cc055402380462a52019cae100b221cc43888b1112e) (ReplayFast.packedGroup 3 0x2400784e9039607740018001000e0812007c003016e003c05f801b000a004494e8e011dda0bf4141401180060004003801b04de07740e58a110765003e00480030036001423281dd00ce1d0c7ee86348013000c27b800f000602fc00484f7000602dc00d800500224a74700805d0505004600d8003016e00141ac9467006a418a004c00309ee0024007c269000e006c00180b706b2001400580248013000c27b8009000602dc00d800504de072c1ac8ced264e00ec91e400b801a00c2004c00500120e441c7812c8013097c001800513d6180c351804b0d3205cc002c0cb000602dc00282690012000c27b40098012))) (q (ReplayFast.packedGroup 2 0x54029929d1cde03f400080b71c02194c1414001800a000c00a86031cde27ac0078001011a002401f804b0d6a42c2007c01100120014001801b017e003c05b801500a627ac7378e011dbe00ec17a93330e310056001801b00920046002800f000602dc00d929d09ee00941ac400f80ae002600184f70036) (q (ReplayFast.packedGroup 1 0x400680050006006c94e8012800f000c05b8001001a01440048003000e048401c400780020024001804d000e43fc0054001800a000c007801b017e) (ReplayFast.packedGroup 0 0x344065800700a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38407 : (runProg 6 (evenMask 217) (s38407,get4 s38407 0) p38407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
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
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h76 h82 h87 h88 h90 h96 h102 h108 h110 h114 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,Z7695,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R Z5059 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1821,Z5853,Z1821,Z1821⟩,⟨Z2693,Z6819,Z2693,Z2693⟩⟩,⟨⟨Z183,Z3769,(R (R Z7848 u44 44) u108 108),Z183⟩,⟨Z1059,Z5271,Z1059,Z1059⟩,⟨Z2004,Z6094,Z2004,Z2004⟩,⟨(R u113 Z2956 113),Z6975,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z386,(R (R Z4532 u32 32) u96 96),Z386,Z386⟩,⟨Z1304,(R Z5522 u90 90),Z1304,Z1304⟩,⟨Z2131,Z6438,Z2131,Z2131⟩,⟨(R u127 Z3152 127),Z7129,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4881,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1508,(R (R (R Z5714 u32 32) u96 96) u120 120),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6619,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),Z7473,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3641,Z7733,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z5116 u32 32) u96 96),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1850,Z5959,Z1850,Z1850⟩,⟨(R u113 Z2743 113),Z6845,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1108 82),(R (R Z5365 u32 32) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u38 Z2032 38),Z6146,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3003,Z7000,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z437 65),(R Z4749 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1377,(R Z5561 u90 90),Z1377,Z1377⟩,⟨Z2171,Z6487,Z2171,Z2171⟩,⟨(R Z3201 u46 46),Z7156,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4906 u76 76) u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5739 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u110 Z2496 110),Z6670,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3351,(R (R Z7600 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,Z7756,(R u65 Z70 65)⟩,⟨(R Z967 u81 81),Z5156,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z1875 38),Z6007,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z2804 u102 102) u114 114),(R (R Z6876 u44 44) u108 108),(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨(R u24 Z1188 24),(R (R Z5423 u87 87) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2050,(R (R Z6274 u44 44) u108 108),Z2050,Z2050⟩,⟨(R u127 Z3056 127),Z7034,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z476,(R Z4796 u120 120),Z476,Z476⟩,⟨Z1409,(R (R Z5606 u32 32) u96 96),Z1409,Z1409⟩,⟨(R Z2240 u108 108),Z6530,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3221,Z7343,Z3221,Z3221⟩⟩,⟨⟨Z709,(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),Z709,Z709⟩,⟨(R u38 Z1730 38),Z5772,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2544 49),Z6712,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,Z7643,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R (R Z7810 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1004,(R Z5222 u90 90),Z1004,Z1004⟩,⟨(R u38 Z1928 38),Z6056,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u24 Z2875 24),Z6923,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1274,(R (R (R (R Z5461 u32 32) u87 87) u96 96) u120 120),Z1274,Z1274⟩,⟨Z2089,(R (R Z6331 u44 44) u108 108),Z2089,Z2089⟩,⟨Z3101,Z7107,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4849 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1470,(R (R Z5661 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u110 Z2377 110),Z6562,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3251 127),(R (R Z7418 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1796,(R Z5820 u120 120),Z1796,Z1796⟩,⟨(R u113 Z2633 113),Z6739,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,Z7667,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R (R Z7707 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R Z5070 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1828,Z5858,Z1828,Z1828⟩,⟨(R (R Z2699 u114 114) u120 120),Z6826,(R (R Z2699 u114 114) u120 120),(R (R Z2699 u114 114) u120 120)⟩⟩,⟨⟨(R Z191 u76 76),Z3793,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1074 u81 81),Z5299,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2010,Z6108,Z2010,Z2010⟩,⟨Z2968,Z6982,Z2968,Z2968⟩⟩,⟨⟨Z397,(R (R (R Z4543 u32 32) u96 96) u120 120),Z397,Z397⟩,⟨Z1341,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1341,Z1341⟩,⟨Z2136,Z6450,Z2136,Z2136⟩,⟨(R u127 Z3163 127),Z7135,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4888,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1519,(R (R Z5726 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6626,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),Z7486,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,Z7739,(R u1 Z39 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R Z5138 u32 32) u96 96),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨Z1857,Z5978,Z1857,Z1857⟩,⟨Z2753,(R (R Z6851 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1119 82),(R (R Z5369 u32 32) u96 96),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2036,(R (R Z6152 u44 44) u108 108),Z2036,Z2036⟩,⟨(R (R Z3016 u90 90) u114 114),Z7009,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z4761,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R Z5568 u90 90),Z1389,Z1389⟩,⟨(R u110 Z2181 110),Z6494,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u110 Z3209 110),(R (R Z7164 u44 44) u108 108),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z692,(R Z4919 u76 76),Z692,Z692⟩,⟨Z1659,(R (R (R Z5744 u32 32) u96 96) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2513 49),(R (R Z6680 u44 44) u108 108),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3357,(R (R Z7624 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,Z7766,(R u1 Z91 1)⟩,⟨(R u24 Z976 24),Z5176,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1897,(R (R Z6012 u44 44) u108 108),Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6885,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨(R u24 Z1195 24),(R (R Z5430 u87 87) u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2065,Z6298,Z2065,Z2065⟩,⟨(R u127 Z3063 127),Z7062,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z484,(R Z4813 u90 90),Z484,Z484⟩,⟨Z1429,Z5628,Z1429,Z1429⟩,⟨(R Z2318 u46 46),Z6536,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3232 63),Z7355,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4974 u76 76) u90 90),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1760 u102 102),Z5779,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2594,Z6719,Z2594,Z2594⟩,⟨Z3454,(R (R Z7647 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z158,Z3739,(R (R Z7818 u44 44) u108 108),Z158⟩,⟨(R u82 Z1011 82),(R (R Z5232 u90 90) u120 120),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u38 Z1936 38),Z6063,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2920 49),Z6935,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4271 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5484 u87 87),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2107,Z6346,Z2107,Z2107⟩,⟨Z3112,(R (R Z7113 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4854 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,Z5670,Z1480,Z1480⟩,⟨(R u110 Z2384 110),Z6568,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3255 127),Z7431,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5014 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,Z5828,Z1800,Z1800⟩,⟨Z2645,Z6746,Z2645,Z2645⟩,⟨Z3524,Z7672,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7715,(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R (R Z5088 u87 87) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1837,Z5862,Z1837,Z1837⟩,⟨(R u49 Z2707 49),(R (R Z6834 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3800,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1079 24),(R Z5310 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2022,Z6126,Z2022,Z2022⟩,⟨Z2984,(R (R Z6987 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R Z403 u88 88),Z4636,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1355,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1355,Z1355⟩,⟨Z2156,Z6458,Z2156,Z2156⟩,⟨Z3175,Z7143,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),Z4893,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1535,(R (R Z5730 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2454,(R (R Z6635 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3317,(R (R Z7573 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,Z7745,(R u65 Z62 65)⟩,⟨Z940,(R (R Z5143 u32 32) u96 96),Z940,Z940⟩,⟨(R Z1866 u108 108),Z5986,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2768,Z6861,Z2768,Z2768⟩⟩,⟨⟨(R u38 Z256 38),Z3860,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1126 u88 88),Z5375,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u38 Z2041 38),Z6166,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z3023 63),(R (R Z7017 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z455,(R (R Z4773 u32 32) u96 96),Z455,Z455⟩,⟨Z1394,(R (R Z5581 u90 90) u120 120),Z1394,Z1394⟩,⟨(R Z2212 u44 44),Z6500,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u110 Z3213 110),Z7171,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4934 u76 76) u120 120),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5749 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,Z7633,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,Z7779,(R u65 Z115 65)⟩,⟨Z980,Z5196,Z980,Z980⟩,⟨Z1917,Z6026,Z1917,Z1917⟩,⟨(R u127 Z2846 127),Z6892,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3882,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R u24 Z1204 24) u32 32),(R (R (R Z5443 u32 32) u87 87) u96 96),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R (R Z2079 u102 102) u120 120),Z6308,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3089,Z7071,Z3089,Z3089⟩⟩,⟨⟨(R Z507 u76 76),(R Z4821 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5650 u120 120),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u110 Z2328 110),Z6542,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3238 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4988 u76 76) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1770,(R Z5783 u120 120),Z1770,Z1770⟩,⟨(R u49 Z2608 49),Z6724,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3462,Z7653,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z165,Z3759,Z7830,Z165⟩,⟨Z1023,(R (R Z5258 u32 32) u96 96),Z1023,Z1023⟩,⟨(R (R u38 Z1945 38) u46 46),Z6071,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u49 Z2932 49),Z6943,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,(R (R (R Z4379 u32 32) u90 90) u96 96),Z353,Z353⟩,⟨Z1289,(R Z5499 u87 87),Z1289,Z1289⟩,⟨Z2112,Z6410,Z2112,Z2112⟩,⟨(R Z3120 u108 108),Z7118,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4858 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1495,Z5694,Z1495,Z1495⟩,⟨(R u110 Z2393 110),Z6590,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u127 Z3259 127),(R (R Z7439 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5020 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,(R Z5832 u120 120),Z1810,Z1810⟩,⟨Z2665,(R (R Z6774 u44 44) u108 108),Z2665,Z2665⟩,⟨Z3546,(R (R Z7680 u44 44) u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R (R Z7725 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1844 u44 44),(R (R Z5934 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2732 113),Z6840,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1090 24),(R Z5333 u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2028,Z6132,Z2028,Z2028⟩,⟨Z2991,Z6994,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4737 u76 76) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R (R Z5548 u90 90) u120 120),Z1366,Z1366⟩,⟨(R u110 Z2167 110),(R (R Z6475 u44 44) u108 108),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3195,Z7150,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),Z4899,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5735 u32 32) u96 96) u120 120),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2478 u46 46),(R (R Z6654 u44 44) u108 108),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3324,Z7587,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,Z7751,(R u65 Z66 65)⟩,⟨Z953,(R (R Z5147 u32 32) u96 96),Z953,Z953⟩,⟨(R Z1870 u108 108),Z5992,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2788,Z6868,Z2788,Z2788⟩⟩,⟨⟨(R u38 Z267 38),Z3864,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1155,(R Z5394 u120 120),Z1155,Z1155⟩,⟨(R u38 Z2045 38),Z6252,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3045 127),(R (R Z7022 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z471,Z4787,Z471,Z471⟩,⟨Z1402,(R (R Z5601 u32 32) u96 96),Z1402,Z1402⟩,⟨Z2235,(R (R Z6515 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u110 Z3217 110),Z7332,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4945 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5763,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6703,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R (R Z7638 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R (R Z7798 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z990,(R Z5214 u87 87),Z990,Z990⟩,⟨(R Z1922 u102 102),Z6042,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u24 Z2863 24),Z6899,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4005 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1236,(R (R (R Z5457 u32 32) u87 87) u96 96),Z1236,Z1236⟩,⟨Z2083,Z6314,Z2083,Z2083⟩,⟨(R Z3095 u44 44),Z7096,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4835 u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1454,(R (R Z5657 u32 32) u96 96),Z1454,Z1454⟩,⟨Z2339,(R (R Z6551 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u63 Z3247 63),Z7387,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1787,(R Z5787 u120 120),Z1787,Z1787⟩,⟨(R u113 Z2622 113),Z6730,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,Z7660,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z174,Z3763,(R (R Z7836 u44 44) u108 108),Z174⟩,⟨Z1046,(R (R Z5264 u32 32) u96 96),Z1046,Z1046⟩,⟨Z1977,(R (R Z6083 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6971,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4513 u32 32) u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1295,(R Z5511 u90 90),Z1295,Z1295⟩,⟨Z2121,Z6428,Z2121,Z2121⟩,⟨(R u63 Z3127 63),Z7125,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z586,Z4866,Z586,Z586⟩,⟨Z1500,(R (R Z5710 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6607,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u127 Z3263 127),(R (R Z7456 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5040 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1815,(R Z5836 u120 120),Z1815,Z1815⟩,⟨Z2671,Z6812,Z2671,Z2671⟩,⟨Z3557,Z7689,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R (R Z7700 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z758,Z5061,Z758,Z758⟩,⟨Z1822,(R Z5854 u120 120),Z1822,Z1822⟩,⟨(R (R Z2694 u114 114) u120 120),Z6820,(R (R Z2694 u114 114) u120 120),(R (R Z2694 u114 114) u120 120)⟩⟩,⟨⟨Z186,Z3771,Z7852,Z186⟩,⟨(R (R Z1070 u81 81) u87 87),Z5273,(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨Z2006,Z6095,Z2006,Z2006⟩,⟨(R u113 Z2958 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z390,(R (R Z4536 u32 32) u96 96),Z390,Z390⟩,⟨Z1307,(R (R (R Z5532 u32 32) u90 90) u96 96),Z1307,Z1307⟩,⟨Z2133,Z6442,Z2133,Z2133⟩,⟨(R u127 Z3153 127),Z7130,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4882,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1510,(R (R Z5715 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6622,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7480 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7734,Z35⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),Z5117,(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114)⟩,⟨Z1851,Z5960,Z1851,Z1851⟩,⟨(R u113 Z2744 113),Z6846,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1109 82),(R (R Z5366 u32 32) u96 96),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u38 Z2033 38),Z6147,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3012 u114 114),(R (R Z7004 u44 44) u108 108),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4753 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z5562 u90 90),Z1381,Z1381⟩,⟨Z2172,Z6488,Z2172,Z2172⟩,⟨(R Z3202 u46 46),Z7157,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z669,(R (R (R Z4910 u32 32) u76 76) u96 96),Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5740 u32 32) u96 96) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2505 u108 108),Z6672,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3352,Z7610,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3686,(R (R Z7760 u44 44) u108 108),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z969 u81 81) u87 87),Z5168,(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨(R u38 Z1879 38),Z6008,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R Z6877 u44 44) u108 108),(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z284,Z3875,Z284,Z284⟩,⟨(R u24 Z1189 24),(R (R Z5424 u87 87) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2055,(R (R Z6275 u44 44) u108 108),Z2055,Z2055⟩,⟨(R u127 Z3057 127),Z7036,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z478,Z4797,Z478,Z478⟩,⟨Z1410,Z5612,Z1410,Z1410⟩,⟨Z2241,Z6532,Z2241,Z2241⟩,⟨(R u110 Z3222 110),Z7344,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4969 u76 76) u90 90),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1736,Z5773,Z1736,Z1736⟩,⟨(R u49 Z2546 49),Z6713,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,Z7644,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3735,(R (R Z7811 u44 44) u108 108),Z139⟩,⟨Z1005,(R Z5223 u90 90),Z1005,Z1005⟩,⟨(R u38 Z1930 38),Z6058,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u24 Z2878 24),(R (R Z6927 u44 44) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4148 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,(R (R (R Z5462 u32 32) u87 87) u96 96),Z1277,Z1277⟩,⟨Z2090,(R (R Z6332 u44 44) u108 108),Z2090,Z2090⟩,⟨Z3106,Z7108,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4851 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1471,(R (R Z5662 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u110 Z2378 110),Z6563,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3252 127),Z7423,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1797,Z5824,Z1797,Z1797⟩,⟨(R u113 Z2634 113),Z6742,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R (R Z7668 u44 44) u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7710,(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z5074 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1830,Z5859,Z1830,Z1830⟩,⟨Z2700,Z6827,Z2700,Z2700⟩⟩,⟨⟨(R Z192 u76 76),Z3794,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R Z1075 u81 81) u87 87),Z5303,(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨Z2013,Z6110,Z2013,Z2013⟩,⟨Z2977,Z6983,Z2977,Z2977⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4544 u32 32) u96 96) u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1343,Z1343⟩,⟨Z2144,Z6454,Z2144,Z2144⟩,⟨(R u127 Z3164 127),Z7136,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4889,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1520,(R (R Z5727 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6628,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),Z7567,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7741,(R u1 Z40 1)⟩,⟨Z917,(R (R Z5140 u32 32) u96 96),Z917,Z917⟩,⟨Z1860,Z5980,Z1860,Z1860⟩,⟨(R u38 Z2756 38),Z6853,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1120 82),(R (R (R Z5370 u32 32) u96 96) u120 120),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2038,Z6158,Z2038,Z2038⟩,⟨(R (R Z3017 u90 90) u114 114),(R (R Z7011 u44 44) u108 108),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z449 65),Z4764,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R (R Z5569 u90 90) u120 120),Z1390,Z1390⟩,⟨Z2182,Z6495,Z2182,Z2182⟩,⟨Z3210,(R (R Z7165 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4923 u76 76) u90 90),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5745 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2517 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3359,(R (R Z7625 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3699,Z7767,(R u1 Z92 1)⟩,⟨(R u24 Z977 24),Z5179,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1911,Z6018,Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6886,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z294,Z3879,Z294,Z294⟩,⟨(R u24 Z1198 24),(R Z5431 u87 87),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2074,Z6302,Z2074,Z2074⟩,⟨Z3068,(R (R Z7063 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z492,(R (R (R Z4815 u32 32) u90 90) u96 96),Z492,Z492⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5634,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2319 u46 46),Z6538,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3233 63),Z7356,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z4975 u76 76) u90 90),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5780 u120 120),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u49 Z2595 49),Z6720,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3456,Z7649,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z3741,(R (R Z7824 u44 44) u108 108),Z159⟩,⟨(R u82 Z1012 82),(R (R Z5236 u32 32) u96 96),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u38 Z1937 38),Z6064,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2921 49),Z6936,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4272 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5490 u87 87),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2108,Z6348,Z2108,Z2108⟩,⟨Z3115,Z7115,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4855 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z5671,Z1490,Z1490⟩,⟨(R u110 Z2386 110),(R (R Z6582 u44 44) u108 108),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3256 127),Z7432,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5016 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1801,(R Z5829 u120 120),Z1801,Z1801⟩,⟨Z2647,Z6747,Z2647,Z2647⟩,⟨Z3525,(R (R Z7673 u44 44) u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,Z7716,(R u65 Z23 65)⟩,⟨(R u79 Z788 79),(R Z5090 u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1839 u44 44),(R Z5863 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2719 49),Z6836,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1080 24),(R Z5314 u87 87),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2024,Z6128,Z2024,Z2024⟩,⟨Z2988,Z6989,Z2988,Z2988⟩⟩,⟨⟨(R Z404 u88 88),Z4680,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1356,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1356,Z1356⟩,⟨(R (R Z2158 u44 44) u46 46),Z6466,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3177,Z7144,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),Z4894,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,(R (R Z5731 u32 32) u96 96),Z1536,Z1536⟩,⟨(R (R Z2475 u44 44) u46 46),(R (R Z6636 u44 44) u108 108),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3318,Z7577,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,Z7746,(R u65 Z63 65)⟩,⟨Z941,(R (R Z5144 u32 32) u96 96),Z941,Z941⟩,⟨Z1867,Z5988,Z1867,Z1867⟩,⟨(R u38 Z2769 38),(R (R Z6864 u44 44) u108 108),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u38 Z262 38),Z3861,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1130 24),(R Z5379 u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u38 Z2042 38),Z6168,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z3024 63),Z7019,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R Z4781 u120 120),Z459,Z459⟩,⟨Z1396,(R (R Z5587 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2214 u44 44),Z6504,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3214,Z7172,Z3214,Z3214⟩⟩,⟨⟨(R Z697 u46 46),(R Z4936 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5750 u32 32) u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,Z7634,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R (R Z7788 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u24 Z987 24),(R (R Z5197 u32 32) u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1918 u102 102),Z6028,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),Z6893,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3883,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1205 24),(R (R Z5451 u87 87) u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6310,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z3092 u44 44),(R (R Z7077 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4822 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5653 u32 32) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u110 Z2329 110),Z6543,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3239 63),(R (R Z7372 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1771,Z5784,Z1771,Z1771⟩,⟨(R u49 Z2609 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3463,(R (R Z7655 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z166,Z3760,Z7832,Z166⟩,⟨Z1038,(R (R Z5260 u32 32) u96 96),Z1038,Z1038⟩,⟨(R (R u38 Z1946 38) u46 46),Z6078,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u113 Z2940 113),Z6944,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1291,(R Z5502 u87 87),Z1291,Z1291⟩,⟨Z2113,Z6412,Z2113,Z2113⟩,⟨(R Z3121 u108 108),Z7120,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z573,Z4863,Z573,Z573⟩,⟨Z1496,(R Z5699 u120 120),Z1496,Z1496⟩,⟨(R u110 (R Z2395 u102 102) 110),Z6594,(R u110 (R Z2395 u102 102) 110),(R u110 (R Z2395 u102 102) 110)⟩,⟨(R u127 Z3260 127),Z7441,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5032 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1812,Z5833,Z1812,Z1812⟩,⟨Z2666,Z6782,Z2666,Z2666⟩,⟨Z3547,(R (R Z7681 u44 44) u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R (R Z7726 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5105 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1845,Z5954,Z1845,Z1845⟩,⟨(R u113 Z2733 113),Z6841,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1091 24),(R (R Z5341 u32 32) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2029,Z6134,Z2029,Z2029⟩,⟨Z2992,(R (R Z6996 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5550 u90 90),Z1369,Z1369⟩,⟨(R u110 Z2168 110),(R (R Z6476 u44 44) u108 108),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R Z3198 u46 46),Z7152,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4901 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5736 u32 32) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2479 u44 44),(R (R Z6655 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3325,Z7590,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3680,Z7752,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z964 u81 81) u87 87),Z5150,(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R Z6869 u44 44) u108 108),(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z268,Z3866,Z268,Z268⟩,⟨(R u24 Z1183 24),(R Z5412 u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u38 Z2046 38),Z6255,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3049 127),(R (R Z7028 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z472,(R (R Z4788 u32 32) u96 96),Z472,Z472⟩,⟨Z1403,(R (R Z5602 u32 32) u96 96),Z1403,Z1403⟩,⟨(R Z2236 u108 108),(R (R Z6516 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3218,Z7336,Z3218,Z3218⟩⟩,⟨⟨(R u110 Z706 110),(R (R (R Z4952 u76 76) u87 87) u90 90),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1712,Z5764,Z1712,Z1712⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6706,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3432,Z7640,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,Z7801,(R u65 Z127 65)⟩,⟨(R u82 Z998 82),(R Z5215 u87 87),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1923,Z6050,Z1923,Z1923⟩,⟨Z2871,Z6900,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4007 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1259,(R (R (R Z5458 u32 32) u87 87) u96 96),Z1259,Z1259⟩,⟨Z2084,Z6318,Z2084,Z2084⟩,⟨(R Z3096 u44 44),Z7100,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z512,Z4836,Z512,Z512⟩,⟨Z1465,(R (R Z5658 u32 32) u96 96),Z1465,Z1465⟩,⟨Z2340,(R (R Z6552 u44 44) u108 108),Z2340,Z2340⟩,⟨(R u127 Z3248 127),(R (R Z7389 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,Z5788,Z1788,Z1788⟩,⟨(R u113 Z2623 113),Z6736,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3500,(R (R Z7662 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z177,Z3764,Z7841,Z177⟩,⟨Z1048,(R (R (R Z5265 u32 32) u96 96) u120 120),Z1048,Z1048⟩,⟨Z1978,(R (R Z6084 u44 44) u108 108),Z1978,Z1978⟩,⟨(R u113 Z2952 113),Z6972,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z375,(R (R Z4516 u32 32) u96 96),Z375,Z375⟩,⟨Z1298,(R Z5514 u90 90),Z1298,Z1298⟩,⟨Z2122,(R (R Z6430 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u63 Z3128 63),Z7126,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4876,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1505,(R (R Z5711 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u110 (R Z2399 u102 102) 110),(R (R Z6610 u44 44) u108 108),(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨Z3264,Z7466,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z753 79),(R Z5043 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,Z5839,Z1817,Z1817⟩,⟨Z2681,(R (R Z6813 u44 44) u108 108),Z2681,Z2681⟩,⟨Z3561,Z7690,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z7703,(R u1 Z6 1)⟩,⟨(R u15 Z759 15),(R (R Z5062 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1824,Z5855,Z1824,Z1824⟩,⟨(R (R Z2695 u114 114) u120 120),Z6822,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨(R Z188 u76 76),Z3773,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1071 u81 81) u87 87),Z5288,(R (R Z1071 u81 81) u87 87),(R (R Z1071 u81 81) u87 87)⟩,⟨Z2007,Z6098,Z2007,Z2007⟩,⟨Z2961,Z6979,Z2961,Z2961⟩⟩,⟨⟨Z392,(R (R Z4540 u32 32) u96 96),Z392,Z392⟩,⟨(R Z1312 u18 18),(R (R (R Z5534 u32 32) u90 90) u96 96),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2134,Z6444,Z2134,Z2134⟩,⟨(R u127 Z3154 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,Z4883,Z618,Z618⟩,⟨Z1517,(R (R Z5716 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6623,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7481 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R (R Z7736 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R Z5127 u32 32) u96 96),(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨Z1854,Z5970,Z1854,Z1854⟩,⟨(R u113 Z2745 113),Z6847,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1110,(R (R Z5367 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u38 Z2034 38),(R (R Z6150 u44 44) u108 108),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z3013 u90 90) u114 114),Z7006,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4754 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R (R Z5563 u90 90) u120 120),Z1382,Z1382⟩,⟨(R u110 Z2179 110),Z6490,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R Z3203 u46 46),(R (R Z7158 u44 44) u108 108),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z671,(R Z4911 u76 76),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5741 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,(R (R Z7613 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3688,(R (R Z7761 u44 44) u108 108),Z88⟩,⟨Z970,Z5174,Z970,Z970⟩,⟨(R u38 Z1880 38),(R (R Z6010 u44 44) u108 108),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2806,Z6881,Z2806,Z2806⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨(R u24 Z1192 24),(R (R Z5427 u87 87) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2061,(R (R Z6276 u44 44) u108 108),Z2061,Z2061⟩,⟨(R u127 Z3061 127),Z7057,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z480,(R (R (R Z4802 u32 32) u87 87) u96 96),Z480,Z480⟩,⟨Z1414,Z5613,Z1414,Z1414⟩,⟨Z2295,Z6534,Z2295,Z2295⟩,⟨(R u110 Z3223 110),(R (R Z7348 u44 44) u108 108),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4972 u76 76) u90 90),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1753,Z5774,Z1753,Z1753⟩,⟨(R u49 Z2547 49),Z6715,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,Z7645,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z7815,Z141⟩,⟨Z1006,(R (R (R Z5224 u32 32) u90 90) u96 96),Z1006,Z1006⟩,⟨(R u38 Z1931 38),Z6060,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2880,Z6930,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4212 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,(R (R (R Z5463 u32 32) u87 87) u96 96),Z1280,Z1280⟩,⟨Z2104,Z6338,Z2104,Z2104⟩,⟨Z3108,Z7111,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4852 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z5665,Z1478,Z1478⟩,⟨(R u110 Z2380 110),Z6564,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u127 Z3253 127),Z7427,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,Z5826,Z1798,Z1798⟩,⟨(R u113 Z2635 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3519,Z7670,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z7712,(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R (R Z5077 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1831,(R Z5860 u120 120),Z1831,Z1831⟩,⟨(R u49 Z2701 49),Z6829,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3795,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1076,(R Z5307 u120 120),Z1076,Z1076⟩,⟨Z2015,Z6120,Z2015,Z2015⟩,⟨Z2978,Z6984,Z2978,Z2978⟩⟩,⟨⟨Z401,(R (R Z4548 u32 32) u96 96),Z401,Z401⟩,⟨Z1345,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1345,Z1345⟩,⟨Z2145,Z6455,Z2145,Z2145⟩,⟨(R u127 Z3165 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4890,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1526 u32 32),(R (R Z5728 u32 32) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6631,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z7568,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z7742,(R u1 Z42 1)⟩,⟨Z922,(R (R Z5141 u32 32) u96 96),Z922,Z922⟩,⟨Z1863,Z5982,Z1863,Z1863⟩,⟨(R u38 Z2765 38),Z6856,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z244,Z3858,Z244,Z244⟩,⟨(R u82 Z1121 82),(R (R Z5371 u32 32) u96 96),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2039,Z6162,Z2039,Z2039⟩,⟨Z3018,Z7014,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),(R Z4765 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,(R Z5573 u90 90),Z1392,Z1392⟩,⟨(R Z2186 u108 108),Z6496,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u110 Z3211 110),(R (R Z7166 u44 44) u108 108),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R Z694 u46 46),(R (R (R Z4926 u32 32) u76 76) u96 96),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5747 u32 32) u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R (R Z7626 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3703,Z7768,(R u1 Z100 1)⟩,⟨Z978,(R Z5180 u120 120),Z978,Z978⟩,⟨Z1912,Z6019,Z1912,Z1912⟩,⟨(R u63 Z2826 63),Z6890,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3880,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1201 24),(R (R (R Z5432 u32 32) u87 87) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6304,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3071,Z7066,Z3071,Z3071⟩⟩,⟨⟨Z503,(R Z4818 u90 90),Z503,Z503⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5639,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u110 Z2326 110),Z6539,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3235 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u110 Z717 110),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5781,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2597 49),Z6721,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,Z7650,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z161,Z3756,(R (R Z7825 u44 44) u108 108),Z161⟩,⟨Z1016,(R (R Z5247 u32 32) u96 96),Z1016,Z1016⟩,⟨(R u38 Z1940 38),Z6066,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2927 49),Z6937,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4328 u32 32) u87 87) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5493 u87 87),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2109,Z6406,Z2109,Z2109⟩,⟨(R Z3118 u108 108),Z7116,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4856 u32 32) u96 96) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,Z5683,Z1492,Z1492⟩,⟨(R u110 Z2387 110),(R (R Z6583 u44 44) u108 108),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u127 Z3257 127),Z7434,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5018 u76 76) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,Z5830,Z1808,Z1808⟩,⟨Z2653,Z6767,Z2653,Z2653⟩,⟨Z3536,Z7677,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7717,(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R (R (R Z5091 u32 32) u87 87) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1840 u44 44),Z5864,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2727 113),Z6837,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3813,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1085,(R (R (R Z5316 u32 32) u87 87) u96 96),Z1085,Z1085⟩,⟨Z2025,Z6130,Z2025,Z2025⟩,⟨Z2989,Z6990,Z2989,Z2989⟩⟩,⟨⟨(R Z405 u88 88),Z4696,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1362,(R Z5544 u90 90),Z1362,Z1362⟩,⟨(R (R Z2159 u44 44) u46 46),Z6472,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3182,Z7145,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z647 79),(R Z4895 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1546,(R (R Z5732 u32 32) u96 96),Z1546,Z1546⟩,⟨(R (R Z2476 u44 44) u46 46),Z6647,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3319,Z7581,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3665,Z7747,(R u82 (R u65 Z64 65) 82)⟩,⟨Z951,(R (R (R Z5145 u32 32) u96 96) u120 120),Z951,Z951⟩,⟨(R Z1868 u108 108),Z5990,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u38 Z2773 38),Z6866,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u38 Z263 38),Z3862,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1132 24),Z5381,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u38 Z2043 38),Z6244,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z3025 63),Z7020,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z462,(R Z4784 u87 87),Z462,Z462⟩,⟨Z1397,(R (R Z5598 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2229,Z6512,Z2229,Z2229⟩,⟨(R u110 Z3215 110),Z7296,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z702,(R (R Z4938 u76 76) u90 90),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5751 u32 32) u96 96) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6688 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,Z7635,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R (R Z7789 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u24 Z988 24),(R Z5210 u87 87),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1919 u102 102),Z6030,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6896 u44 44) u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R Z299 u102 102),Z3885,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R u24 Z1208 24) u32 32),(R (R (R Z5454 u32 32) u87 87) u96 96),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨(R Z2081 u120 120),Z6311,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3093,Z7080,Z3093,Z3093⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4823 u90 90) u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5655 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u110 Z2330 110),Z6547,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3241 63),(R (R Z7378 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4992 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1772,Z5785,Z1772,Z1772⟩,⟨(R u49 Z2610 49),Z6728,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,Z7657,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z167,Z3761,(R (R Z7834 u44 44) u108 108),Z167⟩,⟨Z1044,(R (R Z5261 u32 32) u96 96),Z1044,Z1044⟩,⟨(R (R u38 Z1948 38) u46 46),Z6080,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u113 Z2943 113),Z6968,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z366,(R (R Z4428 u32 32) u96 96),Z366,Z366⟩,⟨Z1292,(R (R Z5507 u87 87) u120 120),Z1292,Z1292⟩,⟨Z2115,Z6414,Z2115,Z2115⟩,⟨(R Z3122 u108 108),Z7121,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z576,Z4864,Z576,Z576⟩,⟨Z1497,Z5700,Z1497,Z1497⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6598,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨(R u127 Z3261 127),Z7442,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5038 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1813,Z5834,Z1813,Z1813⟩,⟨Z2667,(R (R Z6788 u44 44) u108 108),Z2667,Z2667⟩,⟨Z3553,Z7685,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3637,Z7730,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5108 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1847,Z5956,Z1847,Z1847⟩,⟨(R u113 Z2738 113),Z6842,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1092 24),(R (R Z5352 u32 32) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2030,Z6139,Z2030,Z2030⟩,⟨Z2994,Z6998,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z426 1),(R Z4744 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R Z5559 u90 90),Z1370,Z1370⟩,⟨(R u110 Z2169 110),Z6482,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3199,(R (R Z7153 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z658 79),(R Z4902 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5737 u32 32) u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u110 Z2494 110),(R (R Z6656 u44 44) u108 108),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3327,(R (R Z7592 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,Z7753,(R u65 Z68 65)⟩,⟨(R (R Z965 u81 81) u87 87),(R Z5154 u120 120),(R (R Z965 u81 81) u87 87),(R (R Z965 u81 81) u87 87)⟩,⟨(R u38 Z1873 38),Z5995,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2801 u114 114) u120 120),Z6873,(R (R Z2801 u114 114) u120 120),(R (R Z2801 u114 114) u120 120)⟩⟩,⟨⟨Z275,Z3868,Z275,Z275⟩,⟨(R u24 Z1185 24),(R (R Z5419 u87 87) u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2047,Z6256,Z2047,Z2047⟩,⟨(R u127 Z3050 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z473,Z4791,Z473,Z473⟩,⟨Z1404,(R (R Z5604 u32 32) u96 96),Z1404,Z1404⟩,⟨(R Z2237 u108 108),Z6522,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u110 Z3219 110),(R (R Z7338 u44 44) u108 108),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u110 Z707 110),(R (R (R (R Z4955 u32 32) u76 76) u87 87) u96 96),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u38 Z1723 38),Z5768,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2542 49),Z6710,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,Z7641,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R (R Z7803 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u82 Z999 82),(R Z5218 u87 87),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u38 Z1925 38),Z6052,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u24 Z2872 24),Z6917,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4008 u32 32) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1260,(R (R (R Z5459 u32 32) u87 87) u96 96),Z1260,Z1260⟩,⟨Z2086,Z6327,Z2086,Z2086⟩,⟨(R Z3097 u44 44),(R (R Z7102 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4838 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1468,(R (R Z5659 u32 32) u96 96),Z1468,Z1468⟩,⟨Z2347,Z6558,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R (R Z7390 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1789,Z5818,Z1789,Z1789⟩,⟨(R u113 Z2624 113),Z6737,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3501,Z7665,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z179,Z3765,(R (R Z7846 u44 44) u108 108),Z179⟩,⟨Z1057,(R (R Z5266 u32 32) u96 96),Z1057,Z1057⟩,⟨Z2001,Z6090,Z2001,Z2001⟩,⟨(R u113 Z2953 113),Z6973,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z380,(R (R Z4524 u32 32) u96 96),Z380,Z380⟩,⟨Z1300,(R (R Z5518 u90 90) u120 120),Z1300,Z1300⟩,⟨Z2125,(R (R Z6431 u44 44) u108 108),Z2125,Z2125⟩,⟨(R u63 Z3140 63),Z7127,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4879,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1506,(R (R Z5712 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u110 (R Z2400 u102 102) 110),(R (R Z6611 u44 44) u108 108),(R u110 (R Z2400 u102 102) 110),(R u110 (R Z2400 u102 102) 110)⟩,⟨(R u63 Z3265 63),(R (R Z7469 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5054 u76 76) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1818,(R Z5840 u120 120),Z1818,Z1818⟩,⟨Z2682,Z6817,Z2682,Z2682⟩,⟨Z3566,(R (R Z7692 u44 44) u108 108),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,Z7705,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z5063,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1825,(R Z5857 u120 120),Z1825,Z1825⟩,⟨(R (R Z2696 u114 114) u120 120),(R (R Z6824 u44 44) u108 108),(R (R Z2696 u114 114) u120 120),(R (R Z2696 u114 114) u120 120)⟩⟩,⟨⟨(R Z189 u76 76),Z3774,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1072 u81 81) u87 87),(R Z5289 u120 120),(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨Z2009,Z6100,Z2009,Z2009⟩,⟨Z2965,Z6980,Z2965,Z2965⟩⟩,⟨⟨Z394,(R (R (R Z4541 u32 32) u96 96) u120 120),Z394,Z394⟩,⟨(R Z1314 u18 18),(R (R (R Z5535 u32 32) u90 90) u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2135,Z6448,Z2135,Z2135⟩,⟨(R u127 Z3162 127),Z7134,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4886 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1518,(R (R Z5725 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6624,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7482 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z7738,(R u1 Z37 1)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),Z5128,(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z1856,Z5972,Z1856,Z1856⟩,⟨Z2750,Z6849,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1112,(R (R Z5368 u32 32) u96 96),Z1112,Z1112⟩,⟨Z2035,(R (R Z6151 u44 44) u108 108),Z2035,Z2035⟩,⟨(R (R Z3015 u90 90) u114 114),Z7007,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4757 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R Z5567 u90 90),Z1388,Z1388⟩,⟨(R u110 Z2180 110),Z6492,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3208,Z7160,Z3208,Z3208⟩⟩,⟨⟨Z688,(R (R Z4918 u76 76) u120 120),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5742 u32 32) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,Z7617,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R (R Z7762 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u24 Z975 24),(R Z5175 u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1886,(R (R Z6011 u44 44) u108 108),Z1886,Z1886⟩,⟨(R u63 Z2811 63),Z6883,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z287,Z3877,Z287,Z287⟩,⟨(R u24 Z1194 24),(R (R (R Z5428 u87 87) u90 90) u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2063,Z6292,Z2063,Z2063⟩,⟨(R u127 Z3062 127),Z7058,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z483,(R Z4811 u87 87),Z483,Z483⟩,⟨(R Z1415 u32 32),Z5616,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2317 u46 46),Z6535,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3225,Z7351,Z3225,Z3225⟩⟩,⟨⟨Z714,(R (R Z4973 u76 76) u90 90),Z714,Z714⟩,⟨(R (R Z1759 u102 102) u114 114),Z5775,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u49 Z2549 49),Z6716,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,Z7646,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z152,Z3738,Z7817,Z152⟩,⟨(R u82 Z1010 82),(R Z5225 u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u38 Z1934 38),Z6062,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2912,Z6934,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4269 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5470 u87 87) u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2105,Z6342,Z2105,Z2105⟩,⟨Z3110,Z7112,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4853 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1479,Z5668,Z1479,Z1479⟩,⟨(R u110 Z2381 110),Z6566,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u127 Z3254 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,Z5827,Z1799,Z1799⟩,⟨(R u113 Z2636 113),Z6745,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,Z7671,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R (R Z7713 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z5081,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,(R Z5861 u120 120),Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z6832,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3799,Z194,Z194⟩,⟨(R u24 Z1078 24),Z5308,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2016,Z6122,Z2016,Z2016⟩,⟨Z2981,Z6985,Z2981,Z2981⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4552 u32 32) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1349,(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),Z1349,Z1349⟩,⟨Z2146,Z6456,Z2146,Z2146⟩,⟨(R u127 Z3166 127),Z7142,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4892,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1534,(R (R (R Z5729 u32 32) u96 96) u120 120),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6634 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7571,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R (R Z7743 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z938,(R (R Z5142 u32 32) u96 96),Z938,Z938⟩,⟨(R Z1865 u108 108),Z5984,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u38 Z2767 38),(R (R Z6858 u44 44) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨Z1122,(R (R Z5372 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2040,Z6164,Z2040,Z2040⟩,⟨(R u63 Z3019 63),Z7015,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4766,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R (R Z5574 u90 90) u120 120),Z1393,Z1393⟩,⟨Z2189,Z6498,Z2189,Z2189⟩,⟨Z3212,Z7170,Z3212,Z3212⟩⟩,⟨⟨(R Z695 u46 46),(R Z4927 u76 76),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5748 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z7630,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R (R Z7777 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z979,(R Z5194 u90 90),Z979,Z979⟩,⟨Z1913,Z6022,Z1913,Z1913⟩,⟨Z2829,Z6891,Z2829,Z2829⟩⟩,⟨⟨(R Z296 u102 102),Z3881,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R u24 Z1203 24) u32 32),(R (R Z5440 u87 87) u120 120),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨(R Z2078 u102 102),Z6306,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3086,Z7067,Z3086,Z3086⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4819 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5643,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u110 Z2327 110),Z6540,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3237 63),Z7361,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z718,(R (R (R Z4980 u32 32) u76 76) u96 96),Z718,Z718⟩,⟨Z1765,Z5782,Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6722,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,Z7651,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z164,Z3758,(R (R Z7826 u44 44) u108 108),Z164⟩,⟨(R Z1021 u88 88),Z5254,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z1943 38),Z6070,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2930 49),(R (R Z6941 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4377 u32 32) u90 90) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1287 u81 81),(R Z5495 u87 87),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2110,Z6408,Z2110,Z2110⟩,⟨Z3119,Z7117,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4857 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,Z5689,Z1494,Z1494⟩,⟨(R u110 Z2390 110),(R (R Z6584 u44 44) u108 108),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3258 127),Z7437,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5019 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,Z5831,Z1809,Z1809⟩,⟨Z2664,Z6768,Z2664,Z2664⟩,⟨Z3545,(R (R Z7679 u44 44) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R (R Z7724 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5103 u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1843 u44 44),(R Z5869 u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2731 113),Z6839,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3820,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1086,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1086,Z1086⟩,⟨Z2027,Z6131,Z2027,Z2027⟩,⟨Z2990,Z6993,Z2990,Z2990⟩⟩,⟨⟨Z406,(R Z4733 u76 76),Z406,Z406⟩,⟨Z1364,(R Z5547 u90 90),Z1364,Z1364⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z6474 u44 44) u108 108),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3188,(R (R Z7147 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z648 79),(R Z4898 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5734 u32 32) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R Z2477 u44 44) u46 46),Z6648,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3320,(R (R Z7583 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R (R Z7749 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z952,(R (R Z5146 u32 32) u96 96),Z952,Z952⟩,⟨(R Z1869 u108 108),Z5991,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2775,Z6867,Z2775,Z2775⟩⟩,⟨⟨(R u38 Z265 38),Z3863,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1148,Z5393,Z1148,Z1148⟩,⟨(R u38 Z2044 38),Z6248,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3037 63),Z7021,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z465,(R Z4785 u90 90),Z465,Z465⟩,⟨Z1398,(R (R Z5600 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2230,(R (R Z6514 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3216,(R (R Z7327 u44 44) u108 108),Z3216,Z3216⟩⟩,⟨⟨Z703,(R (R (R Z4941 u32 32) u76 76) u96 96),Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5752 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6702,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,Z7636,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R (R Z7790 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u24 Z989 24),(R (R (R Z5211 u32 32) u87 87) u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1920 u102 102),Z6032,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2860,Z6898,Z2860,Z2860⟩⟩,⟨⟨Z300,(R (R Z3930 u32 32) u96 96),Z300,Z300⟩,⟨Z1235,(R (R (R Z5456 u32 32) u87 87) u96 96),Z1235,Z1235⟩,⟨(R (R Z2082 u102 102) u120 120),Z6312,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z3094 u44 44),Z7095,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4827 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1452,(R (R Z5656 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2338,Z6548,Z2338,Z2338⟩,⟨(R u63 Z3242 63),Z7382,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5002 u32 32) u76 76) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,(R Z5786 u120 120),Z1786,Z1786⟩,⟨(R u113 Z2621 113),Z6729,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,Z7658,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z173,Z3762,(R (R Z7835 u44 44) u108 108),Z173⟩,⟨Z1045,(R (R Z5263 u32 32) u96 96),Z1045,Z1045⟩,⟨(R (R u38 Z1950 38) u46 46),(R (R Z6082 u44 44) u108 108),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u113 Z2946 113),Z6969,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4472 u32 32) u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1294,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1294,Z1294⟩,⟨Z2116,Z6420,Z2116,Z2116⟩,⟨(R Z3123 u108 108),(R (R Z7123 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z579,(R Z4865 u120 120),Z579,Z579⟩,⟨Z1499,(R (R Z5709 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u110 Z2397 110),Z6604,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u127 Z3262 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5039 u76 76) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1814,(R Z5835 u120 120),Z1814,Z1814⟩,⟨Z2670,Z6791,Z2670,Z2670⟩,⟨Z3555,Z7687,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3639,Z7732,(R u65 Z32 65)⟩,⟨(R u82 Z902 82),(R (R Z5112 u90 90) u120 120),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1848,Z5958,Z1848,Z1848⟩,⟨(R u113 Z2739 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z1107 82),(R (R Z5363 u32 32) u96 96),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u38 Z2031 38),Z6140,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2997,Z6999,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4748 u76 76) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z5560 u90 90),Z1371,Z1371⟩,⟨Z2170,Z6486,Z2170,Z2170⟩,⟨(R Z3200 u46 46),Z7155,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4905 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5738 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u110 Z2495 110),Z6667,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3328,Z7595,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3683,(R (R Z7754 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z966 u81 81) u87 87),Z5155,(R (R Z966 u81 81) u87 87),(R (R Z966 u81 81) u87 87)⟩,⟨(R u38 Z1874 38),Z6000,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R Z6875 u44 44) u108 108),(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z276,Z3873,Z276,Z276⟩,⟨(R u24 Z1186 24),(R (R (R (R Z5420 u32 32) u87 87) u90 90) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2048,Z6271,Z2048,Z2048⟩,⟨(R u127 Z3051 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z475,Z4795,Z475,Z475⟩,⟨Z1408,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1408,Z1408⟩,⟨(R Z2238 u108 108),Z6528,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u110 Z3220 110),Z7340,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z708,(R (R Z4964 u76 76) u87 87),Z708,Z708⟩,⟨(R u38 Z1724 38),(R Z5771 u120 120),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u49 Z2543 49),Z6711,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,Z7642,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R (R Z7809 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u82 Z1000 82),(R (R Z5219 u87 87) u120 120),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u38 Z1927 38),Z6054,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u24 Z2874 24),Z6921,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u15 Z315 15),Z4024,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1273,(R (R (R Z5460 u32 32) u87 87) u96 96),Z1273,Z1273⟩,⟨Z2087,(R (R Z6330 u44 44) u108 108),Z2087,Z2087⟩,⟨Z3099,Z7106,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z517 15),(R Z4846 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1469,(R (R (R Z5660 u32 32) u96 96) u120 120),Z1469,Z1469⟩,⟨(R u110 Z2375 110),Z6559,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u127 Z3250 127),(R (R Z7391 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1791,Z5819,Z1791,Z1791⟩,⟨(R u113 Z2632 113),Z6738,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,Z7666,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z180,Z3767,(R (R Z7847 u44 44) u108 108),Z180⟩,⟨Z1058,(R (R Z5267 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2002,Z6091,Z2002,Z2002⟩,⟨(R u113 Z2955 113),Z6974,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z383,(R (R Z4528 u32 32) u96 96),Z383,Z383⟩,⟨Z1301,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1301,Z1301⟩,⟨Z2130,(R (R Z6432 u44 44) u108 108),Z2130,Z2130⟩,⟨(R u127 Z3151 127),Z7128,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4880 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1507,(R (R Z5713 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2401,(R (R Z6612 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u63 Z3266 63),Z7472,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),Z5057,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1819,Z5843,Z1819,Z1819⟩,⟨Z2683,Z6818,Z2683,Z2683⟩,⟨Z3572,Z7694,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38407 ok38407)
