import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s23638 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131954482479120) (lf 155655) (lf 155655)) (node (lf 59927477723173) (lf 8855274917277769089064) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361344659) (lf 9002893890470824935436) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 134154378182716) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 864791194952532022) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802102669491) (lf 837769591349788726) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 990900775847247892) (lf 121510733373595) (lf 121510733373595)) (lf 139105067245805)) (node (node (lf 10537361555) (lf 981901280086278228) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 1564692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258149) (lf 101166210285606) (lf 7047258149) (lf 7047258149)) (lf 3326229)) (node (node (lf 95119098552453) (lf 9297915703657241051164) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 1062954527768805432) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 13556711498) (lf 16846250187) (lf 16846250187)) (lf 3277145))) (node (node (node (lf 1335443) (lf 107212853313564) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594819598) (lf 1080956277062467624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158293) (lf 801730896981164052) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 8117513256112264724548) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 102265520750650) (lf 1171471) (lf 1171471)) (node (lf 1515703) (lf 900822185156345914) (lf 1515703) (lf 1515703)) (node (lf 6241820749) (lf 93469494558756) (lf 6241820749) (lf 6241820749)) (lf 974959)) (node (node (lf 85837127663781805736280076) (lf 1134992876326060048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 1004410480049553444) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 13960036394) (lf 15369543845) (lf 15369543845)) (lf 3359023)) (node (node (lf 6715398561535624495238) (lf 7084369465202851627036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59929625469003) (lf 122609103208522) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104127590573) (lf 16375513176) (lf 139104127590573) (lf 139104127590573)) (lf 3309923))) (node (node (node (lf 1171591) (lf 927848736896958504) (lf 1171591) (lf 1171591)) (node (lf 837769598262853778) (lf 8855274919476792344620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364932) (lf 14093533204) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443580601) (lf 8707854105766852788298) (lf 16443580601) (lf 16443580601))) (node (node (lf 149535729000460) (lf 963875884313002048) (lf 149535729000460) (lf 149535729000460)) (node (lf 1126004372998013082) (lf 9298086860234290741312) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138553297895580) (lf 6789203550022498926628) (lf 138553297895580) (lf 138553297895580)) (lf 9445859000902036996286)) (node (node (lf 1564833) (lf 1080958476085461008) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 122606955724842) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 108863999754296) (lf 1908841) (lf 1908841)) (lf 3178821)) (node (node (lf 12416524455) (lf 7822320292945868685340) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967755) (lf 945832893064839180) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194287) (lf 9002902918560800620594) (lf 16175194287) (lf 16175194287)) (lf 3309941))) (node (node (node (lf 2885787659) (lf 1135001675037114412) (lf 2885787659) (lf 2885787659)) (node (lf 7852236857) (lf 8855419034664868462636) (lf 7852236857) (lf 7852236857)) (node (lf 5973401685) (lf 891813885987192852) (lf 5973401685) (lf 5973401685)) (lf 16980598971)) (node (node (lf 1237139) (lf 116559171977292) (lf 1237139) (lf 1237139)) (node (lf 68723839311917) (lf 1135023662652096588) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876163) (lf 1098968476816998436) (lf 1876163) (lf 1876163)) (lf 3219847)) (node (node (lf 532513) (lf 1135017065582231568) (lf 532513) (lf 532513)) (node (lf 1646665) (lf 1564760) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 15838576700) (lf 16175145161) (lf 16175145161)) (lf 3391821)) (node (node (lf 102815948431499) (lf 774711499985092648) (lf 102815948431499) (lf 102815948431499)) (node (lf 16107839694) (lf 127552744914956) (lf 16107839694) (lf 16107839694)) (node (lf 132507057856721) (lf 114361557811256) (lf 132507057856721) (lf 132507057856721)) (lf 94568939094032)))) (node (node (node (node (lf 1106053) (lf 878294296783290396) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 7822284270745919422504) (lf 130303739125901) (lf 130303739125901)) (node (lf 8929206032956583854226) (lf 7748542315054057996300) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 7453376426261984362564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42334217707533) (lf 107214598144054) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651925142) (lf 7896071254737473241142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 134154378182676) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141304224719069)) (node (node (lf 12550627475) (lf 1080981569252753494) (lf 12550627475) (lf 12550627475)) (node (lf 106115624272032) (lf 14965768212) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852564549) (lf 13960003622) (lf 7852564549) (lf 7852564549)) (lf 3522845)) (node (node (lf 1026913085091496068) (lf 7084324429206577840156) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99740291233316286277107722) (lf 134155384815676) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1941613) (lf 1704024) (lf 1941613) (lf 1941613)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 963877533110681628) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260774) (lf 9298113868637915480104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 945846087204503572) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023639) (lf 1062957271447437380) (lf 2023639) (lf 2023639))) (node (node (lf 5301739535) (lf 963877535123947578) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 8043735281518988918842) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 101166076067876) (lf 6241755165) (lf 6241755165)) (lf 2105583)) (node (node (lf 990879889489084556) (lf 837761893560287248) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926090784102505085681668) (lf 122609506484260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927751) (lf 7231952432688632627242) (lf 7449927751) (lf 7449927751)) (lf 3506487)) (node (node (lf 8486322024707295297670) (lf 837755297698627612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 122610312151132) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399415980) (lf 129757942218856) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3244397))) (node (node (node (lf 11208351879) (lf 1080956280485314600) (lf 11208351879) (lf 11208351879)) (node (lf 8929061901273685835922) (lf 7822284272944942678060) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134155184283844) (lf 15838576660) (lf 134155184283844) (lf 134155184283844)) (node (lf 140753999134904) (lf 9003002015344788996178) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 5570453523) (lf 1080971125838446656) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 8855401031261475225664) (lf 35738222026781) (lf 35738222026781)) (node (lf 193522637176920) (lf 936846590034198564) (lf 193522637176920) (lf 193522637176920)) (lf 8658067521)) (node (node (lf 1564827) (lf 1135007169977434128) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 1564732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040712) (lf 120958627840056) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293509)) (node (node (lf 128105521160357) (lf 963856087936237596) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405666967695) (lf 7748371178268217606156) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 945870282903142450) (lf 16040911023) (lf 16040911023)) (lf 3375485))) (node (node (node (lf 10403029131) (lf 878307492130979886) (lf 10403029131) (lf 10403029131)) (node (lf 4093943829) (lf 7084387489496965791790) (lf 4093943829) (lf 4093943829)) (node (lf 1794139) (lf 108856349261844) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 12282159251) (lf 119857706909772) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 8855401042256591503444) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 8707745998485074772004) (lf 1892547) (lf 1892547)) (lf 3326211)) (node (node (lf 303139) (lf 1080980466318344208) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 15571083368) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 13960249412) (lf 1925227) (lf 1925227)) (lf 3440975)) (node (node (lf 8633913991695816810658) (lf 8043555127638289121320) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033618231379) (lf 909804095509331980) (lf 50033618231379) (lf 50033618231379)) (node (lf 1085498367919587536) (lf 1098992670636671032) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 102265520603152)))) (node (node (node (node (lf 1597573) (lf 878301993364799516) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 9298023796645367906344) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369477) (lf 990906276626792460) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936101522781798484) (lf 909834882774548548) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 95118293049483) (lf 963877534855512118) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362543159) (lf 8043735279319965663286) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1098993765584617492) (lf 1810525) (lf 1810525)) (lf 1153060609606975724)) (node (node (lf 14698373275) (lf 1135026965952036954) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 1004396186398179364) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 129753513033766) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 30239321546759) (lf 7822194192156302082076) (lf 30239321546759) (lf 30239321546759)) (node (lf 1053962173398212802) (lf 122608700555332) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016382146554406048989228) (lf 16376266868) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3440993))) (node (node (node (lf 1155205) (lf 774711505823563816) (lf 1155205) (lf 1155205)) (node (lf 1466419) (lf 9298239969427482083368) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 990883183660941332) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 9003056050843736145988) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 1135014320964337722) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550665754) (lf 9298059838636526469184) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 111061680865316) (lf 139103053766869) (lf 139103053766869)) (lf 2056431)) (node (node (lf 270363) (lf 927833887449874448) (lf 270363) (lf 270363)) (node (lf 117111478853765) (lf 1044940127917113380) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 13960101938) (lf 15638257863) (lf 15638257863)) (lf 3350935)) (node (node (lf 57728185999399) (lf 864776895462899740) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249052438445024641036) (lf 1062972121699680338) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211051) (lf 936849889508655154) (lf 7584211051) (lf 7584211051)) (lf 3375473))) (node (node (node (lf 13356032135) (lf 819749701120606252) (lf 13356032135) (lf 13356032135)) (node (lf 4094058533) (lf 927836086473424940) (lf 4094058533) (lf 4094058533)) (node (lf 12618104419557713788950) (lf 909824986230177812) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2056315)) (node (node (lf 14161240211) (lf 927851487487967304) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 9298239982621621616704) (lf 8389107771) (lf 8389107771)) (node (lf 193522637144096) (lf 8560090981101837107236) (lf 193522637144096) (lf 193522637144096)) (lf 2105597)) (node (node (lf 1826967) (lf 105558217064464) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 13289119814) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 13153894460) (lf 132506789404873) (lf 132506789404873)) (lf 3260743)) (node (node (lf 1400875) (lf 8043735265026314502172) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 765688906493804556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657386792662171752) (lf 1098992670234017842) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3359103))) (node (node (node (lf 13624270987) (lf 954858784151855150) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 9298023799943902789678) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191374922) (lf 134148203708436) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 68727329366109)) (node (node (lf 1515671) (lf 138549404860492) (lf 1515671) (lf 1515671)) (node (lf 516151) (lf 1004392886252634124) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 9002902910864219226148) (lf 1925283) (lf 1925283)) (lf 3293453)) (node (node (lf 1351843) (lf 6346436651858344083484) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 882810542271004722) (lf 128107132035271) (lf 128107132035271)) (node (lf 8255266891) (lf 129755526299716) (lf 8255266891) (lf 8255266891)) (lf 3162451)) (node (node (lf 1417261) (lf 7379481348182792060968) (lf 1417261) (lf 1417261)) (node (lf 102158438002440724053245970) (lf 1098955282677465100) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 107758045659196) (lf 1990771) (lf 1990771)) (lf 10939367440)))) (node (node (node (node (lf 1597575) (lf 878307490923020316) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 9298059825442386935848) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 990868890010189836) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 990906280384888900) (lf 16980549861) (lf 16980549861))) (node (node (lf 94567463469188) (lf 1135007172595253302) (lf 94567463469188) (lf 94567463469188)) (node (lf 12953526455) (lf 7822284280641524072506) (lf 12953526455) (lf 12953526455)) (node (lf 6241869853) (lf 134148203937812) (lf 6241869853) (lf 6241869853)) (lf 1153060609204256988)) (node (node (lf 51131384569877) (lf 774704900767711248) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 1004400584444756004) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 990883183661121574) (lf 15906676933) (lf 15906676933)) (lf 3424553)) (node (node (lf 100617059377319) (lf 9297933718055750565916) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 122609506762822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127639725) (lf 134154512400466) (lf 139104127639725) (lf 139104127639725)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 837761900606865448) (lf 13221601413) (lf 13221601413)) (node (lf 7718002739) (lf 8855256905078282829868) (lf 7718002739) (lf 7718002739)) (node (lf 121510330785989) (lf 13153894420) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577896633) (lf 1062963874825601098) (lf 16577896633) (lf 16577896633))) (node (node (lf 1224996691971784716) (lf 105558217089088) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138001260109979) (lf 981890277923455040) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553297944788) (lf 120957285662756) (lf 138553297944788) (lf 138553297944788)) (lf 2023647)) (node (node (lf 10551816850932691550222) (lf 1080956277062172688) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1026930679425286276) (lf 14966636582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 129754318340146) (lf 16577781959) (lf 16577781959)) (lf 3473729)) (node (node (lf 1333122668064743460) (lf 8043645193033766928412) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 1504245711217672206) (lf 134155384815704) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7449731119) (lf 97862440943666) (lf 7449731119) (lf 7449731119)) (lf 3506545))) (node (node (node (lf 1646725) (lf 94568939356204) (lf 1646725) (lf 1646725)) (node (lf 7852154917) (lf 1135001672419475500) (lf 7852154917) (lf 7852154917)) (node (lf 999917328870719638) (lf 990889780730806292) (lf 999917328870719638) (lf 999917328870719638)) (lf 8255135803)) (node (node (lf 10182981046450943836164) (lf 1080973872671359048) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362575917) (lf 8855392028460266979400) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 828752497295687716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105537)) (node (node (lf 4362346525) (lf 981890277923356688) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 1704127) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145189) (lf 14093533244) (lf 16175145189) (lf 16175145189)) (lf 3162443)) (node (node (lf 90068884532266470469812234) (lf 9298140883638609985564) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 132505178595529) (lf 111060070252556) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 9003001997752602951730) (lf 132507192107241) (lf 132507192107241)) (lf 89620666875920))) (node (node (node (lf 7453250302387237781643) (lf 1080959579020197934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 7896161322331974303790) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 990899676335603732) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672658419804)) (node (node (lf 3959660571) (lf 1080977171206242382) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 122609506287628) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 8707908128071660404772) (lf 1876069) (lf 1876069)) (lf 3457297)) (node (node (lf 1351717) (lf 7600815248872875294748) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1099000916571226162) (lf 14027399365) (lf 14027399365)) (node (lf 15906726091) (lf 127556637229126) (lf 15906726091) (lf 15906726091)) (lf 3359063)) (node (node (lf 33538124898317) (lf 7084369471799921393704) (lf 33538124898317) (lf 33538124898317)) (node (lf 118211795902611) (lf 7748515293456293724172) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 1044943972181000252) (lf 16846332147) (lf 16846332147)) (lf 117658683621392))))) (node (node (node (node (node (lf 155659) (lf 138549404860432) (lf 155659) (lf 155659)) (node (lf 59926403915789) (lf 7379562412976084877352) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206034056162730178) (lf 7453376395475658784780) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 1098993765584617532) (lf 16846315731) (lf 16846315731))) (node (node (lf 42332338626565) (lf 878307492667850806) (lf 42332338626565) (lf 42332338626565)) (node (lf 101717107859607) (lf 7379562420672666271798) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 1098987168514752532) (lf 138003407855771) (lf 138003407855771)) (lf 139105067245789)) (node (node (lf 10537361547) (lf 1080980471888609364) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 1826836) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 11140562982) (lf 7852630117) (lf 7852630117)) (lf 3375389)) (node (node (lf 774711505958748292) (lf 6420241642551826022428) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 50033081294923) (lf 14965997628) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 120959835799626) (lf 16846250155) (lf 16846250155)) (lf 3359067))) (node (node (node (lf 1597587) (lf 927831143905607708) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 1134999473396219944) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076869) (lf 882795691481792532) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986667575) (lf 8707809066472044118084) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973579) (lf 107214866579514) (lf 1140973579) (lf 1140973579)) (node (lf 12953526441) (lf 9298059835337991585850) (lf 12953526441) (lf 12953526441)) (node (lf 8389369941) (lf 6567806592340562624548) (lf 8389369941) (lf 8389369941)) (lf 14093889000144529899582)) (node (node (lf 121506572230797) (lf 774711497837576208) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 1004411579561197604) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 120957688315946) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 8486322024707362447522) (lf 819740899189112860) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132458688525) (lf 1062972121162809418) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399416036) (lf 127558113624156) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342691))) (node (node (node (lf 1237127) (lf 954870334661230632) (lf 1237127) (lf 1237127)) (node (lf 1089973376620322978) (lf 9297996777246626889772) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120960574963908) (lf 720916) (lf 120960574963908) (lf 120960574963908)) (node (lf 17248886969) (lf 129756331606104) (lf 17248886969) (lf 17248886969))) (node (node (lf 1204243) (lf 963877535526600768) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 8043735284817523802176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 801730897652367396) (lf 1827035) (lf 1827035)) (lf 2105473)) (node (node (lf 1826977) (lf 864786790262095888) (lf 1826977) (lf 1826977)) (node (lf 43435608825863) (lf 12819251250) (lf 43435608825863) (lf 43435608825863)) (node (lf 62129454243881) (lf 13960151096) (lf 62129454243881) (lf 62129454243881)) (lf 3195205)) (node (node (lf 128105521160359) (lf 9298059818845317169180) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300559) (lf 90169349013516) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 936859785113452594) (lf 16040943823) (lf 16040943823)) (lf 3252619))) (node (node (node (lf 5033271307) (lf 819750800632234030) (lf 5033271307) (lf 5033271307)) (node (lf 3825508373) (lf 9298140892434703007788) (lf 3825508373) (lf 3825508373)) (node (lf 5973401673) (lf 114361557778452) (lf 5973401673) (lf 5973401673)) (lf 16846315739)) (node (node (lf 1237127) (lf 116561319460940) (lf 1237127) (lf 1237127)) (node (lf 68723839311901) (lf 981902372551442508) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 936856485638996004) (lf 1876131) (lf 1876131)) (lf 3227907)) (node (node (lf 1319069) (lf 116553870311440) (lf 1319069) (lf 1319069)) (node (lf 48933166964805) (lf 14765514844) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145129) (lf 16375513148) (lf 16175145129) (lf 16175145129)) (lf 3457357)) (node (node (lf 129205167038635) (lf 7600833269868454576168) (lf 129205167038635) (lf 129205167038635)) (node (lf 131955422773448) (lf 129751768203276) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419347153) (lf 945857082320977976) (lf 141303419347153) (lf 141303419347153)) (lf 95668450738192)))) (node (node (node (node (lf 1138821) (lf 774708756574732316) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 7896071247040891846696) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929206034056095482002) (lf 909804096448970764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 8707755023276515573828) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 927841589735833654) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651826838) (lf 9298023804341949300790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 115454627168276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224653533)) (node (node (lf 14698111123) (lf 1080981571400237142) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922744) (lf 122609640030228) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 11140792358) (lf 7852564517) (lf 7852564517)) (lf 3359007)) (node (node (lf 1026915284114751620) (lf 7379472334386467536924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314800843) (lf 1004413780731969604) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 14765654108) (lf 68727060930667) (lf 68727060930667)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 1080953531236483100) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 8855401018067335692328) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 90165859352596) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023607) (lf 8707854102468317904964) (lf 2023607) (lf 2023607))) (node (node (lf 5301985295) (lf 981891933633462330) (lf 5301985295) (lf 5301985295)) (node (lf 33539064487979) (lf 900825483691229248) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 11006345252) (lf 8389369885) (lf 8389369885)) (lf 2105567)) (node (node (lf 120957017759898) (lf 864783491727163408) (lf 120957017759898) (lf 120957017759898)) (node (lf 97926681079912863791333380) (lf 1004418176631062564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 114360618287146) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 1384489) (lf 7822257242551085383708) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 129757339058284) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 134155988795496) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309933))) (node (node (node (lf 13355835527) (lf 1080971124227833896) (lf 13355835527) (lf 13355835527)) (node (lf 4094107699) (lf 8855301941074556616748) (lf 4094107699) (lf 4094107699)) (node (lf 1761367) (lf 16375513108) (lf 1761367) (lf 1761367)) (node (lf 135256306679992) (lf 1044956066809086040) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12013723795) (lf 1135012670153392192) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 9298122889031309770816) (lf 68723839311931) (lf 68723839311931)) (node (lf 193520221224992) (lf 7748434241857140441124) (lf 193520221224992) (lf 193520221224992)) (lf 1056881)) (node (node (lf 1826971) (lf 864793387331960848) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 1826876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 127555697705016) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342661)) (node (node (lf 15637749925) (lf 981870486714155036) (lf 15637749925) (lf 15637749925)) (node (lf 113813078204559) (lf 91268860657676) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 114361155387442) (lf 16040714415) (lf 16040714415)) (lf 3391869))) (node (node (node (lf 11476770955) (lf 900827139535339566) (lf 11476770955) (lf 11476770955)) (node (lf 7852236837) (lf 7822257252446690033710) (lf 7852236837) (lf 7852236837)) (node (lf 51133398278219) (lf 13959135252) (lf 51133398278219) (lf 51133398278219)) (lf 16846119099)) (node (node (lf 14429642899) (lf 119859854393420) (lf 14429642899) (lf 14429642899)) (node (lf 68723570745373) (lf 8855419056655101018196) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892515) (lf 9002893903664964468772) (lf 1892515) (lf 1892515)) (lf 3482023)) (node (node (lf 319523) (lf 1135023662652096528) (lf 319523) (lf 319523)) (node (lf 1477229061188665412) (lf 16376127604) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7449976939) (lf 13154058308) (lf 7449976939) (lf 7449976939)) (lf 3457359)) (node (node (lf 8633859947400709554314) (lf 8855211866882985787432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 63228026216531) (lf 114358605021196) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837136) (lf 891820483057057852) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 105564055535632)))) (node (node (node (node (lf 1138823) (lf 837759151358033948) (lf 1138823) (lf 1138823)) (node (lf 129753983303820) (lf 900812289551695912) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327403610195) (lf 1062963870664851468) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980549875) (lf 8117477227315245695044) (lf 16980549875) (lf 16980549875))) (node (node (lf 95118293049477) (lf 981884785264377910) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825655849) (lf 7379562422871689527354) (lf 3825655849) (lf 3825655849)) (node (lf 6241869909) (lf 120952453791764) (lf 6241869909) (lf 6241869909)) (lf 1153060609606975708)) (node (node (lf 1286173) (lf 1135039058432458864) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 12819136548) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 134151559610406) (lf 15638241477) (lf 15638241477)) (lf 3309861)) (node (node (lf 56628540153895) (lf 7895981168451274506268) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982089117834) (lf 1044942878508122180) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824868412175078228012) (lf 14093582418) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3473761))) (node (node (node (lf 1351813) (lf 878297596123529256) (lf 1351813) (lf 1351813)) (node (lf 3959873587) (lf 7822203208151649861676) (lf 3959873587) (lf 3959873587)) (node (lf 64327672045589) (lf 11945787412) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 8707773038774536716358) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 900827140743299136) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550600218) (lf 927847081589702720) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733455517) (lf 13959987236) (lf 121510733455517) (lf 121510733455517)) (lf 2056415)) (node (node (lf 270351) (lf 954855485616750608) (lf 270351) (lf 270351)) (node (lf 125908377182341) (lf 1062972118612672548) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257831) (lf 11946098738) (lf 15638257831) (lf 15638257831)) (lf 3375425)) (node (node (lf 57728185999397) (lf 7600923335263932383260) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124504285601153036) (lf 1099000918718709842) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211023) (lf 828760193877082162) (lf 7584211023) (lf 7584211023)) (lf 3441009))) (node (node (node (lf 1384583) (lf 837764099630121004) (lf 1384583) (lf 1384583)) (node (lf 4094058517) (lf 954857684640301100) (lf 4094058517) (lf 4094058517)) (node (lf 12618104419557713690646) (lf 114361155076116) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 8389615707)) (node (node (lf 14161436819) (lf 954873085252239432) (lf 14161436819) (lf 14161436819)) (node (lf 33539064438813) (lf 954873077803089992) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 9002812838871671652388) (lf 876645) (lf 876645)) (lf 17249050865)) (node (node (lf 1564815) (lf 927847081589604368) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 14966898758) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404841) (lf 13288128572) (lf 132506789404841) (lf 132506789404841)) (lf 3293511)) (node (node (lf 32438747504683) (lf 8855392004271011168284) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297806) (lf 101164465455116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657395039200723052) (lf 8117513246216660074546) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3383707))) (node (node (node (lf 11476885643) (lf 954870335063883822) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796967) (lf 7822320302841473335342) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765561280206010400794) (lf 114362363183124) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 68727329366077)) (node (node (lf 1515681) (lf 138551552344140) (lf 1515681) (lf 1515681)) (node (lf 516143) (lf 12818939916) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1098992669294493732) (lf 1990851) (lf 1990851)) (lf 3326221)) (node (node (lf 1368227) (lf 6420223628153316507676) (lf 1368227) (lf 1368227)) (node (lf 14027399367) (lf 891817741525762098) (lf 14027399367) (lf 14027399367)) (node (lf 7181262891) (lf 134153572876356) (lf 7181262891) (lf 7181262891)) (lf 3195219)) (node (node (lf 33538124898341) (lf 783718699239850024) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020455122562727954) (lf 7305793435686459179020) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 1044942872669356092) (lf 7852679251) (lf 7852679251)) (lf 13086851088)))) (node (node (node (node (lf 1204363) (lf 900827138327379996) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 927833887450169384) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995624981) (lf 1062926485121859596) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 1062963874422947908) (lf 16980549845) (lf 16980549845))) (node (node (lf 94568470126730) (lf 864793393975787578) (lf 94568470126730) (lf 94568470126730)) (node (lf 12953526455) (lf 8043645209526441345082) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294605) (lf 1098999263142838292) (lf 51133398294605) (lf 51133398294605)) (lf 1056891)) (node (node (lf 51131384569869) (lf 864776894657298448) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 860288694903832612) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1044926379995103270) (lf 15906676901) (lf 15906676901)) (lf 3457321)) (node (node (lf 127005875314855) (lf 7084333436405832597532) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458688581) (lf 1062972120894373958) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091621) (lf 14764703832) (lf 139104396091621) (lf 139104396091621)) (lf 3195235))) (node (node (node (lf 13221798021) (lf 864783498371137576) (lf 13221798021) (lf 13221798021)) (node (lf 102816619585683) (lf 7084387488397454164012) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206611) (lf 13288128532) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577798329) (lf 8707809069770579001418) (lf 16577798329) (lf 16577798329))) (node (node (lf 149534722342924) (lf 107215269232704) (lf 149534722342924) (lf 149534722342924)) (node (lf 855786745484361882) (lf 1080969471202000960) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510666338460) (lf 127554355527716) (lf 121510666338460) (lf 121510666338460)) (lf 2023615)) (node (node (lf 1319067) (lf 1134999473395925008) (lf 1319067) (lf 1319067)) (node (lf 8412670170696942895236) (lf 12819185706) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 134152364916786) (lf 16577781927) (lf 16577781927)) (lf 3506497)) (node (node (lf 101716168335525) (lf 8855301932278463594524) (lf 101716168335525) (lf 101716168335525)) (node (lf 1504262753983479822) (lf 9395404812) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16175194347) (lf 1098976173398392882) (lf 16175194347) (lf 16175194347)) (lf 3539313))) (node (node (node (lf 1646761) (lf 107213927055404) (lf 1646761) (lf 1646761)) (node (lf 7852154901) (lf 8855364991469339918380) (lf 7852154901) (lf 7852154901)) (node (lf 1108007568553951382) (lf 1044932977064558612) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599027)) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 963886874261880908) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 9002839860469435924516) (lf 1892581) (lf 1892581)) (lf 17248952513)) (node (node (lf 270365) (lf 1080969471201902608) (lf 270365) (lf 270365)) (node (lf 8486430125394151096454) (lf 1827024) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 720956) (lf 132506789388457) (lf 132506789388457)) (lf 3244363)) (node (node (lf 102816082665643) (lf 6715389554328785485864) (lf 102816082665643) (lf 102816082665643)) (node (lf 131955422773448) (lf 13959790604) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192107217) (lf 9003056040948131495986) (lf 132507192107217) (lf 132507192107217)) (lf 107212852920336))) (node (node (node (lf 1155085) (lf 1080971124630487086) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 8043735274921919152174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 1062957271447273492) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672658288700)) (node (node (lf 6107144219) (lf 1135020366734786638) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 122604942458892) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 9003056033251550101540) (lf 7315726437) (lf 7315726437)) (lf 3490065)) (node (node (lf 3020234789) (lf 7822176177757792567324) (lf 3020234789) (lf 3020234789)) (node (lf 15638012101) (lf 105015708975160) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 129755660517446) (lf 15906726059) (lf 15906726059)) (lf 3424599)) (node (node (lf 59927477723179) (lf 7822239234749645635624) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361361107) (lf 882782498684698636) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 945866977925742652) (lf 16443662547) (lf 16443662547)) (lf 119857706909712))))) (node (node (node (node (node (lf 286739) (lf 138551552344080) (lf 286739) (lf 286739)) (node (lf 59927477723149) (lf 864783492532666408) (lf 59927477723149) (lf 59927477723149)) (node (lf 8043744303020015894674) (lf 8707754992490189996044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 120952453791804) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957921293) (lf 900827140072210486) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968418983) (lf 864791189114060854) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407790235) (lf 111056580591636) (lf 138003407790235) (lf 138003407790235)) (lf 139105067180253)) (node (node (lf 12550643867) (lf 1135023667417153620) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 105015306240020) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 107763280150566) (lf 7315693637) (lf 7315693637)) (lf 3391773)) (node (node (lf 1026915284316102818) (lf 6715389547731715719196) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 58829979639883) (lf 120959097602108) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 129755928952906) (lf 15772246187) (lf 15772246187)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 954870333855924252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 8855364989270316662824) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672078421) (lf 891802890870751252) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023667) (lf 9002956971651933814852) (lf 2023667) (lf 2023667))) (node (node (lf 1140973575) (lf 927843788759089210) (lf 1140973575) (lf 1140973575)) (node (lf 1581241) (lf 954865381221695546) (lf 1581241) (lf 1581241)) (node (lf 6241820701) (lf 936842191987621924) (lf 6241820701) (lf 6241820701)) (lf 2105595)) (node (node (lf 121506840682637) (lf 783718697226534928) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412161093) (lf 1004413778584485924) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 129753781469226) (lf 7047274567) (lf 7047274567)) (lf 3424567)) (node (node (lf 8486285992611741450374) (lf 7822239228152575868956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710733) (lf 122609641062482) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167084) (lf 129757136912476) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178857))) (node (node (node (lf 1368199) (lf 963877533915988008) (lf 1368199) (lf 1368199)) (node (lf 1089971177395601554) (lf 7379562415175108132908) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134155184283858) (lf 14764703764) (lf 134155184283858) (lf 134155184283858)) (node (lf 140753999134952) (lf 134154378182744) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 3422724115) (lf 981891934036115520) (lf 3422724115) (lf 3422724115)) (node (lf 4362575931) (lf 8855392024062220468288) (lf 4362575931) (lf 4362575931)) (node (lf 1827031) (lf 7305712384087305895972) (lf 1827031) (lf 1827031)) (lf 8658067569)) (node (node (lf 1269911) (lf 954858784151683088) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 14966734898) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129454227497) (lf 115461069619256) (lf 62129454227497) (lf 62129454227497)) (lf 3227973)) (node (node (lf 15637749927) (lf 927827290380402716) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967751) (lf 738667308729532428) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943791) (lf 8117477217419641045042) (lf 16040943791) (lf 16040943791)) (lf 3449251))) (node (node (node (lf 5033517067) (lf 837765199141748782) (lf 5033517067) (lf 5033517067)) (node (lf 7852204069) (lf 9298239971626505338924) (lf 7852204069) (lf 7852204069)) (node (lf 5973385289) (lf 945857082320945172) (lf 5973385289) (lf 5973385289)) (lf 16846315707)) (node (node (lf 1499287) (lf 117658683621452) (lf 1499287) (lf 1499287)) (node (lf 4094009373) (lf 1135026961187029068) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 7748515306650433257508) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 12953329821) (lf 138546787221520) (lf 12953329821) (lf 12953329821)) (node (lf 57729259987013) (lf 14967079004) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638012073) (lf 108864805060676) (lf 15638012073) (lf 15638012073)) (lf 3359055)) (node (node (lf 129204227498123) (lf 7822194198753371848744) (lf 129204227498123) (lf 129204227498123)) (node (lf 16107839688) (lf 134149814779916) (lf 16107839688) (lf 16107839688)) (node (lf 9445818464107210014928) (lf 101160975827000) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 100066497314832)))) (node (node (node (node (lf 1204357) (lf 783715955829489692) (lf 1204357) (lf 1204357)) (node (lf 95119165653132) (lf 8043645199630836695080) (lf 95119165653132) (lf 95119165653132)) (node (lf 1744981) (lf 8117477196528920117260) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 936859786321412164) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 81000834017446539126980612) (lf 927848737836482614) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653868811560468630) (lf 7822320307239519846454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 990907372917112852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139104664527069)) (node (node (lf 12550627467) (lf 1135024766928781398) (lf 12550627467) (lf 12550627467)) (node (lf 140750441922720) (lf 129757338238996) (lf 140750441922720) (lf 140750441922720)) (node (lf 6778560549) (lf 120957419880486) (lf 6778560549) (lf 6778560549)) (lf 3490079)) (node (node (lf 1368103) (lf 774704902915325980) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 122609506746436) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 15570960488) (lf 68727060930637) (lf 68727060930637)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 1134996726765027356) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 8855419032465845207080) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 11140382740) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880279) (lf 9003002007648207601732) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 1080966176089964602) (lf 11745222795) (lf 11745222795)) (node (lf 32439015923739) (lf 7600959383852160712768) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556701) (lf 107763145932836) (lf 68725718556701) (lf 68725718556701)) (lf 2105535)) (node (node (lf 120956816408716) (lf 900812289282998288) (lf 120956816408716) (lf 120956816408716)) (node (lf 97926681115941660810297348) (lf 122606553071652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 11945869362) (lf 16040927463) (lf 16040927463)) (lf 3440955)) (node (node (lf 31338833174565) (lf 9297996768450533867548) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625468941) (lf 134155385569396) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135039063399366828) (lf 134156257230956) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342701))) (node (node (node (lf 11208417415) (lf 1134999476013858856) (lf 11208417415) (lf 11208417415)) (node (lf 3825623077) (lf 9298023798844391161900) (lf 3825623077) (lf 3825623077)) (node (lf 48934106587207) (lf 882803388063301652) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753999036600) (lf 1062970465587003480) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14161207443) (lf 1135014321366990912) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 8855419045659984740416) (lf 4094124077) (lf 4094124077)) (node (lf 1585337443753328672) (lf 801730899531415588) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 8657969217)) (node (node (lf 1237135) (lf 954865381221548048) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 13154902084) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282128667113555558440) (lf 129754720993336) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162439)) (node (node (lf 15637881001) (lf 1080949679992700956) (lf 15637881001) (lf 15637881001)) (node (lf 131405532684431) (lf 8117315066942334484492) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 990906279176929330) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3416479))) (node (node (node (lf 13624254603) (lf 95668450983982) (lf 13624254603) (lf 13624254603)) (node (lf 7852236821) (lf 864786791067549742) (lf 7852236821) (lf 7852236821)) (node (lf 67626206978123) (lf 115454224334868) (lf 67626206978123) (lf 67626206978123)) (lf 9298289549712696230074)) (node (node (lf 14429642887) (lf 131952334995532) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 9298140914424935563348) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 891802892078989348) (lf 1990891) (lf 1990891)) (lf 3383707)) (node (node (lf 352291) (lf 1135024762163740688) (lf 352291) (lf 352291)) (node (lf 114912455614661) (lf 16376389748) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742795) (lf 120959433146436) (lf 7315742795) (lf 7315742795)) (lf 3490127)) (node (node (lf 8633913990596238000266) (lf 9297933724652820332584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618214931) (lf 945832893065166860) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731804368) (lf 114362363183164) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 107215269134352)))) (node (node (node (node (lf 1204359) (lf 864776894657355804) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 7822320299542938452008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369429) (lf 8707809035685718540300) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662549) (lf 8707773037675025088580) (lf 16443662549) (lf 16443662549))) (node (node (lf 774704907278172292) (lf 1080963977066709046) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953558569) (lf 864793388137316410) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869901) (lf 127550328864788) (lf 6241869901) (lf 6241869901)) (lf 1153060609606910172)) (node (node (lf 33537050976269) (lf 1135039060579942512) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 14966620196) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 114360349851686) (lf 15638241445) (lf 15638241445)) (lf 3326245)) (node (node (lf 88859811120682653817520134) (lf 8043555121041219354652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 1062972120760156228) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 120960372670546) (lf 139104396091627) (lf 139104396091627)) (lf 3490145))) (node (node (node (lf 1613957) (lf 819747502097350696) (lf 1613957) (lf 1613957)) (node (lf 3691405331) (lf 7084369473998944649260) (lf 3691405331) (lf 3691405331)) (node (lf 64327135043605) (lf 12348489748) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 1062958370959065158) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 105558217064483) (lf 13892968591) (lf 13892968591)) (node (lf 102816351084699) (lf 954868679756578880) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 115459727441956) (lf 139103053766813) (lf 139103053766813)) (lf 2056383)) (node (node (lf 221199) (lf 963862685005709328) (lf 221199) (lf 221199)) (node (lf 1026937276696404162) (lf 1099000915631702052) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911047) (lf 120958225186866) (lf 16040911047) (lf 16040911047)) (lf 3408193)) (node (node (lf 1333096278779019300) (lf 7822284264148849655836) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1695823) (lf 122610311200856) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 9002839868166017318962) (lf 7584210991) (lf 7584210991)) (lf 3457393))) (node (node (node (lf 1646727) (lf 864785697394393132) (lf 1646727) (lf 1646727)) (node (lf 7852236851) (lf 981879282807177260) (lf 7852236851) (lf 7852236851)) (node (lf 135804116164759) (lf 945853783786012692) (lf 135804116164759) (lf 135804116164759)) (lf 8389615675)) (node (node (lf 945853788618670227) (lf 963880284506996808) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 68723570860077) (lf 1135017065582264392) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 828752495416639524) (lf 942181) (lf 942181)) (lf 17249050817)) (node (node (lf 8191210140627507527822) (lf 954868679756480528) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 13557555274) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257865) (lf 13556596796) (lf 15638257865) (lf 15638257865)) (lf 3342663)) (node (node (lf 90067113590792198824411146) (lf 9298113862040845713436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092566125265038) (lf 9395732492) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657395039200723048) (lf 9002956961756329164850) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506559))) (node (node (node (lf 13624369291) (lf 963865988708352046) (lf 13624369291) (lf 13624369291)) (node (lf 30239992635415) (lf 954858784151928878) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191374874) (lf 945863679390810132) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 68727329235005)) (node (node (lf 12349341846) (lf 954876383787122766) (lf 12349341846) (lf 12349341846)) (node (lf 1581247) (lf 1004410478438940684) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 8117513238520078680100) (lf 1990819) (lf 1990819)) (lf 3375377)) (node (node (lf 1400995) (lf 7084306414808068325404) (lf 1400995) (lf 1400995)) (node (lf 15638012103) (lf 1004418177570586674) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 13960265798) (lf 16040960235) (lf 16040960235)) (lf 3277139)) (node (node (lf 24741897609229) (lf 7822203205952626606120) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953392339) (lf 7453367388276404027404) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 909835981346619452) (lf 7718199347) (lf 7718199347)) (lf 113260637044752)))) (node (node (node (node (lf 1335435) (lf 89620667269148) (lf 1335435) (lf 1335435)) (node (lf 61026049810471) (lf 954855485617045544) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158341) (lf 8707854071681992327180) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547861) (lf 1098992671441977412) (lf 16443547861) (lf 16443547861))) (node (node (lf 774704907278172292) (lf 878307492936286266) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416639145) (lf 8855301948771138011194) (lf 12416639145) (lf 12416639145)) (node (lf 51133398294557) (lf 91270471270436) (lf 51133398294557) (lf 51133398294557)) (lf 1056879)) (node (node (lf 85835946946058649289785356) (lf 85767007469584) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 105014366797860) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 101166478721066) (lf 16443547845) (lf 16443547845)) (lf 3162411)) (node (node (lf 100617059360903) (lf 783712102170083356) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 1098987173548294214) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 15570108504) (lf 132507057823917) (lf 132507057823917)) (lf 3228003))) (node (node (node (lf 1105927) (lf 900827139132686376) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 837764093791649836) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319301) (lf 13556596756) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248985321) (lf 990902974870650954) (lf 17248985321) (lf 17248985321))) (node (node (lf 1224996691971784716) (lf 927848738507571264) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1126004372998078634) (lf 1135012667535753280) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1135028616763703452) (lf 129753378816036) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1958111)) (node (node (lf 1319063) (lf 94563100622864) (lf 1319063) (lf 1319063)) (node (lf 1026937276495052932) (lf 860285396771553322) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 12348522552) (lf 15503777959) (lf 15503777959)) (lf 3522881)) (node (node (lf 11342766245) (lf 9298023790048298139676) (lf 11342766245) (lf 11342766245)) (node (lf 1504262753983447054) (lf 76969840640012) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16175194343) (lf 936857586090164274) (lf 16175194343) (lf 16175194343)) (lf 3178869))) (node (node (node (lf 109962438164612) (lf 963877534184423468) (lf 109962438164612) (lf 109962438164612)) (node (lf 4094107685) (lf 8855392013067104190508) (lf 4094107685) (lf 4094107685)) (node (lf 1108007568553853078) (lf 1098976173398310932) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980599019)) (node (node (lf 3691175955) (lf 1135017070347386952) (lf 3691175955) (lf 3691175955)) (node (lf 8389140541) (lf 981901273039798348) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 114360215633956) (lf 1925349) (lf 1925349)) (lf 3162371)) (node (node (lf 4362346513) (lf 1135012667535654928) (lf 4362346513) (lf 4362346513)) (node (lf 8486466154191170060422) (lf 14094426194) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 14764703804) (lf 15638241481) (lf 15638241481)) (lf 3342667)) (node (node (lf 96218878664843) (lf 6862963506918730334248) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027440328) (lf 9395961868) (lf 14027440328) (lf 14027440328)) (node (lf 132507192074449) (lf 882806686598266936) (lf 132507192074449) (lf 132507192074449)) (lf 92369915805712))) (node (node (node (lf 15944059559947) (lf 1135002774548742190) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957927) (lf 8855392014166615818286) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 1098986069003108372) (lf 121510733439131) (lf 121510733439131)) (lf 114852675792889672121417788)) (node (node (lf 6107127827) (lf 1135020368882270286) (lf 6107127827) (lf 6107127827)) (node (lf 1581121) (lf 1062972117002059788) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 93469628776486) (lf 7852597349) (lf 7852597349)) (lf 3522833)) (node (node (lf 2751766533) (lf 8043537106642709839900) (lf 2751766533) (lf 2751766533)) (node (lf 15638077641) (lf 882810542673657912) (lf 15638077641) (lf 15638077641)) (node (lf 16040943819) (lf 134153707094086) (lf 16040943819) (lf 16040943819)) (lf 3473751)) (node (node (lf 59926403964941) (lf 8855256902879259574312) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410819158163) (lf 8117450174931155845132) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 111056580591676) (lf 16443662515) (lf 16443662515)) (lf 119859854393360))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 756694358065217564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 7600923341861002149928) (lf 95119232770189) (lf 95119232770189)) (node (lf 8929188018558074372242) (lf 936859782563315724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 127550328864828) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143965709) (lf 100066497495094) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010591510958326464662) (lf 7822284278442500816950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 13959364628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304224719085)) (node (node (lf 14698127515) (lf 981902379597906006) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 122607492284436) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693605) (lf 108862791794726) (lf 7315693605) (lf 7315693605)) (lf 3490077)) (node (node (lf 8412490009117514285188) (lf 6862963500321660567580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99740291179273090748661770) (lf 127556167467068) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 14094565458) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473755))) (node (node (node (lf 1409392645) (lf 963859940924637212) (lf 1409392645) (lf 1409392645)) (node (lf 855780147877691534) (lf 8855392010868080934952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076821) (lf 114360215437332) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023655) (lf 990899676335767620) (lf 2023655) (lf 2023655))) (node (node (lf 3154255887) (lf 954870335869190202) (lf 3154255887) (lf 3154255887)) (node (lf 1515689) (lf 1135009369000869946) (lf 1515689) (lf 1515689)) (node (lf 8389369933) (lf 97867541135396) (lf 8389369933) (lf 8389369933)) (lf 2105591)) (node (node (lf 87971467575436) (lf 819747494782369808) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926681115943860034904130) (lf 114362028425252) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 936846590436851754) (lf 7047274535) (lf 7047274535)) (lf 3473719)) (node (node (lf 8486322021408760414342) (lf 7084387479601361141788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625468997) (lf 14966980696) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080994218402152620) (lf 134155183489116) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211625))) (node (node (node (lf 1630343) (lf 981877088682983464) (lf 1630343) (lf 1630343)) (node (lf 1089973376418857106) (lf 864785691555921964) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134154714497220) (lf 15570108436) (lf 134154714497220) (lf 134154714497220)) (node (lf 1153056760913526968) (lf 1062964968028831826) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 5570207763) (lf 1080969474624847936) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026797) (lf 9298113881832055013440) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 7453286336677250744356) (lf 1827023) (lf 1827023)) (lf 1056893)) (node (node (lf 1269903) (lf 864791188308672528) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 12819300408) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129453998121) (lf 12348751928) (lf 62129453998121) (lf 62129453998121)) (lf 3260741)) (node (node (lf 12416524453) (lf 954848888547278876) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 7305649320498383061004) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 9002920932959310135346) (lf 16040911055) (lf 16040911055)) (lf 3187075))) (node (node (node (lf 9597722763) (lf 864786796906020910) (lf 9597722763) (lf 9597722763)) (node (lf 7852204053) (lf 7822239238048180518958) (lf 7852204053) (lf 7852204053)) (node (lf 1549287205854937160) (lf 101160975794196) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 16846250203)) (node (node (lf 1761431) (lf 117660831105100) (lf 1761431) (lf 1761431)) (node (lf 8389107757) (lf 9298113889528636407886) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 8560172045895129923620) (lf 1990887) (lf 1990887)) (lf 3293443)) (node (node (lf 1581217) (lf 1135020364117164048) (lf 1581217) (lf 1581217)) (node (lf 57730333745223) (lf 15570821224) (lf 57730333745223) (lf 57730333745223)) (node (lf 8855486620552901755048) (lf 111063828348996) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408207)) (node (node (lf 6862972516324592599178) (lf 7895981175048344272936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 891789696731414540) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 1098979471933276216) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 107214597963792)))) (node (node (node (node (lf 1335429) (lf 819744752848519196) (lf 1335429) (lf 1335429)) (node (lf 129753983303844) (lf 8855301938875533361192) (lf 129753983303844) (lf 129753983303844)) (node (lf 51133264076883) (lf 8707773006888699510796) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389566549) (lf 7748542345840383574084) (lf 8389566549) (lf 8389566549))) (node (node (lf 81000834017453136196747268) (lf 954870335600754742) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1515577) (lf 954863182198439990) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1062964968028782612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445872513900345131228)) (node (node (lf 14698111115) (lf 1080983768276009050) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 134155384815636) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906709733) (lf 127554489745446) (lf 15906709733) (lf 15906709733)) (lf 3178789)) (node (node (lf 30239724216359) (lf 7600833263271384809500) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461643) (lf 1004418178778546244) (lf 129206509461643) (lf 129206509461643)) (node (lf 68726792233005) (lf 15839395948) (lf 68726792233005) (lf 68726792233005)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 1135014318951071772) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 9298140890235679752232) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 91265370996756) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 8707908145663846449220) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 1135009371618508858) (lf 13892706443) (lf 13892706443)) (node (lf 67623924949035) (lf 7822320312737077985344) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718491165) (lf 108862657576996) (lf 68725718491165) (lf 68725718491165)) (lf 2056439)) (node (node (lf 120957017759884) (lf 92364077334544) (lf 120957017759884) (lf 120957017759884)) (node (lf 125908377215173) (lf 1004423674189283364) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 107764085456946) (lf 16577798375) (lf 16577798375)) (lf 3506491)) (node (node (lf 57727112241189) (lf 7379562406379015110684) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285601153092) (lf 122609640079442) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1957999) (lf 828760191998033970) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 783720904101576748) (lf 13355901063) (lf 13355901063)) (node (lf 3825623061) (lf 7822320301741961707564) (lf 3825623061) (lf 3825623061)) (node (lf 12617969311018801217558) (lf 891810587452260372) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 140753864818872)) (node (node (lf 12013756563) (lf 109964249628744) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 9298140903429819285568) (lf 4094124061) (lf 4094124061)) (node (lf 193522637176864) (lf 8117369123332002562084) (lf 193522637176864) (lf 193522637176864)) (lf 1056833)) (node (node (lf 1564823) (lf 900825483422728208) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 14966882372) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145191) (lf 134152767569976) (lf 16175145191) (lf 16175145191)) (lf 3211591)) (node (node (lf 1044936279962468516) (lf 1134992876326453276) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092566125297862) (lf 93467883945996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 1044949474705473586) (lf 1974385) (lf 1974385)) (lf 3539325))) (node (node (node (lf 11476787339) (lf 107214061273134) (lf 11476787339) (lf 11476787339)) (node (lf 7852040213) (lf 7822284274044454305838) (lf 7852040213) (lf 7852040213)) (node (lf 51133398212635) (lf 5906071572) (lf 51133398212635) (lf 51133398212635)) (lf 2072701)) (node (node (lf 14429905047) (lf 131954482479180) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 9298239993616737894484) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 8117459195324550135844) (lf 1925315) (lf 1925315)) (lf 3178765)) (node (node (lf 417827) (lf 1135026961187029008) (lf 417827) (lf 417827)) (node (lf 13490512069) (lf 105015306321970) (lf 13490512069) (lf 13490512069)) (node (lf 7315742763) (lf 127556503011396) (lf 7315742763) (lf 7315742763)) (lf 3539279)) (node (node (lf 8633913991695749628042) (lf 7084333443002902364200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102157552558725185994768402) (lf 76971720015884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011597586640) (lf 945863679390810172) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 109964249595920)))) (node (node (node (node (lf 1335431) (lf 864780749122306076) (lf 1335431) (lf 1335431)) (node (lf 129753983254668) (lf 8855337967672552390696) (lf 129753983254668) (lf 129753983254668)) (node (lf 51132995625029) (lf 9002956940865608237068) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 114362363347012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85771370446980) (lf 1080971125167358006) (lf 85771370446980) (lf 85771370446980)) (node (lf 4362543145) (lf 7600923351756606799930) (lf 4362543145) (lf 4362543145)) (node (lf 8389369947) (lf 129749620555796) (lf 8389369947) (lf 8389369947)) (lf 1139548161054703836)) (node (node (lf 51129237020685) (lf 756690501989793808) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 860285396368900132) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 91265371176998) (lf 16443613413) (lf 16443613413)) (lf 3162407)) (node (node (lf 88859811120685952352403462) (lf 8855211860285916020764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173196812426) (lf 1099000917779185732) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507057873069) (lf 129756465823826) (lf 132507057873069) (lf 132507057873069)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 878301994170105896) (lf 11074117765) (lf 11074117765)) (node (lf 7717969971) (lf 819749695282135084) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 491540) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896681) (lf 990906280787542090) (lf 16577896681) (lf 16577896681))) (node (node (lf 927837190347636870) (lf 105564055633984) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 138001260109995) (lf 963875879145537600) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053717661) (lf 11006574628) (lf 139103053717661) (lf 139103053717661)) (lf 2023663)) (node (node (lf 188431) (lf 981877083783626768) (lf 188431) (lf 188431)) (node (lf 954873085387358340) (lf 12819152934) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911015) (lf 127555295051826) (lf 16040911015) (lf 16040911015)) (lf 3440961)) (node (node (lf 1333122668064743462) (lf 7896071240443822080028) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1504262753983479878) (lf 129757338239064) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 7449960527) (lf 114361155158066) (lf 7449960527) (lf 7449960527)) (lf 3482023))) (node (node (node (lf 1384581) (lf 878307491996762156) (lf 1384581) (lf 1384581)) (node (lf 3422855189) (lf 1080958476085723180) (lf 3422855189) (lf 3422855189)) (node (lf 1108007568553951430) (lf 97862440861716) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8255266907)) (node (node (lf 5704491029) (lf 981894683016511560) (lf 5704491029) (lf 5704491029)) (node (lf 68723570860061) (lf 9298086864632337252424) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 936849888569131044) (lf 942187) (lf 942187)) (lf 2105585)) (node (node (lf 2214830097) (lf 963875879145439248) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 14966931530) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257833) (lf 1703996) (lf 15638257833) (lf 15638257833)) (lf 3424585)) (node (node (lf 90068884478223274941366282) (lf 8043744272225569259548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 107761535320076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 1098976173398622258) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 107215269134371))) (node (node (node (lf 13624500363) (lf 981880387217866798) (lf 13624500363) (lf 13624500363)) (node (lf 65424633258023) (lf 7822347324439237607470) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696388745191309338) (lf 107758045659156) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 68726792364093)) (node (node (lf 1269787) (lf 981897979403911246) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 1004413776973873164) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 1044925280483475492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440913)) (node (node (lf 1466531) (lf 756690504405811228) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 1044940128856637490) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 13288276038) (lf 16846266603) (lf 16846266603)) (lf 3391829)) (node (node (lf 59926403964965) (lf 9297942731852075089960) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092925651) (lf 936856484028383244) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 108857557303356) (lf 16577896691) (lf 16577896691)) (lf 116561319460880)))) (node (node (node (node (lf 1597579) (lf 85767007789084) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852366) (lf 981877083783921704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 46734814781461) (lf 11006148628) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 945863679793578052) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 94568470126724) (lf 900827140340645946) (lf 94568470126724) (lf 94568470126724)) (node (lf 12416639145) (lf 9298023806540972556346) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605853) (lf 747687704002871332) (lf 68725718605853) (lf 68725718605853)) (lf 1007727)) (node (node (lf 85837127663781805736280084) (lf 954848888546885648) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 882810541331480612) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 11408998442) (lf 16443547813) (lf 16443547813)) (lf 3309867)) (node (node (lf 127005875364007) (lf 7822203199355556839452) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 122609506795594) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091565) (lf 15838576728) (lf 139104396091565) (lf 139104396091565)) (lf 3260771))) (node (node (node (lf 4765048839) (lf 107213658619944) (lf 4765048839) (lf 4765048839)) (node (lf 133603213598867) (lf 7822257251347178405932) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 1703956) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248985273) (lf 1062960569982320714) (lf 17248985273) (lf 17248985273))) (node (node (lf 149535729000462) (lf 954870336271843392) (lf 149535729000462) (lf 149535729000462)) (node (lf 1126004372998078618) (lf 8855365002464456196160) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138553297944732) (lf 134151425392676) (lf 138553297944732) (lf 138553297944732)) (lf 1958079)) (node (node (lf 1319055) (lf 954857684640038928) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 860288695306485802) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 107764488110136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3547567)) (node (node (lf 128104447402149) (lf 900805692481929244) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858300615) (lf 891789696731086860) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 8117459203021131530290) (lf 16175194319) (lf 16175194319)) (lf 3277173))) (node (node (node (lf 1138699) (lf 1080958479508570156) (lf 1138699) (lf 1138699)) (node (lf 4094107669) (lf 8855401020266358947884) (lf 4094107669) (lf 4094107669)) (node (lf 9076798001593970114710) (lf 101159096746004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599003)) (node (node (lf 5838921751) (lf 113262784528460) (lf 5838921751) (lf 5838921751)) (node (lf 35738221912093) (lf 1080980466318344268) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990885) (lf 90165859549220) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 270353) (lf 954873077803057168) (lf 270353) (lf 270353)) (node (lf 8486466157489704943750) (lf 14966997074) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241449) (lf 15570108476) (lf 15638241449) (lf 15638241449)) (lf 3375437)) (node (node (lf 129204361732267) (lf 7084324435803647606824) (lf 129204361732267) (lf 129204361732267)) (node (lf 131955422773448) (lf 120955675049996) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419347177) (lf 891813885987225656) (lf 141303419347177) (lf 141303419347177)) (lf 107213658325008))) (node (node (node (lf 42332338626571) (lf 837769597188259894) (lf 42332338626571) (lf 42332338626571)) (node (lf 101717107957911) (lf 9298113871936450363438) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 108857557303316) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792886373586534460)) (node (node (lf 6107389979) (lf 963886881576763476) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 122606552645652) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 97867675353126) (lf 7047258181) (lf 7047258181)) (lf 3277077)) (node (node (lf 88255274378863047984037892) (lf 8855193845887406506012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249747652) (lf 122609506648120) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 13960298570) (lf 16040943787) (lf 16040943787)) (lf 3178841)) (node (node (lf 33538124849165) (lf 7084387486198430908456) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410953375891) (lf 8707745985290935238668) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 120960238452796) (lf 16577880275) (lf 16577880275)) (lf 131952334995472))))))
set_option maxRecDepth 524288 in
private def p23638 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xce2243c4c3090d0cde18d8336867b0c6c19e433586360cd21ccc31f07310e4e18f839287230c7c1c843d1898e0f421e7c4c7079d0f5626383d485170be4145428d85f20a32201c32108050b0e17b82c2857b0bdc15e42bb85ee0aea0d3c173034d068e0b981a2835305cc0d441ed82ea07b2120c177048109160bb824488170c842054405864210120d0c17303410d7618e835c88bf131422f445d898a117222dc4c508b50a2617c8288849305dc124424382ee090a123c177048d07be0ba81ee86bf0c741af435b863a0d6a1abc31d06ad0d6618e8358872b0c7c1ca4397863e0e5a204c3210811115e262845688b3131422c430b85ea0c2a184c2f50611123e261848e8917130c245448989861222246c4c309193cd618e8f349e5f0a84797409f8a36027a789c3211e253c0e0ba8f02831305c40c44ee982ca3ba2743c4c51d0d3a7e0bb8e9e9d1b0be4746437780720dda0e1c17303853d16016832c8e331f1438c47258f8a1c927a1c5c10bcd3d060ed82ba9e7f04140934f3d82ca0c3279dc16706193ce628c833c9e6f16542cd84f69e6b014429e835e9e6702c40568024865b0c4c1964f3189d200640d24f2f85f218ac07282889e5b31146ae811517bd379e0868de69c3f387c209842d085231d270fce1f0842107463b4e1f991610d470f44078642101a78ec0e71e393cae2108e209e53056c3cc811f0e131cfc3844d1982c23462793c0ff0cb20fa61f484749e4b198415e4e498b7a16ec27b428785f203941434e2d993638b420f8e48880f181c2034f2386420c6c2234f21820602440934f1f8da6167c3484f1d898a18c41a8845c9b3335cc625841f1b31101e06984069a331b3c2668eaf0dd930c618f858509ed027e01b820b013d2f366188bcd022a346215fc2f7057d3c6e01d833c9e33058c0a2812a9e2f3c4478ac045034d3c4e26184c508053c4629d85370d813c3e0ed82bc9e1b08145e14f0b8cc20afa751c6d31d453c2619084069d730394145475982e614cc0d14721814e0bc42da86cb1d7217543ac87209e0f029c11042c185ee0b02782c2f70cc20b02781c58500ee07b2116c2fb0459062e0b8851f0315307627f854c981b08a45ffc5c90b8a13da5fec44d08cd0ca6189832883b305b403081d897eb2fd45ff8bfd073a30725ffcbf5181a0e6c5ff4c0d87422fd66078c0d074e2fd2780c6af0d4a1932362c6c50cf53bfe073845a9c570e8c1cf8e2a80cb05b403281d88e931e2c3a441898a4200ec0c44efd806e060a77dc03703151c0639887009df31394273866c9def137426f866c9c7314f471c4ef581ae047a779c50f0a66061a778c15f1ddf029c776c7930df31edc37c80be9dd716d417980a7043d3ba636a830c860b1b1c176816105c20c12773c6c906053b9636584ce9dc7061c36886c09dc30c7426384c506bd3b7e31d86430d813b7603281d69db7034c205427985e209e276cc515013d3aae1768eaa9a4f05b40b78d269daf09f471c4ed580da0e4a769c10702060e4a768c2ed0d963ab475c8ecf8e663b363e987209d971e3c764c7cd0e093b1e36585b3077a175475ec7590ec9061e32e865b09ed027e0b881868137026c005809e834b05cc0d24e5f80da0e5271cc1731cbd386e6c7839d1afd304e6098e1b1d7a3832609ce39073e0e746094e399c720eac6034ec58b020e541c8801d0cc613da187c2f5061d3b0e09a80bc9d83197c25a86949d7f03ec23b4ebd874a0e745fb4ebb8b6a175275cc5b5031e08821e9c4c7016a0f4a75bc06d072d3ad633183fb09153ace0b08eab1d63133c757c73b0f2b1e5c3ca4ead85e20a54755c161060d3aa6178818f0b6a088409b827a9d4f196407f82b09d4b0bdc3348ea38b761b02750c61b0d253a7e30380d3048904be2fb862709ed04b6096813b025d3a76295803f06953a6e1be805c9d3317042f54e978062025a327c6610d81192e32786a70c953a56369868e9d271b7c3a04e9189c2136c1b9835a8dff058c07a46e58e8e1b9437f80d89d1f0cac2c987450f531f0c3d44e8d8c6a03bc1444e8b82fe151c2c84e898bbe17643604e878c6a03bc22d4e858f5e1bfa741c6370c7a1b02740c039067139fe2df85ea9cfb17041164e7b8cbe122a2f7c51503090a0e18f8e7a838714cc0e18283009a069a2f4c5e90d5217ba73dc58500ee0e5273cc66905790f4e2e583d284570bec1154699898e172c1eb46978d2e1a9434c4e77898e0f4a3a9c78b0ea51d663e987b08e9b1f1c3ac46df8dbe1d3273ac17103111d8e3db87628e3b1f1c38e4e7381ce05523bac6e50ee91e9e29283488dc31b843d343778a260dda3a7c6e10e9d0dde18d83770671089e17d82268e2f1f1c38b4e7182e2062a737c5270a9939b60608e6b8f2639a63db86f88b5b03ac07680248b5316b426e85a89ccf038c0708024861b0bd41864e658cbe041c2454e63814e02fa730c5eb0a1e17b272fc051034d1bb617683048dd716d436580a702be133c3c687930dda1bac3c186f90f6a11dc05e83a50ba539765e782031a49396e5e18cbd03fa328272cca49059a2a620bfc16902fd379e35686a503c20b026daccab04b234b266dcde719b609541358cc099b7336c1288db49bcf33546d782591bcd395e024804d02a9395635586a50222122a729c0390679394620884231919393e0fd82011941) (q (ReplayFast.packedGroup 6 0x410e7a8867a9f3b1b1c7ce50419e6608b281fc321063e122281ec2331a5940ee05a822ca073188c13c503787a63c0c7b0476980ae399c07a445388a61da281ac10b02a93d967b280be8e131c2409047cf81f219543e781208e0b12ac38241dd83ba08aa7eac0e71db939560888fd51ca93d8605a8f60a0671bcc3a550318dce1c7a817c54d205b1b843a14f3980723ce27fcc2f71ff140ae7a884cca05300d419b50278b3e17aa70dce1b1ad1409628f8184a023078480850238066146c7385021899e39ac7ee501f8f0a1e3a80ec6ed02421c1c39d501b815202f280cc06b202f00c404c4ef38b6602a4779501582c6049a809c6b11f4d404611d8024a01f076c7824fd783a203e47eb41038202040c012500d81ce11727ebc2d71fad402e3c28766a01304147824fef8b6a029c3c687931d9a39a43d78eeb1fde02f23d6c6f30f59401e5ef8bd707362f62802c7650775400e0e98d1ea0030e7c6b84fff8c5a1b027fec3831ff716e41dd4ff98cca0afc300c6010d8105960b28ff78db60c327fac5b9043d3fce0838ff182c604aa783c15f1e0d3fbe0fe85d29fdb1cec3ca84d09fd700a40474fe99fd20ea41d18d669fd335b41cf8d829fcf160c0f74fe58cd20b027f1c3f509161abc22d4fe1814e16d47794fdf8db63cea7eec0a701793f6e25586c7099d3f6636a8f3a9faf19541594fd59d3e0afa7e9c57b03d139ce2628e729fa31b24376867d1f9f1e8c39a4fcd82ba02247d544538ef6114a7e5c1611e813dbe7b785d29f930fd477f4f538d963d4c7a44fc7844e08b42e281ec9f8b1c543a54fc39cd613427e0cecd0de93efe32c838308ed3ef61fe8e7a9f7702ac1de4fb989563b2a7dbc6db1f493ed6335848e9f4b059c7d24ecb82b602147a48ecb0f2604d473480bc9f67167427b4fb188c60d047d7c62301be114a7bcc5b31ef13eb60538fab8dda3dfc05e4fa98cca042411f82c29f4f076c1154fa585460c3a3e7c67d0e131c243e74fa3839a17b27d0c0ff08ed3e7e02281a48b1f1b1c253858f1f3b3d4c2674ec39d8604827cdc53303493e6628c83349f2f3dfc3764f958a3606127c9c10709193e4609a85b307753e3e29e835c9f1b03ec24f865308ed3b2e0ad8eca9f17058c0944f6782be02a42d98f670ba53e26088866b0919175e35b845c8ba3175c34e85d09f0f056c2674f8582b23e0e36686ec9f0302fc7bfc6fb0e753df636786ec9d973d2476581209e831b3c7a04f7b81ca03d27bcc0a907753dde3d785d49eeb048476584ce9ee716cc1a083bc8f771cf43dd4f7180663d2a7b7cf6909a13db6021805c87d303ec32983e89ed7133c7b4c7950f713d9e37e80be9ecb1d9437a4f638b8208aa7b0c5cb04553d7e75883029ebb0d841b48367195a32bc7adc0351c3f011c02e4d999c3e36627acc0bf1eaf1bf42ea4f558ca611d27a9c67d1ea31e8c3c74f4f9dda3d227a6c7490e153d2e28a8e749e833ac43764f178dd21e32787c15f011239b673684ce8087010402181549e1b1b9c3854f079cda3d22351c1390d453bce05e85d30dfb1bf43dd4ee78b7e179276ec34d08b93b1601981829d731b1c25584cc9d6702b41134ead8b8208a2751c0d30c0e091a750c0331ce93a3e1898e8e8dd712543754e9b85f23ae2606c2fb181938ae0b98f168fab0bb475947d385ee3d023e8c3a51c551f3632e8ea28f97080478647c785e63c1a3e2c2fb1e1d1f0e0b98ef28f7f0bb477347b78ae63b723d3c3150f4d1ed63678eac8f2f0c7c762478b80623a6a3c4c6d11d410c1e1768306843f0bcc10f41d782da075a39fc15d1cc50d1e18a834686970c541a5427b85e209ea0cac16b0329065e0b5819684430bcc1104387862e0e1a0eac16d03a90c0e176830286030bb418042ff85da0bfa195c31306550c9e189832687e30c641f84349862a0d221f7c31907dd1cf639f873c8dfb1cfc37e41398f2e04e2383c7970e0d1db63cb876c8e631e5c3c446fb8f2e1bea003c731000d1c5639887148de71cc437946e78f161b9a378c78b0de11ebe3db87b48ed71edc3b5471b8f6e1c6a3bdc7c50ef51d5e3e287568f471f343e547858f9a1e123bbc7cd0eed1d863e687608f3f1f4c3cf46e98fa61ba23c1c7d30f051de63e987788ecb1f4c3b2472b8fa61caa391c7d30e451e863d787be8f031ebc3c0475b8f861d6a36ec7c70db91dc63e387708d471f54351479f8fa21a8a26cc79f09b11e763ce84d88f371e6c26c470d8f461362385c7a109b104e638681388dd31c2c09c40078dd2001a373c6e7000d1b8e37180068dbb1b74003470582b6133c3c787cd0e0a03e408f87cb0caa19ec3c687d30e56096c158c2ef05610ace17782b287130c5c1c443f386320fca728c42b1ca13ce618d8f389e4b0bdc7924e7b898639ea78ac1731e29394e18d8e529e370c6c78d4eff898a3bfa618c17518613c2e17b8f0a9daf14f476b4efb82e23bea77ec1711df93d260af8ee49e8f1b3c75540658ae60192769c31f1da53b5618f8ed49db7181c76d4eb7863e3ada748c0471d213a9e1778ea68bdf05c42f74e5f863e397a74ec3151d393a0618d8e809d6b130c75a4e7d85f639f273cc2f71cf1399625a8e6484530bec114422f85f608ba0c1c171030506160b8818487af131c1eb41e782ea079a0f5c17503d507a60ba81e886770c6c19d43398636) (ReplayFast.packedGroup 6 0x91a875c4c3098e0e4c1c8800b09ba0cf2874c69d099d3bee28f8efa9feb131426190da9d5702ac7fa421f8d9e3aac05585b9043d439e28c90b8a1cb3ddc18350e38d963d247b4cf690ba9438636683009eef3ddc39c4fcf82c21b3c329849705ba424c7e7867aa1bf17ec78950dd824e12ea86dc3211db5435e28d8ea0a1ab130c26390d18af20e42867c04706b1401e335811105813fa67f49006a19705cc0b881ce9f1f01447c750c58dae1932327c6d30c9d429e14e828aa0e706c42a650318a620d6a80ec65f090d3c362358adc9d1715ec2d34b9d8af20e525c9c6110b1a15225c0c1eb09ca06925bec585072d2dee083848e870f018c2b6838683b315bc0fe81d896ef09f40d34b7387de0d1a5b8c7a707df433c1f74387874a0e1a5b5c27d04892d8e073845896bb0eac1954b558c6a41ca5a8c4dd09b60efc1ad8b4980260e525a1c04706bd064e0e680f48323006c04c416b82d606440c98f0c967f056480e4b05960a2d2259ec68d162f145c30f4b0596262c5c134825116092cde1718a42962f2c5c59b8b129677083c04c47b7a0621eda59bd0d116d62cdc1338b00966f2c04853826d038e2dea2c8c56f0b212cc60098098963f0a3c0a74b17962e2c0258dc00d0036025a58bc2f705f209bc12185fd16d52bce03183868de31c7c37890b28e1b17ec784416f966e1c340b74a818bf613da3cec4ed03dd1d4e10b820d0af607ba386c2f905f607143ac416f966e1c340b747158ea61c2a389c4e50b551c4617b82f905f607a486281e68e1b06f484c416fa1aa05bc386850109fe2c7a386cb930a1a2cc20b7d0d502de2cda189c4e50b4508e62bc8e5e82df05bc1898239163e2dc4126858716f908e61898239162e1c342c38b1a8e1b092c58e42398e1a08e4128824d16f6161e0e0909884730c4c865823916ee161c389802f0e2205fa389c1f11fa62cf40f98b6e8e231c443708c1c8e1b0c4c12c8b4282df05bc5a1831385ee0be417d82430482139c00a81a884730bdc17c8b73216e2e720b7cb6716262d340b79099038209345c0416f84722d5486d816f0ade2cea0b7c23916aa05bc2fa83130b0f06ac84c4313805e432c17c82fb008a06a427290dd02fe1c4c3a48b5116ba0d9419583a707562d8c8608af282df00bc1898a8102de0bdc3868715213206ac0bf824d03e207dc2c38f0303822cfa11cc02f06262a040b78381073a15b42c382390e161c343ce87490e2a1ea4745832a95030be417d852321ad161e35a82f70d7e0be417d81f121ba13942c381a90026079a11cc2f705f208e411b8a80a1bb0bdc17d81f103ee07a459d50db85ee0bec86cc58500ee07ba86acb3705f20bec86a84db21af01140d450d5a1722cdc17c82fb21aa016c0d050d5808a2cda869c4e50729434617b82f9216d433e3ba87508dd703fc32c86eaa19b1b3c24a87d4a1970be417d90c98a7a01440d450c78ac21912862c4e5002606a275bc5791d6d430e0098096a18311e475b50bf808e0d7285ec51d087e394a85dc5790b4542e601a83389fa70bdc17d8fd2a16f17f412150b58a36082c77d50b380c2023a858c2a70c9942be0368096a15b147419a4c1d86ca149460e50ab8a620d72854c5f501920fc2853c2f705f2090c12084df001a39d2852c03506f60ce2851c51d214300d419e414f829e050407a509f8d5a1aec322509d8066426e28f8e74a1330be417d9097808a068284ac5b50ba5424e16e87bea1230bbc32a879e95270b4416e8a92a11f0b2c06f862304660a4413c87bf0e461cca7d5c15d1f553f167e2817ea11b05d40b9822892a705840af89528c0b1b5c2b185e68c031814300508b8caa19f20eec0251e6607727fdc0ab1ff52a6e3ba84d88efb1df44d3861b12952a5e35386b70bcd252e1748a9e8efb058c25b8a9f09662a6c54a860b211a194c3638491113622743be90850f1a1e3c3c987830f4639a433c858d153a252c847807b0246422c05c80a10152029c54b8a69098e0bec0aa508f8b123c8444d889d1c26049c07b814708ee0e041c18a970b7e0f5c10b804700660092846c2e71475422e79080931ccd1df60af894a82631e5439884cf026211da3bcc0a90efa1de43b5878d077a1a7483e508982ce0c22245c1110cd6122a843c6d10c3619227bfcf7f060d0ac607c8655056142163638497099d420e24a83831c6d4206367907ca0ff057c80d507d82be134283dc62301be09ea83cc4ab02413d46286832c8cff3d4433f47cf85ae1f3a83bccbd036636a283acbd3040632a2531d07514c612644cc5075892e12ac4ca507381de117a720c6531f39384e080812681a32fd43e88e1307563902066c0d1019a055271fc3fd097d306e71f8c1b073e38a24ecc4a7095212544ec507186f240a2837c4a7095212844ea506d85ee04140aa506b820a0b02834c5cb016a0f52833ccab17aa07d468f503981be40e2817d02f065541962bd81ea843f3b3c10f4f7d82c23df27d0c6591f41418e0828f0aa0c3057477586cd1d9a1ccc1834ec382ae1bec3838ec29fb7021c0ab8fdb20bf39ac05e505d820a403a82dc1db05813bce365815f1de539563528e54a0b300c404a505787ea116a82ac06d202d40ee2e5903aa0a7089c0a6828ca0a3056c7ed504f8ca619f2826c76b0f25412e1198ea6a09308cc15850478e563a9a822c0ef08b9))) (q (ReplayFast.packedGroup 6 0x9128bec48d07fa13028bdc57f03dd45d626d9174a2f326f424c8ace935b0b1416d82dd135945262fe9148a2ef05d40b88210a2eb13742e651738afa0e528b8c8b305b6206a8b7c06900ce0552025c04b06b545b62bf81eaa2d708cc81c5169895228728b3c07302a9459629a90faa2c70c8418d8440a29345242235161828e0b0a8afc0db0519414e0ba817302ee414a8aecb4306fd456e0c7907aa2b31aa435b90c69f770d047dd84d0a2af14b42b34fbba09a3eea181c15905b60c0a8aac68d0b55454e16d82c5130d45462548a56991f15d42d34b758b8e2dd263dcc8f082231ea8a7c2e91311451e1539146a29b41341db514b86420c7422b514982ee0c8430384f6a28f1aa435b85650c99451635486b701ce19142fd845a87ef0fdc77f4eb182c21b3c2538eb1052e424a858c6a90d6e42c2891c0e722453d7e0ad891a886f058416d8f5e81af183c06b8436a26f117489b8456a28701bc0f5500b9f7e402c7fe44538156037c22951418a2e1912815d02b2115114e1a0862308a544fe39282789f2712d47c9513da0be133a89dc01b002a02da228c0df08a13ca679484ce975b2eb46798c2704b6332289cc6c709461332229c453077944de0758408a26b05141465133891a121c0858f08a2630b647f64f5f89523d7a897c6cf1ebd33c636584d097532ea467840ef81de0a2a896c6a91f4944ae35886a90d29413e0178fc520691c2607d8709209d44a60359058a24f1e0c7df5125810e2782891c33f08b91c163638704a2430d6c0588226809b01340d3511f81e20552678ccf1184a096c662511d80a2069288dc6a90d6e19327f6c1611fd94466392907a9d670f041418eb29fdb1b3c7f68300a22f071c76251158d521adc322504583324112889c375008e40c2888ca4b149a16345234a43a2220b741628a42a22328ec1688a4ca21f296451e82cb148d441603580989d6717347598394a1f7011c1ad50a98ada3a3a853c10101a9077684681dc9d1f141474743ed89260fb2720c4971c8141e60ad90789f5b05747d6470585a21c12715d0991c5530ae2828c2a977314b45dc4b97819e2e5a5afc15f16bd0d1624c8344811f13fc047464f85ee193a7fec0ab1ff93efe07f8fbe9f7305747ee4f4185d63ee224ec15f1e810fa624e83e8a06b143481a41d783fa075a852c2df1f09411607290a685630b5c15843018d9e0c021acc03306b139962618e64a06b00bc1954fc79f8e40d445782c9105940d616582e310253f1e44d88cb05ae205a0ebc0610ade075a7b8c479072d3d167e381e69e6b18d48224f138a5a14bc3604edb8a26429276cc5131d01322603580670455320e267904d077919fe365858d0cfe4142615c39d064d0d660e58ed8809f013c1ac4bb98aea143c27b4bb58a6a0d6a1dcc0a907712ebe5d78c5704a230aa5d7c26904a633325d6cbad04ae09bc6e84bad991209646294ba99752096412b8c829753313c1378dc09743072c7b84b97829605245c7c601048d2e0e0548f8096eb170c27b4b5f814e417c7a447d58d9e1f525a9c0a90b660ef2240c07509020e5a5a2c6a90d621a3a5a0c6d10c892bee261903495c71b6479d434581f60d121f6c4611e4e407c265434582b6048219ac7990e7a3d1a062c26f04b62c62047c3651e89017e5a983150286052c26184c7018a43dc19a8ae315f62ebc581802707da04a45da811713ae2d145d08399072643545a0805f176e05b40fe83ad011e272c4e283450ddd2d1623583a313952b8e57180c5167314741f68b3895c72d4c19a8143029612445a2844d0252275c26284c30952126457149d7898a130c4e4849513ad2d1606290f70a3a2d7a19ac0c521ee14745a98335168a2d7e8788ba4968b147485e8b3921f613140a1814b098611348788b9f08d62b8c254812b13ad2ce68788ba8866b031428e8334965f082404c4335a1e22e9a062c0c51605054622690a8818b031459c910d165a09a45c140c5969e0cd45a9910509fe00b419687470f02119c062858b16a611345af40c5969e0cd45a9910509fe00b4196874b0e022ce40a884c50286130c07a910d018a2dd41908edb172e030c06c8b4516362cba5bac335169e00b45a9910509fe0cb43a3878117fa2d7a062c11301b2030c06380c5172e2e3c5ba4b97898a130c5c8c5fb08152e3e2fe8b6a965f2bc408b8b2e968b095c5a24a9b837a017219bca9b07e10cd619a8337171e2e5c2168b90971f10d42158bb8866f0cdc19a840d21be2e3c2158bae866f0cd420f841517210cd619a840d09be3c4c01a833706f22e9c20a8ba4866b103419a8379174e10b420a8ba521be2eb25a9cb53098e131479a8b38a21b06f484e510b82a2050c07a510989da137c2d54f0d882e0e6c78651078a323a02882c36706ca2e422c5c43b21bd15262c585489e37148478d5103a05a0cb2880d1010e8540ce26383e08eb715ec0f646dda0660caa1f6c43f0eb50d161f683450db93f0e054815f08df3f0c05f446d88de11b435151018dc2152287fc1c71d4143f60198e70a1f7130c2638ed48eb742f40a1814b09864372371c03f0a560d221c3c6e30eb60e1a87cc1bd214d43de21e90dea1eb131426390f48e27136c38950f5808e0dbc1ac50f38a3243c61bc90b8a1df131426184c707260e4400d84ed08150e6626184c700ee16141cc50ed8bfa) (q (ReplayFast.packedGroup 6 0x2fa23dc6cb1fde4802201c47b080549ee45d88b7004949e635b8c07051549de2bc8396954f155c2af84f694b313c427185aa947b2a9c52c82cb14792a9e17082c7154d21660ba8e5b10b133ee27f8cfa982f10442148c16a4eb13c427185a2a3d705d48f552739e6a3da407752718ac61b5c14f864c9c8f040c0934e299c92179a2a5c5270a9531ee63d8c971c52107c7234c7b98f610ac20a8e22972f039417c86c1051a0ae45cb44538b72114a937c56f0b25046e08d8bbb02322f5291ac9c709562b8201dc03b2469334e1be83dc884330846698ccb018e1084936c5f307e542ee28c90baa4d7042c06a5269a4023abc8d752678c3a185427b52659c9217b2931c53106ad494e0879252a46f00c491b52618c521b64326525f89da187a92ed24709ee0e2c246525b822219ac15f4edd8c523b7292cd0a106fd0cee28e833b001e13da92bc5fb1dfd48f618f8517247949562b085eca4a7042c01252518dae158c3608017248d493e29890bea3ef47dc27b524d8b7e156c360524b828e123a924c65f091d3ed60888fb4a48f198c33384f6a48b16fc73b524380ea0e5a316c52f0c5a13da920c0371ce948fe2bb8579090d48f62bc84f6a47713942d352398dae483291bc06d00491dfe3b8877ea46b148419c523380ce01b473b52318c523bfa2b6c56d0711127625582e3093944be0b0912e953700cc0228a9aa45f184c30c8b74a45b0be431586c0a457188435b827b031a08b27d9c5971f6548962bd85aa96fb01dc5be405180a24892914c5590a9e13da0c8c00d0321489e007801d0131395e72b81a8a44b14f41ad52238c62117290dd21b045148863008242a43f02c40d34e7d802602b40d38e7ca43b180c2ff86c088bf18b4360860308bd486e05681eca43307242f745f78bf217dc360521782ba1bb617086eca42b057405f52138dae3a62908c15d058e1bb2821c6c70946183c32a904309913aee313862509ed1bf6366873f0dfa3aea8cbc599232d483e36b8f370c4a184c32345d38b66174a7bfc15d1efd3d660ae80a90d9a16cc7ac4e9b85423a6a906c6290c89482e2b090c49eff3dfc05f5209854e073a822c62b208908d611a8278a3fb15548fe51378cbe196c3578b410c36186489b8351030d481e3138625240b3cdc2f352038c362d02900c6cb20f947fe1c683d6a3fb15740c351fb8da21a3a8fcc3731c3d47de00e8396a3eb184c5a051f38c521172200c401091d34066808bb5976a06cc0d88c9ca3e314e43604aa3838e0622549ca93154547be0ae908ea3db42340128f33008a08b28f5c173045d005e007801700b947460ae91ba972311245c88442a36f05743764aa395620b145514e598bf6100a51fce5905b20b1451f518fa3a246dc8c751e985b20b9c5584f979f2e0302025c4e70095479e02e8041008e0f52680cd4b1a0232a270ac17701c2039470a4d959ada365420f8c44a3cb16041c851e3896e1a5a8f0c6b10d4a179a8efc6a50d5e19128eec6af0d062d022adc5590a9e061a2a9c5530ab6061a02fc05f16d1476e36b85eca3b300d402e51d78aee3b7a08dc117023630da713c31d1c4d47564ba8a1105ae27fa8dec6cb0d8e2b4288ec4a5092626e267cc50d19f13e4e32f8f9287ef18b41fb40ef8c6a03ba7b4c53d223939766a58d3f06ca350268dcf6919e12ed668781ad19750f161e28bb48a5b17642964d01835e340264fcd1b036606c464f4d1b99ee06b468d4e3d9a9a34fc1d58bd29c4f14d427b4c199c4e30641cf8e3c9cb7396c8de8e5d03ea2f8a8e9c1af1a2147468c791cf885210ac62551cd836e1c6439b4d179c0e345c0d78cdea39732dc6ce81af1a15472628785a6a37326d424c8ac2980f01148dc4be18736301a5e5cbe1035e2f2a8e1d1c31abd471e1d48d68a38b32cc6c681af1a11470e65581af1a05470629b81a29ed71b2c7b585d28f771eec8d74a458faa29128dfc7d5140528de5238295146d46f672d81f71cb946ee7c187bb8f7646aa67dc50919f533e628284ff19f138be28085070a1a38ba8dcc537034946de6d084351885463e6b98d6b085a30e27bbc5471eed14b6296850f0acd35e6303918e9acb46dc6b28d7906c635ba6b2c36706d235928dbcd771ad60d946ce4f859a4a3e12727cd691aea0d946c64d259c9e34940f98cbc9f0b347c6b081f719553da63658f689eef1b347bb8f84a36b41347fd51b389322b72202c0cd080946c6007801d01391076646841d18f146be3668306a35b2f746b58d81196e0e7c827c50d209d46ae36685d29edf1b2c7b751a982c2469e36784d11d5e3df28d2c0d3088d468e0ed906a8ec31d843c75057a0ae12fa8bec10b22f945d68ba919c9eeb129c2674e15848a13cc73343c18afa0f041c84bf5820e3e2a3e8c15f1ee903465fa80d10fa20eb41d48e149eeb021c2548f74a34305d40b8820c9faf1cac7eb519f859e0b444de519d8aea168a66ac497137129a653882d114d1317e62f8daf04ae33528cdc16109a146668bd820ea32f168427b51958f4619e28c9c1cf00a606a221bc6cf086d46461a68f34a31f034c204505fa0be132a8c6c6c71905462e008801f012d462635886a90d21461e007801d012d430e00490c2a05712ac81551858a2e168a6fec49915712fbe5f78dfd073e37c28c1c53506bd46062c68e40a2fb45f4247517f8bfa) (ReplayFast.packedGroup 6 0x1e343c98e991cd2215c0448c0f20ae2fa2841c6c30ac23d0a74ccfb1117a1e0c7df889d03b6084a669c7ed02be3ec445d8f67003e004404c809721063a646698f429b073ec445e88bb003e004418f9073012e3dc446284950706360a841c4951f6222f436186a5099e468c3c69127113941ce18d831f1fd141b67b888c4a0af081483f504d8642118c91888c2868b23141748344a07f076c106502980f644f207fc49501fd3fc6043913c9ecf22ec3f68fb1117a232418d831f07c21b2c7b385891c353f1630d91629f83021c7834fb18b963f023bccfb511890d061a08fb108c61de27e0c31d063e02d41eb4f7b863a0c7c2df83d696c70c741908b629d5f1b3c8408eaf24213dce2df83ce9ee3041c81f4eab86360c7c06888e287a33fc40838901020a229c0a380f707a222fc3fb86cf02c2196475588f5250a238a755c31d063e0f5c2e585bf10e6240c37588e287a305941e84e45a0fe3f0475543d19fe2051c0838901063a0c7c72283d111ea420c4714e4592063fc40a387f7020a229c0838901063a0c7c47183e10dd6391234cc0b50d31391634c88729c7f136c273854f1c5138be2b092389c2f0a847bd4e018b1a3daa6f6c16320d937a60188e1e861f059c36d8299061d33ce6f48cf304ba38026edcf8f2076433a6ecc65f240610226ebd2311d463cba6eac0331c3d374634586850d81373e82b84c09b9b145c6684dcba43a1022643ce171c8a10d46434dc982b612647944dc78596422a6e2c495095212844e84dc38956056c7ce4dc18a7218a485f4dbd894e12845144a818b7e45921a8c31d06a22a043a74dbb8aea15dc3604d2f80d2025a189c4db0625349e2868c568efb467c3be4cf98a2e33a62fd861e99a32ffc27b857b0455333e6ff8ded07522faa666c6810d0a1122663c62b210d328e368864c87f340ec8b983f898bb034c74343f9850608a2075c3f901d61d3a62dce2f19f233a427d8ce698b3184c30c84f698af00bc7e2832c98a304fc07a41e783d6079c2c182be975307c404c4b93838e42725b9c05b13e92dc626084bf08f2111a5a8ce3f09811f2e8be84be8eb715ec3ad41df89da077a04ecc8901391ef610b806b041d1e6e35386b70bd91dce2cf820e8eb71d6c0f4806f04591d662df91828e9f18a422d46f181f64a422b4c0a908c63dcc82692008a93056c24c84ce89b313645a045038da2493226cd22f0c323b8a23fd267241910863698f4286b71f2c65e81ff17c50d2e1bc805c83b31bc40ec41df83be30321a3c52720e500161d580051a5d0cce2c0847f072d0cbe2ac8eba863311fc8f2403d834e1d64024822a800b00f40028edb18b500160028319007a0eb481484fb18b210fc21c8c5d18ae31541b38000800b00f41bc8c52800311342928315082617cc26c800500020d2c3a886df0e9e1e843d2879b0a92184218cc03d074a0c641bc83a5007a0cbc18ccc51189e314c5a883bf0672002400590d306b500f601e8379007a0c64197c36f1b7900f61d2803d00160c6401d83390a3a4a645d48b5117590c666dd840d063210e41978347066600ec210850306f23722281c361018e13641bc8dca89b317cc2928503089a0fc43b987710dc21ef45c944219db60de46e7434784de0cba199c32f0a0636ec18c8439062a00f420683a51996333466380c70be6113403b83f119461dd476d816d0ade13642928cd0865f36ec18c843f1a750c661d683191bb214741994319875a0ccc290826f199d00f601e84dd0ad236ec20683a5075a0ccc21f8439068e370c6e58dc91ba23b6c85c836f0b0a0c6406385030be6373c6de8d27065d0d1e01e833789ba43c2197c44d0a4a0cda01ec3a5075a00f419790f125250cbe01e83ad065e0cce8788dcc865f031c01e8dbb081a0e9421f832f21e20d846e18dcb1ba23b6c1b78397072a373c6de8469076a1494226834724d90cbe85c803d9b76103418d83a5075a138c28e851306660cbc5b98025007a10846e38dd11bb63dc41cb839516a2375423483b51b82375c0638367089a2dc2210c521074a0eb4210826f252e332a210cdbb065e144c28e8521074a0f9c1378cc719920e5c1ca8b5108d20ed42104b739b760cbc289851d0a42136c20683a5075a37145b99299998e09bc6e34b73802a030c1cb839508d249ac1da80eb06ba10841378dd51bae376c6e083670a4a11345b9442199a233346628ccb08420d9c292844d068f0d1c3b94dc588720ff41cb8dc49ee3371c7b88dd8a52f333c7b88cc6a52b147430f52939b9a370c7b88dc8868f1d3c1a34dbb9e360eb483880351b9a4a1c5d64c7198e2095c1348dba98e331c41288c5c9d3718ac74d4fd7894a1f527cbc15d05be02147cb42a385464222381c4af0f9e04842c487031fae083a090c0f905ae0482384c49f0e114a460ad84991dca407c23a525f89ba497a947c12b217a049a4d3c9ad233e269a7ffc4c51ffd4a363008248a517137c2d141338a2e169a07fc3830cb203fc7df92830f0e04cc3b583baa513042c1fe8488a50f10fc28e833c8183418c15f86650c3d02ee05d813301811096213842518951dde3bb878e967f1b2407d849f167d4a1624a838325053d960548f6516a54a0e267901f08ed0c2e36d830aa503096c65f527f95fe031459a527d89b6139c30f516783ce01bc8b34fef831e029c2da87c71f82)))) (q (q (ReplayFast.packedGroup 6 0x2f0214dc29b07110fce707844d1c110a6e08a84f300460c741f9844d0a56309416d825d048a034414d8c6087e704542798023064214ac61482db04ba0914068829b18c90e26231815b081a124418e83210fda018c42b8029073e0ca43a087470e9a1dc43d083890ada134c26b857107e63e743088e030c3623ca1f9c40d089a0fcc0638c6890af0c6c18e83211bde11346f54819863a0c845f3844d17d91f5e23481130fae12fa3f6c31d063e0c846fa844d1bf51f5e18d83210f9f186c223447388ee11cc34f844d076d1e1623188d28ec7194c364867a8e1f0a447e746d9863a0c84665844d198914ae18e832118aa1134627438582961b021b2c36504a2095c6374365846209cc5d78cde84e705a40f884e1002239c20e6c105057505a60b484e1002239d40e6805b02d206f40e3908901a21b646a341cd82d2072c0cac31b063a35920bfcdf706ca381a0b4c169070a05fc3c2827306ca073466c8de504d206520e6c31d039a1d8c64a82691c0d09ce18e8ced1bee09a463f419598ce073464a417f82d20c6c18e8d6502d20e142798023063a32dc6bb850d005e1e140d581c502fe342c387803f0a561c5c0ca827104e60914699478586c21de600c801100b91d8e676836519ed0e1618d8d6a86230c8418d844282d332dc0b4876306220e143bc8e04870b3dc418d8321092a12842218900862305a465b84f306360c7c18882690f9e31dc642850d073a325c59e840d070a315a188c311196d1d8e3c28169196e007c00887cf012e1d8a3e7c26b04d232623c2c16909e60c6c18f878523160fac59e875e8f0b05a400f831b00220c84221809706360c7c3af868d0ec61c2c18f8321135a3ed425f476386360c7c5f7475f98361d7c70883a517f51c2e57180d087d730643b18e1107462fea0b4ccb702d20c46279802318de095c1318db9062237921c2c1ab04d2097400c84e9175e3c8c6338b770c8230bc0d78c9486230a841224169996e0c7c188816904d23212188c32104d2322a0b4ccb702d213cc011831106360c7418f832104ba09a463b8baf18ce31fc2869035048e09143a087491f6a2d5413e86df11d6239c61783eb0a561b8c1c2870a8ef309a46494767838a3cc23afc39d0ebd1d8e1cd83a918151d7e1d58c0a8dd718ac93846d985223a6c44245b78b6a16cc265c86f1f62237a257cd6b073a360224dce9306590fa635786a50c910ec627785a6868b1abc34841d3811202ea068c0d1119a0ec409088c5068a01ec03f81d3119221a43f680230032007c0088b5f092a49ea1d8c34500f6074c46487ed00fe21a42488b5e868b074c46487ed00fe21a41a2849116be1fb406888cd06420fa44628e6507610fa63f683e908d201fc43481d311921fb42488f490f1a3b3477581d101a2233445d84bb0dd6402444e43e981a2233425b83b19176021c40c434583a6232406888cd06360c8409085b7118a16241a28493117e186c22041d38046006400f801124f60344466807f10d21fb405383b1093612440af81d3117a3dec1f483d9028e04fc459904d09961e4c73486d9095e22fc25b8819010e02e236cc31f06424922257c40d21b9074e3f6815f093612441d880d1119a1b4c03f886909e6008c0e9859f0db223147fe838320161d9c3b2889d0f0a1e3433084cf09961a4434d8ebf1032186c83188bf048a18ac25746d981a223342cf807f003e13bc18f83211f6a07bc10941d38fda057c03f8869063e0c8442b80891fba391437a81d30eca22747fe8778893741cc1d8c0d1119a1b4c3f6801f0022025c04c859f076222fc25b86950cc2227406888cd096e0c7c7c988c500fe21a424a900b117a3dec238c147027e04aa1d8c31f01a223347c988c500f601fc43480a702be0ec445e847107d20f64459447180fe21a4053831f01a223347c988c502be126c826905e8763126c7fe83830ece1d943af87850f1a0ec426784cb08221a6c23840d181a21b1c3f6815f099e1e4c734807f1cc621a2068c0d11032124424b906c899b057c89e44af88c21b621f4c31d063e3dca1a2c07f10d216d41d987ec81fb12ac0ad86c708c20fa480f84cc81a303442c488bb095e0c7c19086c702b61fb404387cf099e22743c78fb51d920d12068c15b0d8e22ec25781130cde007c18d8011063e0c843f6809701a2133c25f878f1f6a3b2407e889c86130a6418446d9a296230a2dbc31b063e034445d452982be3d3a1f1c37d07c50ee67348793099d0ece0af8f6a86870c7c190889f1f6a235a03fcae300fd0bbe36c8f3c82430c7c190901c80ff01fc2e08f6681fb021c090407f9ece0064008807f0ac2158c02e407f9ece360c24887ed02be03f446686c7099e1e3c3d18321063e01fc4628fb5113a1b5c17785891e850bbe32a82d10cf903f6190831f00fe23147da889d05de130c6c184910fda057c7d888bd1ece02a417d86d31cca197c25888190d8222fc07c922d0c52220c461846101be3c5c265407f9b0612443f6815f1f6222f445d8f6701521f5c188846907062fa42c4875f07660ebc044807f0106215c2cf88cd09721b1c8428653081a1e343c792850eca1e0c3d180fd07720eec23886790a5216dc2f985090e161d24373834306591d7e3af87630eca1e4c87483ba97d33ec445e88bb0706360c24887ed02be3d9c18d831f19a6304c1ee9083099e) (q (ReplayFast.packedGroup 6 0x11a412282a10c5648b4905864d0b5e1fdc481854121c50c76002831d064211cc2268c8d04ae33d2239cc8104ae33ba234c005063a0c846e9844d1b7d11062798023048e229c797888f01be188c825823308d104860028fc481a3056c23983d108c2001418d831f064211044808fb50242121c45387a107d20a9415080d1211e223a239c3d108c2001423981210c362402239c00509e6138418d83210886187a234c293227e1cb21e8c00506360c841e8844311fd0f461888829094a001418d832108250c46002831b06423dc418883d1120e23fc24984139ca231e420a8e20881f0a5c3ea43d188c2001418883d087131b1c24b800506360c742b0837f0fee0f640af8e4111ea162405490291d550c4600283108687103c63a4005800a2d8c209838908c2118c4698ae301a211a41a182970dd620f2234c49101a21b3c0b084cf0f321cf4897909322e212dc46e400596c6104c1c4800500f6124423188db0fde2d7c7a4886b0f263ec4734907f11a1104e2348b630712001423084131206016c425801f002223bc04b84b715c61f2448a4413800a016c03d8491003e004404b841315c603440b08ee50f321cf478387df0f6a1f9a234c31b063a11a42b0837e88d3007c0028011012e11a425b81251fee034436784911e46182c259807b07b2104c239815d099e44f43cc80a90e7a23f44468291212511ce40287fd0e1e1f9a234c00500f6124400f8011012e04947fb80d108d21fdc0b086cf1cd911a65b1846107110fce654904f1a7d0e263858005092213cc011838908d2091444883f3058a0b6c4549063105111a600282a1198e104c26988288713124448682dd07e6224420983891051104e0928e1687e70a44897438985c63f2a14dc163024e03260a280f4800b032414d84e1002239d45b1838915c6016c06883f3105212dc259800504623c8c305857087e70e24231881b096e233c46e82dd0ad9032606484f30046091414d84e1002239d400f862b1c2a43e2064c29b09c2004473a8b6301922b8c79780d100b60d0c231841286870a4444240c98712103414d84e1002239d457182a701a20b6c18d831d064237746d78ddf1bc60d0c5fe844d019217d43bf83f087132d8c1c483f308c21e121f9c8ff08ca23521c4c29b09c2004402d8e7486870da41b18ba11bf10a6e1c486d907e60a6c23184730cf20d0c345856d1e7645c21a1c2311e5e221425f846904660d0a33cc2311e5e22140b18f3f0466227a239c38908c21b641f9849109c213bc19086790b4615b43e784730e991f3e36c83890a5615b233cc6d9053608c424886790f9e1c2c043815b0d9e44f409a82db0fa11f3e797805b15c61f9c3ef80d1052a10da33cc3890db2118433c87f70fb612dc02d8ae3100a1f7c3e4ceb101a119e614d8231092219e4797805b15c6204440480d1052a1f5233cc38908c21b6424883210cf211ce25b8e6508e519e60af83890db20fcc18d831d0ac20dfc2f183d908c2162414d823109223cf406886cf099e1e343c787990f061e8c39e86cf1e5e016c33c888f0f6a210a33cc163092212cc7918f3f0c1619e448888fd1f7e22c233cc6790caa194c45547678d9a175236cc38905360c6c190846111c61f3c1188f2f11121b6425f816304663cfc45146d9863e0c847da82331145132e05480a709950fce18d831d06421b643b383f3074a1f5c5fc46d9863a0c843e486d9073e30542268c048faf11345f943f386360c7418f832107e51d9e1d5839d0ecd1f2618d831d0642388c2268e0a8ecf0c7418f832118061134604438996c60e222b8c907121a3f3c7978413852222421c4c3891052124457180d105b63f2a1c4c4910ece24342b882dd1f950a6e5b1829b071220a4002c0050ece0c6c1908447082624322b8c2ef01a1104e30584b3120e058c5718e1701a21c3c44840058ece00142b8890c800b2b8c06888e711fe1d9c486849109e6008c270831f064212e40b08fb516f619447ce861f048e0014209476789222b8c0688fcb09e62b8c06886d100460b64162885d1152417483182450c560a8474d87670c990e2614d83890fae1f2441084b711e51f2614d83890ae21f5c410849102c612cc4758f23024e1b1c329860b020a19ec45190470f911f5e23088e28f4311844824389853615b43a684f300460e2412281631c2d11ce18d831d1202118c4698ae301a2058436784730ac20dfc1ec84cf0fee23d437cc79301521be2239c0d10d9e05844818ee50f1a1e4c3b287831cd21ebc3d087d711ea3e4423947d781a205844818ee50f2639a47d888731cc61fda3d0c38311ea3ec443987f7212a0e947dc474d86360c8423088250ae21f3c41746d9863a0c7c1908e3b089a38ca2b8cae305ba03422b6c7ed10320e7c42b452b85b61c2a209c31b0642305c5fc841318010e2629582690db10a6e5b183210536134c2b687ed1032215c1cf88e307121044636456d82260c7c190846115c60344164856d114d134e0898491063e0c8447f8ae301a2134c16488a90adb3ed425d44d395c60344367838909a6241c07d8dc889a7056c18f83211f6a22a407c8f2887130c6c1908415085637ba14dcb6309220c7c19087d70536241c7da84b11152243432a82b10d8e0b5c39587c91e46182c33d429b8fae0c74190829b10320e242268bc704d22efa1c4cbc904d2) (ReplayFast.packedGroup 6 0x131c31d8edf0ac2153c2ac835d079e160492891f6863735fc6c5839b1ad103f60a691f3078e0a849188e9f0dae16fc2f6864117422eb200bc14d002e47cc1e384c70b7e1b5c0a99231243a18a4152828f014203f418d87f1116e0cd63678f7e8637001436b84c702a616fc36085ed245215dc2f540fd815e005c74b85bf029a131c0a991f3078e03f41e586290636373c7f4431b982637447f440fd8dae3b6c2f640178b7e02cc15384c706360d941ec83c307d60cd407e8017097e017401a80311fd1005e00286d7054e193c3138625002e481207ec33507d60d941e383d9063616fc05a82a101660a9c0d08147098e10dc00286d71ff20a9415382a1051e005c02e800d048a0afc78586af0cd211bc29f864524ce03f2237c9b108d30b744e74437866a0fac1b283d9063616fc05984c7000a1b5c15282a7051e005c02e800d006a10dc903864e886f12fc5c880fd138e26fc4d884651fd903f607e87d51fae48d219ac3eb06ca0f6418d85bf0dae02d405981530142131c19a86c1000a18e43128627054a0a9c150828f002e017400680350062102c22384bb08de3cdc1d88468866b0a842df83eb06ca0f1c1ec80b501660a9c0d086af0a7e0cd400282a702a6131c00b84d8866b131c0a982a10b7e0fac1b283c7063602d405982a703420cd477b843681fb2ae455e89b1156a03f455b4437800a1abc29f86d70bce36ec27b85f70c890fae1b285bf0dae0a9415382a1051e02d405980af02a6053409f84c70bc218ec76f864117420fac21b848924421e2c3a991671cb6290c6da8d62891300143328669245110de14782a506ca18ec5d083eb028e05d40bb82bb06690fae00285e102a6131c2818175230e396c8bb8859101610dc42a43b182363cb21b2c31b0b7e02cc0578153098e0d3c76f85610a9e0d741e78581072d0d3e2df91da8637001418d83650762138435786670cc648a427482a10cd602d405781ef0ca216fc36b80b3054e0684152828f014219141f584c124ce187429f8ea1069e0f1c2f2858908d2130424887d50efa13bc2448a8313f22a242318d1689df370c55e44899a2a12240c784ee8913250c7ed8a7087d70a3c0578b9307d63a5c10a43eb800a051c24485bf016a02cc0d080af01423ecc67c853f251210f41a783c7004a00c423484f307d6333c25489ad179a4754534818f1506118c54444f389e626b48cf8a9489e72fac6ff811718d513be5088fdb125513a62df86d70bce45042d544e1800a0c6c1b283b10b7e1b5c15080b3054a0a3c0578153028e131c246848f1dbe1b042488e9f243a189c3e584c1004a10e402c8dc1006611bc7d98d65148a47a4265ccab1a5a095c61b446f8dae179a234c9a708de057c23480be88df247448b89211d62246a234c6f71cd21c9439c82ff12ea266c4db80d113410ec600285bf0dae0a9c0598153028e131c32f848d091e3b7c36084b1243a189c3148f371e12179400683d900b90d9618d8147004213d41b28389066a197c246848f09623c221c4c17702ea19ac1614335854a0a8419a87d9102e204c416880f23de209a1b2c00f054e053476e8e1f23e50cd61528365016602bc19a436582b2055c3f54335a30e0a947e382a106ca0cd40438bd486cb1f943f588030fd2423c3fc431b8b7e1b5c0a984c707860c6c76f85ec866b0084007927b11ca2284478908f110d0c7e0ad84a91fe10c6e1e1838b0cc6197c00285bf0dae39fc73085ed0b5648a4139d1872341074e24784890cbe13020b4c2dd05b6275203fcbd91ace0eac6c240118d9a4392002c005002205a2011c509065900460f8802309c200442e783b0804700141398cb71b3e08046ad401f82be3f8200cc6d71e85004600f84f3004609140028365003200441538db28033074c00c801f09d2069c3bc831b112e006400f84e9034e074c3bc800506360c7c2a08b6312160d9400890390e4e1c8c38d8733036e063c43d87b500fd0c7e002827323950c6e00282730ac2472a0e9c01f106e1f7c008800516c621140b4836520721ca441f86fb03a50c4636b90c6832b1b3c19a401f854200440028d4680230014188838900220c6c4008563032a11ba008c005003e00440b48099063e02245ee431f8e16057400284cb1dda420218dc469000a1c2c23790810f2639a40ae91a70b9e0d84270801f09de0c6c008831f07ca02642d38c1310b616dc2658f6f040a02f2234c5cf08d21fca237c38900b61c2c3f7815d000a1b3c268846f0f2623447348fb10e7e21aa1c4c019002201741c48561051e001400c84e1003e13bc18d84e900220c7c0b482732416192c0f8862b034e026464f883f0ebe45541f54389800a05a429587df1096057c365838908de20cc7d888408a5700141398cb7036636741be8d8888df02a423744d39cd61cfa23dc62b051511ce044907e866b0cd48cd4469800a138400f84ef06360c7c0b481f10b4e405c3af408f89fe023c2928f4c888316fc2f343d19a3a32a40fb8d4c8713057c23d432182be3bb218ec5b91f750c460f88168824346543c7400596c60012068c29322b500161e884610622001418d832101a2110c41240d18a56001418d83210886034424c812102b60f44231846111a61e841c489032302238a090c12107a2118423188d300b6210c368800516ca13cc01184e1002239d42208661063a))) (q (q (ReplayFast.packedGroup 6 0x158c2d1415982b22b8c176885510c220c442986c9059605847be873b0e66037c179817702e605d46818d1f1a5a063c10e821b055a2144848813905e318848af42ed82b20bb417883410712129c16288ae871323c416588a086830bc40b88175041a1b3c0b080df00f60d0416590210fd10d0606f902110050bc657182f085db2b8c17682f191960bc425388b685e32b8c46586c702e205d410680df00f61fac05384cc85db0bb48d0807b0d9e037c7d6880285db0bb47e582f10922125c2538ff311d10bc6253881c85db2b8c0ac81131f8e0bb441881731a06037c0b9818f1d362142176c11304e505660ac884d05da22640bb81750576041441680df031e2b8c465817305b6340a0acc17702ea0aec0828ae302b20bc416e881685e32b8c0bb8175057604140ac817105c6140c42a415995c6037c0ac84f3031e0d04418415982ee05d415d8105057a1944176838902e222044288893101e056424f82f0868305dc0ba82bb020a0e2441d8847100e1b240ac847485e32cfc13b8fd085db05dc0b98175057a0aec357913484ef162403d82148403204c04287e883f707ec42982e5102507ee16682cf101507de14b82c51071047607391f281ff1b2c2d98f5720fd037e06f811d0ada1b141f040df89c2047406f856d02ee05cc0ba908d1d5a089c3ee86b70b5e1aa435887ff0142051c82982c31f4a1fa4365817102ea1fac0b080ff0fc20b1c6908cb303ee46ea07fc7eb02c21fa43f280ff05e205dc0b981751b6e34ac13b8d1481ff1fac3f487f502e205d433182cb2342083c40182390fe23e4c07f87fa81bf138408e817702e605d484682270d6e1ac40a390530586037c41c82011069037e08e80df211a1adc82986a903f63e9444041fb823a42340b9817501be07ec0bb86b1044e051c161889b040308cc69841fba25a423206fc15f09c204742b6817302ea07ec06f82011efa2e0c84682270d6e16bc05090530d46222a100c1fb02ee05d469882ab1a41037e15486cf05fa15b40b8817504021b1442480df05960b242dc891310564684107908d047223b42d78f9301fe243a06fc0a902be15b40b98175211a089c35b85af0d62051c0a69053112a037c14790cb00b6444c8f988d90682242206fc6cf05da0c04897873b09221db41de83bb067e0e0422e848d1212243c31180df08d907ee08e81fb02ee05cc0ba908d1d5a089c3589161115908062b6817302ea3ab447c41fb82be15b40bb81fb1f963df45c188a5071223dc24c84971046418c47d41fb8ada05c40ba85b7114a07ec42991a1041e01ec2c48ef283f705c40ba86d91de607ec1008ca48db305c40ba81f903fe3292351c2f102ee05cc0ba86cd02ba34c46908d0904ef0ab413ac2af04ea09dc35146c582e605d475644e1823a05cc0ba8ead09c10a36310828c8cff1b2490b44e195c6047484686b720a605d40b98227014213843ff88c7112a1b3c14a8f7e89c31b2c0b88173238a15040bb811d211a1ac40ba8227028e0b0c35b9053014216bc2b68cb31a12175488981ad0f6640342708f7f0e4a230444d916b110119f60548f7e89c304742b687f509c21faa33cccc919ae093c61346638fd61fa416487d88c9f12ac7e546098a8e00422f2c5e510160b2442945e5858e0b7c40945b990be231c16388ac8b6f05dc0ba82bb057a051c35891ea8adb02d42e591ea823f0dcc22e411d90da04745718867023e3f2c24884a9092a20345fa88768a1305848dd44ef82e205d4833411d823a213c57182d910cd047e913811d95c6219c0b88175023e20340ac811d10fa1b24171820d08ea01ec43b886d07121c0c432411d8a56047223ac17102ea083c106858900f61c2208fc11f0922047443684a7092a21f443b86d30b3e197c34a41cd8ac23b9a08fc1cd10ca0474571886702e205d43f1815d0d9e133c3c787a3041e16242cf8dc710f904762b685b715c6219c43e8509101a056417185b90e761ccc383872b023e21dc1c488650562047412d84ee823f2b8c43381590b721cd43d1873b0e621c1c39b87250bca0b8c0b980fb093e194c2fa811f08ea096c1f38e9b2462218c81c8874823b2b8c43382e302b203e408e807b2341142628485e595c6219c0b982911d36218a284c87d10f22b8c43385090c12424a284c509039a219432a8ae310ce0b2c36687350f46179433e45b790f215b42db460982ba1f8a2fac49f0ec516de571886710fa0b7430581610b6e20340e688650caa16e439a87a30d8a1796253886c8b732b8c43382dd02ee05cc3df828f05220a1c43141cd82ee05d40e645b795c6219c43e82dd095619fc436457189523f2a2b6c8790ada2b8c43386cd0fc646dc39d86fb02e205d4106807b017515b6571886702ee05d479282c510c914ae0b881750ee514262c6886c8a07461c10644f382e6340a277c17702e231c4670438982220e22269c4d3210113a629981c51e2913860b085b3002113662ed85e30bed11be65b8415196910de2938501035e15321f5c50d09fe32ea07ec02d01f90f2e621842518890d96313853e81fb1b941964017800a0a9c05980af02a605340a384c70dae16fc00b80fd09ce137c27a8625243a17dc3008609030e491c06a802508e212e402c91d9088d03f600b80b301fa0d941ec82a7027e051c02e8031024d0d962df86d70bda00142df80b302a6) (ReplayFast.packedGroup 6 0x3160628b0f15fe096458340c5818a2de412b8b3487270cdc2618391872212948d943919396124c4e3437789da137c2d34337898e0cdc1c8837707260f8c5cf439387220cdc26383a307360e4c1ed87e109e10e4e1cd83771db60df45c6437787220cdc5ab839b06ee40cc5c64377866e0ddc1c990f517310e4e26383a086ef0ddc1c88b57066e131c1c983a186f20f6a1c9c3a30d561ae457c91071e720d842068ba70c8a017c58190f7174a11ac063844d07de3a721bbc3770723130c26390d507260e421bbc337206613c219bc377066e131c261839116ad0dde26384c3066e0e441d183a107360ddc3f187e50bc21f7476c8b948fcb1af435585eb0fc31f845c647e386ee0e6c1d186bd0d56179c26387e107ba2e323f0c4c7220e0f7457c437786ee0e6c1bc8b4e86ef0e6c35e86ab0fc22e3219bc6bd0d560ddc19b87e307460e6c5c68af90fc2441a3f1c3770af20cdc5cf47e186f617b219bc3770af20cdc5ab47df80122cc219bc33707362d3a1bbc6ab07261f7427883770fbe2e8c1cd8b948fbf0e9c1d08b8a89e32eac1d08b9e86ef137427884ed06ee17d23eec7dd15fa0e8c5d147dd875a0e8457b439389ba139426184c721de3b541c980131dc21f742488143029604a43ef8bb7161a2ec457e8b9b089a045c4eb47df875a43c457c47dd8fba2e541d68af48fbb0e9c1d48afc8fb7189c31286b709e618123ecc2a10c563a6c32685331f3d1f5e25387d48f9f1b4c81347c982de2e1c0d78b1c88a3188c22847c380e603cc88f47bf87b249523d9c3ad1ae11e862538fca8f3f18a432447858d9a3dfa3bfc0a70a511df60af80a71f011de66258c3304b2307a3b9c5110c3d1da62ae855506811d8e3658f868ebf021c761474d810a3eaa0f5c0770b0a07aa37ac105025502f605e869d200a1bd2398c0b300491cb62598ff28e4f421c901861b1dbe127c5a2472381f6056c941471b80d62cba38ac03901310d2638a83488e1f1adc35486468e17129c70047098a6a47c2002c00519a11c1e0028dcc8e07001462c46e9800a465a372c0051c7d1b660029040865f001419741df800a077a23fc00508fd1b160028aa68d470014933433b800a0cea331c005246d18b6002925c8c4300149234603800a18b22fac0051c51179600292528b73001472345b7800a49922d6c00523d9040e00281028aa700142a9456d800a47f22adc005226d14ae002855a8a1b00149074509800a3aea281c005245d13de002922889e700147d944ef800a4042270c00516e9127e0028bb883bb00140ee4475800a2ffa236c0050ed1114e0028f36880700147244401800a30321dec0050f850e260028ee2825f00140974187800a061a1c2c0051ccd0d2e00285ac804b00140124341800a13da18ec0051d06160c9334309a502329a0e6c6d703990bce30784a30cf50bc631490c485db05241c2415982b6056206dc4df01b50abe0ae8306855b0b8c2fa429f8b6a1d9a146c16706110a1e01a834a846b058493440dd81ba08d213bc0a9242909d6231845284e71b3c8cd421d8c06100a10dc50d19f508060ae91ae8217042c20041fb8c4a47d20fbc6cf237905c6002821901be3cca0acc6c72055036e2739148812b118c18e401d858a467a007c0df02ea00740fb9003012a007400780db244e059442a8fcb092204b206dc1590a56025600781591dd205c40ba80db041e1624106801d01be05cc68f8d03043a02543ff85090fd502560af8173003a340c0ba8d1f068201ec04a86cb0d9e231a04ac0df043607dc157821d055a0074179827503f6231c04a889483f73f8406f40db803a0d040fd81f701be0bcc0bb817302ea1f8442f8855014e16d40ae86cd1f06347c6818733055a0abc37482750f3e036c146885083f707dc00e80df02ea400a0fbc17702ea056479281f710a6007491384ee83ef05c40ba820f02ee05d40ac8f25001e1fa400e80df0b12167c4568ee90b6a474444d401d84020b140fd820103ee007416688548443057437a8e691d9a1ce43e3869d060d0806100817702ea056479281f71136007416c885283e72f3c0f98bc2840307dc0b2800e83ef003c0ac8ee903ed07ee0ac8ee9001d07de0fd82c503ee07ec0bb817502b23c9406f87e9115a05742da82d910a609dc8d78291050d07de0fd817702ea056479280df04021fa4456815d0b6a0b640fb885304ee46ba100c2c503f705dc0ba81591e4a037c0b8889b0fd6231c16688552342083c03d8589003f1b2c00f41399efa3b3c110400f84e6003a00ec52b02b1003e007817702ea056479280df02e60074429880b01f2056c09c83411a060abc10e821b0466214404a8fd910a904e60bb817502b23c940fd409581be0bcc0bb81730d9e3df439d873302720bc43cf401d82ee05d40ac8f2503f646c4277400f82b23f64007817702ea0564792827310aa179468f400f853e07c40bb817502b23c9400e800f012a08045e7429f83e205dc0ba81591e4a00740078095053e1f640fd817517a2022440e429f85a613ba0acc15903e205c40ba8a591f090a1e143887e84ef1ce43d7873b0df6037c0b88175235609dc7dc415982b20a9c0ac90cb0a820a7c17680df0fc21bf42b1885e853f0a7c0ac42ed82b22b8c42a829f854e05d40b882ed041d0a1e0bb8173053e0a1a1a0c1771a590bb627184f12196)) (q (ReplayFast.packedGroup 6 0x98c6a143639aea35a41b18d88914732cc68481ad1a85228617b8154913f003c3818690913b033422343958b0607a210fca051436087c4f94185830a060c26e800b07290b4e16989a68c5f39f40f442eb83e228f454a82d515790b4e16f82eb05a62a7a1adc19b06b507fe61b826f1ac507e616c82e505ce26f20f9d06703e607fc0fc8ca086b716542cd81870c5d080e1ad8cab17aa080c6b0489b8e06445244cc6d30b3616da44bc02d183d22563ea8ab48ed3053462841c3829a070c116466980620172332c6690cca1da2430c2c30cca2182449c06d07ad22462fb87e9088d223e3fc85a6911b1adc35486489117317474648898a62488a2d6c2f7098613142d648878a1219120d4c1cf008a06a2442c4ab19a906a60e790c50d7606a2441c7f90b4922063fc866c90ff147c325487d8da6179a43dc509062121e628b84d90c3d21de2dd86a322b11f963f48f088e231c4409f914309ca1f92317c62f0985012602481a68013004c0044875a0760f82439c6d10d8121be35581a690db10c420b4435882e10d4716486b8aee16b63328340801300242d648699ffe18c41a0431f826a0c7a433c4ed03d921962e0821901be0bec2cd884290c73ea416188618cd20d02319c0cd1e1118be319862f0681217e31085e50919171610c80df0b92171442ec6a32229216e2c084c290b318e431f84c290af00c438d48558af60d02356c6ad0d7e179a429c8531be60d9c6f5485386c60da46fc46478a12191a428c05b1d891fce88d86048e1f1fe43f985aa8c03058c2dc45ef8e1e1812142c18d02de180414287f90681074e0e984ba837f06fc2f7484f870a0552426c6d10d2116b600a85ac909704940918154909310ac07e484782c639ca416c59b0da61364340882c908b08fc1a048438a120e22420c6870bed20fe1eb83e0907b07047cf483b81e603c43f5483981e603c40aa483784de2fc241ad0650f8701bc3e148338dae446c2f641a98ac61b5c78086eb0d5606a2418c7eb013120be36b86610b36142426184c70b7a1432416c6ab068120ae862864b0a2e1422414c5170b55209e0818154903719c433b8d628613206c184447b8a3a10f467440e9a1da090c074847a904b098c1338cbe863b0c743514823870a1bfa410c1030255121e3108486903709bc63848198582090a40bd0751a99126e351849a83eb2f6c65981f51a41204e30082448907120c1764811a39a0c1a244c2f70912130a407ccb71886095c699480d9d463e2486d480984d209ac6254805900a098c1268c52900b318c12b8db0900704340848024900316fc8ab47ffa36a4142110c295031e08823fec2f901ca05523ecc2a10c561b4465186490aaa15742b28703071217143ec46678716199c92583d68e13039c07a442f81a6181c5b5441d89fa39ba20cc2910601105e20e8417192210bc63a4417882e106463e441d883a326a02fc05f0e111f0e02f87c28e4f017c39344d980be13623fdc05f24411fe602f8dba8fef017c6e547f580be37b23f9c05f1ba11fc602f928c8fdf017c5cb440580be101222fc05f08bd1fb602f8b8e8fd7017c8b747e980be48722fbc05f0bed1f9602f8e568f9b017c7b6478980be475a360c05f24591af602f8f128c03017c30040cd80be033235cc05f1ff1010e02f80428d67017c3e646ab80be3c422c5c05f1c5513c602f8ede8713017c1c444d780be3a0a263c05f1d11131602f8ea48987017c360415580be055224dc5090c910c7602f857f06390f6e4ec83da87df01140e28f9a8743139c26f85668287081c77e40c5887e42b202fc05f169609a4581405f87de135c59684f100be03145958b6902862d941d0843f16420da427f8b03005a105419687410dbe0cdc59184c7098a162a1d0c3ef09ae130c58c85fd09e22c0c062805f02862d9459e83a116562cb420a84c5098e126c2c5d0cf06e62ca224dcb2b16462ccc5908363066e1414016849a89e3135c320910a89af0fbc26b8b35171209a458740c582862d941f3858b018909c6138824287df135c1f7910a89af2c0c1368b4a8987130c1298b028987442c5848257162a2c2412d83ef97262db21d0c14316710e4e26b8e8e866f113474e40c58986131406290db07422c2a12cc01b0815052e4d284991521050e24886b30d56130c263825902861a5434990d10b3e052c1c990df0fd20f845cf8b8d1e1a2e920a5c4910d72050e19b84910286052c261812b07b50f8e1188f2e873337f44d842598922052c12c87eb0fca096424886b907dd09661f187890d7a130c19b846b0726124426387ed04b21fbc59087f109e22cac86a83991daa105c5998b1115e207f452947f1898a130c7fa8e5924fd1fbe0a1814b1dfa04a212cc393066e124435986ab098643ac78d87e9164a1a3c86f8b2b04b22bfa3f6c7ed092629540bd8a1e8fdb294c0bd8a1c8fd71e2435e83e28fd3050c0a58f3902511af602d86bd0d56131c1ee8fa316fd1f967c587e50fcf00c4598805c8fcb12440a58f8b09860f8c35e86ab098a06445c88edb06f217b23f1cab9092e2af23f0ca23092e287a3eec01300b91e26147910a8d731acc3c444f189862cac5908f0d164911ae23584a309262b92235cae1092e2b721f7c33709860f6e1ed89cf092e272a1f1d03316b50f6e24c84ab15c90e865d9826f16550966235841b15b9) (ReplayFast.packedGroup 6 0x123e310848e888311041ee4af58cb21262578c1870d212b967d78a0a8fcb00343f24add89ca2d22553cbd307523522059d26306ba004c05992771ced174e31385d28fd70f0c0aa46478fd6191c4ef49c3938625dc042892e9127358c6b086711ab9019e033889282b3245c49d815912510fe603b83f893f701c40aa486990821a0402f88fe8fd70b9c16c8a1085d70bac88746038fd6025a22dc8890682180c22d44af895e367a319c0371e95022e319808b0112247a319c9c7010a258a22ac4550c65013e028804e88bf039c434845f0d6e495c71346bd93f60a445044539877241fa1abc0b31f350a2e35e8340809f03bc1ab804f0a720a2a4e1c08b0112245a117c5cb045d174e314835c845f02d4117403d8a6600f22bfc57f0b06135a22cc5d31d7a2d4a135c26b1bc1115e24b90850a521e3409a87831ea90e2631e8637071217dc3b9404d9d0e38e422b84590a760132076d27303423da40d180ed244526be06782c091df032c123416982d223ba209c9c315620ba44d743439ca2104c21383428cdb18fc2fb866c922b13b448a49c385ba0b6c4e14a5995a2125c566486d9b6e095c635472390da1c8c52c4a558faa2922336c66d10b114d637485351199275e2cc89d688d311a455e82e9136111a616d8468945328a43d08a088e470ea45f04145828a1c8a23ec44908fa111a474c5e5091d218e0848862886b295460f40cb819623a220dcc371ac6096c6964417886a105c219841a952318ac32248dd92961a8a241c48311b92a268bf85fd1143033c06588a1048520964128ca9186a09bc6a7447d88fa102a4dbc57d072d065e13489b6807f00fc0cb4151995e32d40a88ca6832f149c0cb47b395122f5c3d98d6c95132a241d383a917c52a266d283ab17bd26de12b8d2c80ff26dc03f48c39956349c6a845378a6e233243fc42b0822310242dc0331e9621fc75046d58daa230a2bec57d10b524860f889208f2f45cc3cb4a83806a4a1a534cc3b1afa09b46a9488f911e00b40148bba94b32fdc1d18e0c904b209460f8265189529561368cbe8e9b1d3465d4a45a4be461251ec9d9196528ee1378c3e943706bc689486f8d8221ba4f9c3691b1907fe0ff8caa93b330fc1378d909297160c2bf88588ef306bc616825719fd1d36623826f1b550be617c862b0ff11a1e31f874c86130c243bc45d78b521b44343864488bf175c22f46938da21a4a1fcc3f9129526de4db900117c51ba60fd86e88f2f1e5c26149d78b4223324dbc39d136d272e7848d98936f0e945eb49a59ad62f741d58d9e8f3b0ad43ce824893433d84781869892fb139426e856692f7474c65e494b96fa496c86c492183d6396a466c6d1119911be2378c1e884b10941e5842d1b4d246e6868da3035e32e23c4c7892391245626f85a4921f243c6b7491389c20f52488c4750459223e5eb802718711a1e28b8687111d243e68281af195924361d881f31319242e26d923a921346142bd820c920f13b494548b7881a22da3ecc4ff22020cb23a6c6390ff21a8a391c13d024d122636b8488895b0be43ec42df85be1d3224cc4990e45035e25680d685e71b1c17941fd8cb607f2002c00f00091c1e007870680030d9c00045b9801e16e2460c2d922a507e60fc88c090cb165443248778b7a21da388c2230e211b6684686d883bf13740ef455b8ada156a06dc4ed01b510060078400920b056c75c46678b86199a481c02f1ea124061b78f5a86eb0dd492748ff8b36165400783408d570634355435186a247ca0fec6af1bb1030608280c0800313f400041d983fa0762168c2d120851e262ba878889df05dc277439f9ad235fc1cf8bda908b042442248fd82c63c8441148fb9ac209a462448f9988632dc1378da091ef111c22484b3081523d66b98cad04de30e23eec00b0fb91d8655e84ab13610ebe1d78761099d23ce3a0832c90db38dc608839f1c31106e20d886d1c4923c65ed8d690756363a477cac705d226d2476c4c1097e11f4223445b8fd2116a2f7c5630b3e17ba475c7db218921160078845058122ce459815491d3033c0aa48e78dae1922472cd030362357a35dc0e7201a1aec22f48e39742085a422c1e3108a0afa00ec01d1295226e007852b0c823c7a372c6d30dca179c2dd889a886b38b421a8f2b082d236e83788da91bf26b48ea48dd819a1fda46dd235094612944e748d9894e12a44de41218d8e048426748d7894e1284563482da2260472356c6291945191e16e89ec88a7166c3698453030e3ffa286c5630a1a432c2f7864711a917be86586d30d5a17ba286c6d30bda14342f445ef952e1b942f786b30e05191e0c6816f0da6166c2ca882d0c8d14362de800f0a19235681181ce86b71b4c0c6816f02e60d6a434c8690985234e29584f091a31b5c37248c19182453c526415985ae0562467c5c12381233628488870d02130a465cc1f035e30b2440c107110123262b0879b2415231e16b8a3a918b0b2459b48c38cbe130a440c14905da041444048c185ba0b6c4cc48bf831a068c355c16f0d5522f688e91b891771254254897c916f101c6cc42bd8582042440982bc821700945ce810a9167179492148b1a3522ad21c8cdc5072122be4578977094225ea457c4a522d1117e22f9223068118c6318853e915b170460348ab97962f0a454c5090911229e6598c3f114b))))) (q (q (q (ReplayFast.packedGroup 6 0x63405c8161026102e609087d501720d42098c15f12a6251c4ae895912ae254483d86c7026102e605c8a8b1596446437b4351929225744b3896f12da259483d86cf02630e0c0988728819b218c0668b170dae165c0078517025e427402c80f1067a2c1426c85f70b7e0d42066c59710c6145c00788e500b2015407980f10dae1a8c30a8877054216dc1ec837906e622a41b28587212e180c27e820d10f6033422148e59726218a468c4a70952260243dc4bf087649ac47481dd0d5e1ad484b887a9153397c5944601801e016402a860090f7130c29f862090c7003c431887b0aca435c43d837b02a6209243dc0390c95218e2ce859710f5042e25c84c10122042a41ac83508d5215624a89b8906b12542538aec8f3b156441a45ef80e61e72286c5ef0a19210e00789108043008443142cd859a290a36ac2f50da91bb636486ec8e23051c388452d89d6234227ac17510a90d26296884281d317f4074410b89ea042a0d4c56303510c5618a8348906b1b5c45442859fa620d20bbc1770509023e18a808e913f239469e48998da2227a435c8990bd120be17b882e9043015441042e790d641aa166c2d9059a0b9c54f494d848a26bc12148fd9312265c11a89188493064404d9009049122ce00783731165102e184844708922bf48d284b12322102a137c26f1a25033e1228243019e3c12476caf913f649da461c0f100b220c245bce1310a70164135c055004909861358cf304c2099466e484580b223f241ec4a91f8109ae679826b19ad20360af8f5e886721ac160439188660e423e4c087133513f61228243163640fa247c245108a090a219c4251896097c6b1442584c2099c61b43919a7a353c1368c3486db032c12040398866054c28c85a30af61f240a985190866168c2bd8577233a42ec212800f091e3ce41058039088a0db45d68e9f101a3a8c06986c11e6a0d4c1c8436d80720c6c1b68147027e04ac58d442582a6146421985a30af615dc4838313217613f441e8f39041600e421c842520d62eb441fc2a1048520f60a985190866168c2bd848f95460832219c153001e166436885191db6221a212c00f2186123c25f41df8b460c4c48381df243e00121e5c425079636842198d9a86370c6c1f24819822a2f923e4c03b220e083227ed0f302a50e466f3802484df30b41378c9c812f083404b8b1b1bce091a1b6c00f06da25341f0431b86da20fa0a9c1530c82054c18d8ba107210c6e0a98ba102df0df451e415382de0bd418d8b2313ae054c86b839187ca28f20b7c16f02a60c6c0078b1507ca2d620bfc85302fe37c20b7c9d702a61f7486b80f302de0c6c1478313120e13f41c88d6506121f241068031012e2c1402e87cd002a041412347c983a208242bd81ef13e23cfc20991c28a17470c46144fd808a2ddc1844391a0760f7c51e421b8a16086c67584fd19cd054e0a986a91e760e422e6c00f004a1f0c0b8439182a615d435f86b10d6e003c0b7831b051e0c4c48391850b9a1f248ba883d01e203cc02a8059201a11241bf8eb3079244cc0aa81031a5e0e422e6c31b02a615d48c28313001e05bc07880f300aa01641bf88190f92173240cc6bf0792055408188ec8f9305bc1bf805900aa03cc078800f1165033684c81a1044603340ee415382de0dfc18d8907001e1f240a991df13ae435c079805500b20a842dc8103041220641844153920e0c4c007923d162e1a1c0a9883e8f930c6c4838313001e0d840b781f113ae435c02a811d054a0a840d388b7162e1a1c20689a70f922c1a45bc3091d3e22dc223816923862c92374c2f70481123e2f2848e82df0c6c0f88b2d054e435c5938535001e2c54374816f16ce06bc5894b27a1ae28f24f9cc471b56096c69b46e9801e2c545228b4d081a349c5934537969a2d841b48b6686370c6c1b083e50a6b36244f98d6886372cac29a85a103e2003c15385370dd21f7487f83650b8e0f945ce91c506362c3a595c00f0a6a16840fd853706fe1ba41b284e107c110162158c3e872312ec20283911b2a2caa18dc31b073e1a341058a3c93af071c0e092088a6b16642d0800f13ae1afc29a49d7965e0f9400789d6965f16642d0837303f6003c71389d796b2275a596c37307c9012e8648f610096014426d912096573fa444a486d90da09a41288c52844f1a7c7b5417182e2089a594c2830419227644e88f6964b35446b188c30852356a591d27516292c867b08b7d0d3127c65018a17125a41844f84b1d81222c660498024832f094c0cb8ca6962b0c4c3438a448a6f06340b785990b4214dc374476191b21d82588c2c514d5100654c82cf1369012e7b080510802012c1134b0f9966413c6b44b0d896e04b2585cd8b238e2f6a584c147027e049a514ca29143926b60b8822a857309fc14082b905da05524d3c2f505ee00764d389ad003925361eb8731815e1cc23f8c9b1059e2a521aac4e106a918c606587f085af0b5c48b435586aa18c23f5c4810fd50b264aa891f05922532583cb4d1a4e2c7215cc155057223ba285c21b0a1614047184b03802a2dda552cae1156a0b2c55249299af2401c75142d792760b5c4944aff810e02ea57ec4471d3e0c2257cc57924852286450824491670bec1f086990af20f0c4594af780be0d021a8c37f0ff2191428b83510a6a49f48ae4441888217a2417c595105d) (q (ReplayFast.packedGroup 6 0x2622188c3bb04e61e343c18310877726141dd8971052606541d143bb874a265c7db8989032a0a3c28643a59232057c67887990e7a1e343c185cf074a26145718989052223f21d2c6cb06222b8c48c898903f246da188c62b1e5e0a8404a8873210e198432f8991130e26546bc84931e4e48c44c940ff9cc6260a04ac0ff1316202c48c815f062212441d289970b7e16ec2e085bd131e260c1dd89990e9a1b1c4c8809510ba264c1fb84f6877716f42dd86b10d521c0c8fd859b0bb2221a1d2c91902be03fc4c586a90b5e1adc1dd83a5210e26442328d1b08a3150432643bb9232057c07f898b0b5e0a3c15282a7131218244b843a58b5e24640af83a48623246407f898b0b5e0c444cb90e30a82151c858897086230c4436783a395c62622188c9190b7e263c05485c11306057c07f898b0b5e1adc04a8c832246264a07fc6b7101603fc4cb85bb0b7a21dc905831113220a3c15287030e9a1f544c440ff8b9e265c1dd83a31322114407f898e88a31adc7ea84508777265c35886a90b5e1adc8a389190c9a25c414782a5091a26244c8815d0faa1eec248874d0b121a521d1c9190a8216bc35b815f1a3611844c98fd52226403207fd14712e2246405489970d9616bc23f848d0a82175407f87b90eda0eec1d1898c891b451c35486b7240617143268645054a0a8481281f92382470a23fc91902be16bc77290e31dde15042e2898288a3264c2df85cb0b8e170c48c89970d96260c40580a702be451c4b88eef15c613444c484611da226444c286a3054222321d2c9990e162632099c57902650d461b8903085af15b4426427580521b747f541598b42159c29786d109861a0432440f78bba135a055c0f7126a003c36b852d0bce3d0c2d785bf0b762494498847f015624cc372835112760474571833f125605848c640f78896478400786d70bce3d0c2df89251262056449d80f70d8e09d44968877125e24cc6de846109921e443c6877b0eca3fec7fe8381126e2dec1f3840708a23cbc49342758b7e24c413a8095124e0584187892a81ef03dc0acc00f0dc903de48b86d70bce16fc4988f43124a4784007893b02b61b1c82880950ffe1e3c49683811d9221dc497893309820e0c2308937091a3e2407b815905ae0e9483c48a981ce116a44ec6770b250056006801500b922162cf8152816f010405b483795ca27e2289cbbd106e2f1219cc513067121ee28c8152867b10e419e481ba35226221a5c44910960d2c44e46758cea206c6d648679b4a19cc6d34863918e2932039c073129607b242acb93213d21163b9868309ad204e3258ca324f9017e02f835c890b124452a41b19a8636340d88d0885db0f5c03a848505d9201614b8293150d0fb64ef89e513ce27744f4816107d91f8e1d889c08e9b129425189988867003c2194485890a0e5a37bc297052628d215ac073056a219c47746e99bb62c82349c2b506d919e640286788c2b41dc6a645ef82a608422dbc155019617ba2d1c51d21710e661cc84a910a9161e0a680d50e6115d636991e10d2115460ef85610a15152e44291788a172a5c188450181e603c40188602880b35a42028d8887d70fac65685011add077e02d81de84df09bc2a5874c89fb026c0928830881709446194199833240ea189d1a5050903363f184a70199096612c8396850b1ba440941df83be158404b800f06fa16a42b6850f191e2d6427841df812e003c0ef85170c7e18e4142868103f63e54189837f160a102a189c1df050a1a0431f80970542162c7ca868d03f60dcc18984878bb60d9447f440b8ff22bda142c1df0a2e025c00791091f2a187c58287130d0d077e04b8f95147a121c0fd8b410c4e23fc20591df054a025c8c7805900aa03c40798f95051e1a4c2488a5503be22cc142440b812e3e5420583e0890f025c2d484fd00b201540798097054a3e548ef82a10dae162c0ef850b0c8e121a285d18f1f2a16e40b491c289fb025c1508f9515f90a1614281f2890f463c5144351894624ea18fcf63009208a2189c09706ee145c04b800f1216077c745923d1fd204b448641df81e62c144614165812e16a2098c39f161d042e18f87d0812f025c2cc88630a2e003c098810a829f32a40a0cd3d04d230d2098c0970b3e218c28b81530c364282085c7030a12155465140b99966355c1348c3e812f016c431810b00b2050409880b9001e211428b800f120e0c4c2d181df09ea0be404b8f2e828302e44318a4510c602e40858517001e050421e843f0b4648fc42283db06f2362a0a0c8630172042c0988615081a145c007814104120c4c1a08f9f0aea15dc74d848f1cf242240f88361108a2c1400e84d70a15050609880b91212218a098d09d10c504be2088c28821702e4431800f02a6291423d90bb0a2e10fc1898b15090e0bd40a4814105ee4a3c08540b9801e218c05c812f0aa2177c2ec84f3029e17da097c00f0172165c415410b803a0f6c5c240b980b602e2066c7e3092a2b3a05cc59710c6145c0078641019a02e458b927d025e1b5c08585ed24b216fc8a2805506bd042e58b85f90dae176c43c83d905da050402c8055202a042c09540b9801e218c2cb8641019a059414785170c16162431c86d70d46185443b88810b6e0f640b182a10e5a3c7480a8f21025601ec105809309222c141c2837310b2212c1b286510142) (ReplayFast.packedGroup 6 0x4140078f3f1e421f4c049812b057e496c05b91df097210ec2c3412982c6385c07887f500de041417b8043054a0a9c007837509da137c11f85fd110e1b5c0948f3f1e422c62094c4df21fe058c02185fd09da169409491d906f228f2094c4df21fe17f42738e9f2462058c02180db1b3204a402c803106ba080c6b28a4e8253010c147800f004a20ec094820309090dfe1e684e10a3a0dfa1bac163054e0414093837523be41ac0a1818086eb058c08281271c2e09140c88163020a4a3c5c982a71c2e091400a81df003603c43fa820f05ee0adc0ed8859016e0f341e4837e80df041417b800f0da2418c330900903f6049c037824500621c6c0c8869120ba216428180b686c73f2c4aa433d892a1f82161ca8905850ce688d88cc8633200c78242fb8542192a16bc28f0fad0a7680987c485171fc416d82c5135107d6780911b10dd07ce0a68031106104c687d8e4e807b158c01e40b3867a10e43f2403d8ac20b5c2f085df0bb2143c007803d0b2e0bec35781310a6213cc31087e91dfe02ca098c1310bbe3cea098c13105ae00f42cb82fb0b3e3b6c2f085d903e607d41e78eb70cd62a4c6ab41f580f6397c6b48d571afe07d41cd828b12c22b5c55886cf01521332145c2dd155a253c0af86c70a7107d656a82dd155507ce76d803d05ae165c17d81310b3e17842ec800f03ea07cc6ab8ad515560b2c3ce8aa083eb0b5c2f085d90a1e003c1ea83cf027e0534476854f0c4107ce1cf8319161504c616b803d0b2e3b6c2f085df0bb2143c007836311520dd201ec3590bc2143c01e85ab05ae0bec34283bd0cc217643ad800f069214c432d86af0cbe0a2c76d85df001e00543ee87e70d7626dc39181f308920a74529403d9db60b5c2f085df0bb215e42bd87f90c5618ec314803d06ea0d643f381f511460d8c09842fb801e0cbc26342d78bc22d62130c3a7113907fe02286688397045c04a41c983923d2a0c0c1ff101210d2092c125012e0b5a092c00f024a14740c08093217a3a040b1882083032c3417d415988ea45ea092d1e320e2478c78d8a3c81ef03dc0e5869703020494048809302b2003c1c281928397003c320847f0303238c07bc159001e166407b86130d8903de0ac80f7012e0f940e5818105ae221413042d7891a3e620e5c0f7012e0f940ac8339110a072c130415981ee3b6c16b85a102b10b5e268809305ae024400786411045144e6b48e1b1b1e30fc6bf802d21510b5e26880930d2e048c09282d6868b1a9c1a242d7909a0b5c35a87cc85af003c16b44d189a2143c28a82168a1b025c10b44d19db603dc4718159910a025c8ab83e516b20562264c8050d7912368838b0c85f73c6c10b40f79742167c44d800f01ee1afc2e0912b0b7e085c09281230126024405b884e81ef1b4c00782fb0f9e179c2a98b0501ee3c7a17dc87d0ab221f42a784c90da6003c43e848d096e153c57884ed108a158417d82f708fe1f743a944c98da6003c3818af0891b21f4369800f0a561a5223fc0930122208a20bc00f082b14ac8f043a580621f321d1d0b30f5a49ba189c6db1e850c3e27b91de857307cc1d88094853b1034784841684df09bc28c828103be0f92140c5170a1e192a137c51b0116145c412408b8116145c28d83088117143c28b851b0a32176c2f1859b03be09bc26f8281048a3a7c1898d991f6e03cc0c88e1303f20a740458bd4853b24fc5298095010e144a140c50f0a2e146c28c85db0bc6166c0ef829d04df173c26f87e701e609bc18482f5002a091418782810fde049c0fc91c284df03cc3f3830905ea137c27c888f231e09bc6b285371d220f1c15c88a084df09bc88188f485eb137c26d8b0316d504be17a842b025d0bd6672841518450a2e36985110d0216542ec8841051509ee1bc90ac831f0dcc7c740ff91de44ec1234095812a0bd44c840958746265c57189891232063c1d28971012a150437e8983208a0a444c24095831e0e944b883a3132e025457189890d9a24640ae864b0c360a440fc8985236e411439d86fb01fd063e1d1899715c626243668919031e19f44c7418f92322b8c4c4815d0746265c8d7873b0df603fc39b8719012a063c4b8903b031a30d40da82691a79063e48c8ae313120e8c4cb86cd1efe04dc0ae91af0e761bec07f87370e4a41144c2818f0a820044350827b0777063481d418f95c60254325861b03f234f204ac91915c626241d1899702ba0a3c8d787370e320a9c150809512e226142a08f59036e263c0c6818f2076260a04ac2a1130a2b8c1d182a7077624644c4815d132e0a3c8d7873b0df61cdc39286cd012a0cd43ea867d01fe028409b898f05f608b49158e390986480c4d0866b14c50eee1478ae313121b444cc87d713190e8e1d1897107760fde153850c87772b8c4c4899907761e844c643bb95c607e21d1c3a515c6262448c8335014e260c4c682fb15c626243ea8491012a0e8c4ca87d713321b4c32f84c30c36189c4328e94874b2b8c14b898887472b8c866898886230e0c7bc42f59232057c188846108ca264c4c58629023a039c76e833f131e02a417a89990e9a1b1c8c684cf0d3e16cc3c789970f4638bc905860b054a07e433d42f5a46218a404a880b0da2156c36084c31d3e261417a82f71312261c460823316dd0c461d1831105fa07e440d4311874a265c1dd8311061e))) (q (q (ReplayFast.packedGroup 6 0x2f5c08a8d5083633a143a3832d1ae609b46a84013972600cc88a801282d301bc81d81690b820f840d8416983563b1484e90d700de08a4116814303b6051c44f9089202a0074065c345168101be03780cb072104be1f28912819706ac84e406f83562e4c86b84250a1610a41a581ab084a015476290d701e600cc007812f004a01bc065412f86961f0c1ea406f814208140d5842500aa2a8c5c9918f21ae0a3c019800f004a4694037816f0d2e2bbc563878512d501be0d582050066109402a8aa317263b1487f84dd21ae1244097800f0066015401290ff09be2c6c037883e825f003c01291a5231e0a3c097821303de0adc42681691ac235445ea83ab112908160d5842500aa43fc26f90d7172603cc019800f05323f64218842904860914401801b061a1a941608143025e13041024429972610a2218c29915462e4c2238e9f085327cc5c990ff000210a45c9843080030004625443184da094c69d44299726106a212c34b21fe137c0d58aa31726463c86b80f3051e00cc70f80150f9a35942128ae3069606ac07980330f9a005470f90ff09be2a8c5c9828f0852047423e442995b2257c5398aaf014e1e12212cd65231e3f7c54b900d08fa257c5398aaf014e3dfc361864488470d2c2e6421b869620c2089c4f921fe086a07ec603022603f2001c3a9022e000a208c1bb05ea39d2204c34b0a1e18f431b85570ff21c0c44143f3869619b2125c25d0496097c61043ed8b3e15d215dc96b12d216344b1429d83b60aec0a3829c879b1ef474b82168797350c6c88267187d0e1e7628e5a8657040c1f2431786560f92031c31700c60e1a1c9c5211ca50d2e5828b1f168e2e8442a432789fe40ba13fcae31d3605a406090b684cb1a0c34486aa815702ac49c423f87ba15441f04205825a0ec40b783cb13a9060e01e91da80bb011c1b7805c804734f46558263186d004e004805c8003310c1e68c3906d2137427c84db0852099428d8c4900261f043a48023064e30ac44783a7187a311461f90c1047e31040008c3a80270994102803707da060c1e68c39188610a427c851b1892182c27184df160230dc3398611072217cc6208e9f04fe071c0a1805d01e624a400980410696180a102c2650a36312462183cd187210a41b484f91776223c1d58c370ce608141c9861083070f3461c8c430852099427c851b1892182c2718b01186e19cc3088255072217cc6198c411d463a7c0698033038e060c02a802509de0f5641d821284cb310c1e68c3908520da460f89030e861b8421b826518590f3628e852103010d9e29283670a9909961ea8c1f0646182c8c78c4306d2099461a81c107990f560de83d5049a0fb66198255186d0f562128c34879b182c02283cd18720a1c61f43cd983e312c48187470f02099461a8c4306123b5c2178c3b17fa31020a4c14907990c6601e882a82eb003c18c408b8b3a022a0acc17502b1053609e814c847f0dcc11f41cd87b20732057c0af23fd0f3e2ce887a8713058440643498a220e2217bc50f06910af617b82bc879b04ec24143bd8da621a20a6c14d08a90e7e30d91fa873704d43e843758bda00f42f5435d80f61332195c5bf07b90c7687981de8587270c04a912512450ae61378e8a851318742ae864a84eb00c4153805c84d710344e54251a466405a001c02706561d2c380827500060362126c2f51d4108fe1df90fa843b3ad431641e5a22a476a0eec1cf0d56464a0e4c12d0571064e096809480930534144804882df224c33a88668267357469a82ab1a45041608284310856366a082cc4308463112081c105012e03040b18e1701c642dc081805b06c2044c0078f2100d204bc85e809321360e1402a8b0518b6203c012884b0186429c09983e110da338c4248c26826710ec04b86391faa02d410e919910b104be0b1800f116d041606081631c2e038c85b8639054a040c02d9025020a480c16684ca820b038c02d9025054a03040b18e17216e041451f84ca820b038c02d9025054a03040b18e17020642dc08284cb04d20b3412881fb048630ca034c163001e04ac0968069020200c41354105983e32dc237842b084e17ec6568cb9251e11ec25a81010811038e082837300b6058c07a80e3050e003c02c838501c2039c0a681030c96446c70b836115c604cc0f880970122077484e8a89212e08441b28d0100ee07948d6807f0d460fcc386812f099104ce082837300b6058c70b80c10266425c4d083e08267040c325805b204a2b8c0828373001e058c07a8059070a038407380e3029a446c06083651a021b640b791ff07ae04cc331838f12421a8c1f6416f87c2041602d81030c9642744534103820a0df402c810300b63d2c4534103801e016402a810302c603c45ac8154820b01643b4837d0c82072451e40c182c608fc060824d03262e840b78163020a0bdc3e680312029093606080f107d203c4161829b203241aa060c23f02c6190407a8e17029a144454480c1047e058c32080f505860d64082800f049a153c2aa83e50cf1093628882f7063a218211fc16300de03d4161823e825f04bc131824d189a104462a42c382c6003c79f8f2101260e1211fc1631c2e01bc3258f0101ea053411f9019053508fe08282c280df04140379014825310fc94a406f80de058c07887f505ee07ca037c12902c6385c07887f500de) (ReplayFast.packedGroup 6 0x18ec3218665002216bc08940ed96e607ec53e8ae314de1b340d5834b000206347b480ed052e29e44a28ae314de05741838d411a8e1cdc22687251a8a41ec203834886970df416b43499e5e299a16bc2d70aca27d41f783491966228c32089d886930b5c2b2855d1d410b5e02d89f500aa000484b81a5054218ac40942d5917e0002163c2d50caa163c53a41fb928a15840af81fb14fe1b1c16383d914ea29dc25384cf0f2639a416b847314650b5e4a2815f0d8e129c26787990e7a1b5c06f8fdf14de0b5c32687db0c5627d43da8a66858f15842f481fb14fe251404b8a3314ea1b1c2538f0e83f7158406f81fb058e21aa19cc59b05bf16540ec42c78ac2251406f83d914ea29dc0548fdf14de1b3c1638a33012e1b92163c9451f9a0b7c163830d933e030453542fb8ae229d2001c54100050bde1a5883885a70d2c19c42c1869620ea059c34b016507ce1a581f2857f0d2c1d241f5869607d202fc34b00bd0ade1a58788856b0d2c15a42ab86960db2154c34b09f90a761a5863085330d2c3f5427f8696116a13dc34b077905361a5814c84e30d2c22f426186960d2212ac34b0afd090e1a589b6847b0d2c2eb423986961e5a114c34b0af908961a588d2840b0d2c22941ef86961a1a0f4c34b10f107661a588cc83af0d2c44841c5869621620dfc34b0e1d06c61a587c2835f0d2c3934193869613620c5c34b0ff505c61a587f882db0d2c3fb416986961fb20aac34b0fd105461a585f682870d2c3e6413386962bea094c34b1ce5010e1a5804282470d2c3594119869613c208bc34b09ad044e1a584c281ff0d2c0aa40fd869648c43148149108d033e04b910680e72d041a5800d001e18643098ca300e61ac423a80cf129607a48b6801b021a45fc15f40cf801a184c07e80cf1e4903f61a58ca3054e003436880730d621864309800f08ea22fc00085d7001a42dc15282a7204a3e144ef89dd13b60b1481e40738696328c15390250c36003442c86810cbe19848ee90b700e60e547c280fd000227944f489dd092604ca07ec00d212d01ce1a58ca310b2477432e86610d020a9c81286130c3203f4039822b015a004c238905880e70d2c006871100e620e207ed21b1085003600682a10c56328c1a5800f001a12b474d862b0a6603f42b1852b0d660bdc44c40fd9d36003c00684ad0da23cbc08a8e9b0a661b44797800f047a1984360849f113207144be400d82263cbc07e90ed001a062c57182cd01fd044e15081130c9504561a581c5002a091c3f688ad0741044e74d81bf0542209207ece9b054203f417d81bf104903f607e90fd15c603040fc80ff8542008a07ecae3018207e4150851f004503661698095118a218a069c25304aa312a047d1bf1432129c509408d8af6025c2d5406f86961402032c26f0b5501861a58163104d017607286fe807f1ba41ee40358a761932013c56311d5004e10183b1032500262ce85970dae00f40078886800300040098003197609a48e140038012004c0008d01239601944558027011e00d448783eb06d20cb43a387810006077c8e2836908ce112c1f285cf0fb2148c2938525217e341a001c369004e0cb43a287a90e961bcc3a0871d022a018472d897b00060eac0eb85910efe023201ac08f0026000403288ab004e002408a81ab239600d448d811700ba396c4bd806f09f60eb40ec8379074642cc15480150ce21bbc089877121da1de401f405d8002036201ac34b000206ac680803500ba03cc0378379050e1f3485c804109ba12041ee831707ad023e009800123961034216842b0226034c4874065802600048e58065085a10ac2138113121e42f448d406586960004680883b00622ea41a58123001200c40d580fd002a05c470f800102320fac68091cb121e0da4009802d065a1d0436f871d238604540b680f304d2327465786e3076a08e4658857300ca023c15482ab0be203fc6534123869606ac0008d0101e600c407e87cd02320fac8e5890f06d2004c016832d0e8a1ea48e1883b001204544bd8d25041e15bc82c82610246246a07ec34b0002340408c890f07d6470c41d8031001e015401280c301f904661a580011a0220ec08c9107012e1c5208cc34b00620004680883b00122cea08accfd035e3282089c001197e286c6d54009801200040c040fd869600040d58d012396004c215803104d232ec7ae80f101e603f206cd0f32389034e13d91c480130d2c0048001238606ac68087c300263a6c4a581ef01a602dc0cb834b001e17f412282b7002a21641e4837e81a70d2c0008d0100123a6c8e1801301e203cc2db819680130d2c00091c3002634040798e9b0012089441c8693032d00261a581ab000234041528e9b0c7218fc8e1800f10b208b400485f7028e034c30d88dd0a7e036400a8275202a091400e829d03f1036600083732389034e00091c30026472c06991dd0252243c215827f032d034e05080011a020a948e1801323962ed448d84710232109c4da8335123d01be00091c4807f00d402e827b087a0542009c0011196311a000c1ab006601bc10c903b02d23b14009836100aa108c06c82290286076c5c990ff0002030c26f84db1546044c21480d324620d7c138803e81b305a45c9911480030004623403f911e463c0d880d914d2045419687410e2e00fc1368818807f357c01f8d02822b)) (q (ReplayFast.packedGroup 6 0x177488d82c1202d06960cb82290b020f0c618862b045622fa0cbc3d70d320d5a021c59f0086026a0c8c1051872109c6b5416d8dae065a01cc03900121b5c007816d06e221dc2f3416d80120c5c3028de8807305b400d803882db1b5c0078047034a153c2ac83710bba42ac0c881130c4205b477f41a5808e002436b8373078a179a0cbc0090bcd0646357862900bd056631781ec826323fc347400584de0012095c1130c42090a092c06d07f22cea080c02f013503de0f8881722520f4206fc09702e2472411e40cf85b62922039c6b700e5032e35581a480d7003c20140578432037c23a402f80ae03dc065802f00d640240c890ec80d7015c03580cb0bfa03dc3688619001a03040ac818a80af058c065814516121fd407f810121da00be0178098808700bc065868d02c63c64238812b0fea04048768098805f00bc07b9025019500be06580570d1a010a015c02b112e32b2015c02f005630e202bc057008711c478c804280af015c0a28b090085015e07b805706b203dc06780cb013217f480c82488133132c0cb840b183d015e07b81630132015c078821a813300c407b80cb1df603dc04c806d220a033c06590bd0d061a243378f85039e0774132805b08423d841f281310a2503de0658613037a03dc368800f0c3217d47608163024a07c433781e50c7207cc29a8f210486144a0f9c32b019507960658613037a03dc368800f0c3217d41958d431aae097c61f41bd81ee049400788850b32168416940cb872206040e380ca8353003437b89df0522276a0c9c4150d81033e07280310551032e0658ec50301032e07b80cb01ee0fb40928885012e0f941e54035837a32ca004c03d001200d441940b182e216aa004c0350012145c32081930162033c04b820923b60d3c2de813115c616f400782551aad064e36b863902e2190428b800f0c26100c0ec40b180121b5c31c8171105100d687981a90bb600240c986d7006a077c31c81c50d0201bc4408163057d027e2cb8318806b3f7c00488570352027c2f085db03261b5c00780b1006247e401a800106ca3a6c24384f30136058c06081f3053a191c26540358352178436b80351f3d02c636b822b1d5a02c40fa41a9801e06a42cb82a7063106a687990b503221f7c2ed803110ae26b40d481df04e9002600481e50bc21f7c13882750c9509c613881e50bc2077c3254271a1e6079601e81e484ab2a4c1738412846f14440a883408073003c1b98031070a3a5c01c83dc846707fc00041fb8d1a05920f4c36909fe0cb20dcc5e30d1616a20c3c5db191d05f60078508805300a42828b5c82f70a4c542416b86fa0f920a4c20320323e12088c059104503f6315920a81db3b6c00040dda4be0fca021c00f00ae014c0304039801e0f1c0238060804f07a444340178a06044a008c945004e0a3c1528a6f02ba004417f82d9007228ca008c01114e6251401382a713ea0a8453382a514de0a3c438873b0df609dc53b8043014629f436b8017032a118c53c80fd133e2bfc53a40a38e721ebc39b87250e32151c36685d11efe17540dc81b70a0e04dc05186a10ad605f413c80dd046e05aa021c01114e6251401382a514de0a9c4fa873b0df609dc53b87390f5e16bc2df8a7d0a8e1d9a01cc945004e0a94537815d054e27d4147801114e603b4060899f05b60bfc39d86fb04ee29dc01c85af0b7e3ddc53e40398022251401382a514de0a9c4fa815d051e03b4060899f05b60bfc39d86fb04ee29dc1509097008600e431d8000808703cc153804305ee050c13a91d9002e00cc0a982168073009c1528a6f01da03044cf82db186e03c408881490da21b5c31f8a7f097a00e40b74149822229ec0a380c1133e009c4a282a514de057414782db05fe1cd43d187370e4a0a845338113029219843a78a7f14f20ab412d903881db251401382a514de05741508a67051e29ac588823305fe1cdc392903914f248c47518d2c804f2b8c53780ed14fe1b244a2815d004e00444fa817b0a82061c18387370e761c6437d81b9036e09dc0bc818d14ee3a6c0fd8255002a091466d42558742189447341fb8c6e1dcc288863d0bf220040894187804e29bc14b89f482f7004401380ed14de27d4539829702f6431453e85471a9505ee325927d24be189419d8dc11cb903b601389f50da203b46518f010c560b52076c0ed128a29bc0ae802713ea150407b899f052e0b6c17f87370e3206e40bc802281db009c53789f5146600345339097052a00041ac817b1951009e1708a7d01da1b440138a3303f6299c0088a7301be2b8c53782c705f6155c2af8463030e29e41ac879f04e20a44204825507a10bee4a292010f321cf475790a506190b860768027146607ec533801114e6158c7db8a6f058f1ab453c8463052244c2076ca7f004e28cc4a280ed14fa3d044cf80c114d625140af82c714fd03b60088a73004e28cc2b18fb714de0b848d48463218a18a453c402781be03b40138a7c81db2b8c4a28a6f03f6299c0768291046903b60088a7314de118c53c82d701da267a16bc0e70dfd07ee5718a6f002229cc076899f01822c446eb91a908c629e2076c2db05f5004616b81fb14fa2b8c53780ed054e0a844fa8a67002229e478e811d0c523f541a981a306a20002008c94502ba1b3414783070e6e1c9406f916b20f629ac0c680010a82) (ReplayFast.packedGroup 6 0x3dd20e6c3dd0069070e1f08034837b0f9401a41b985622a520d2c26304ba30da0a8c09b1d2e1f7404b81790799046e5468291155d04663d988f102a201fa00ec01d03b60852068c3e50027158c00982a50ab243fc150803d0fba0054007802701a2190431d85590a9e1b5c08c82250b5a0a147f38211059a106a068c5dd0069004e01e8ba1042e004c2b180910ed21f7400a800d09d21b5c0138f4522da079c35c824480272e842b187dd017200f472d82150026158c0068ae30fba3b6c2b18095023600f42ac854f0dae003c0d28333037218dc06885bf047106e63488b70834b01fc4f08a47146e1f520cfc3e903263c020cec6d70881064e2ab8260830f0de41f241738b8216fc89d40f981f241220a8c2830b0a0a6201dc151007505b61bc803482cb43cc01a4159812e07642d2413f854e240209cc2a70029031e61b8c5f04c6093c66140b9801e0a6c0188822806b04e401a8189017100d605c80351e3604e201acc3f027206ac0b2836106de031c01a81c11149031e6c4813f1b2204e421e8d871aea113461f80c7081a05646c68d09066e1d4436f87750f4a0fc426a836682cb04fc6c885a30271056676d813981722e8461f8d69005a101409f8d911b12363427f80b90a3e43fc6a18139221a342209fc13f147632ca09fc60b027e2a8c1e5413f987e36242168d69005a00cc5d08d8d0a6a07a412d87431a621b8409f84111a12000420e415180b6062209fc2671a8504e61b48347205a07a208ac05500b2200a044c0870112025206fcef12401032e299817304c102f60ae80a9017a3eaa059cd551aa20e746b040ad81ce3f8a009c2170025022e065800080930cf450f84a7145d00fe04b816503f609bc15c81b901be18ac3148049005e00fa024c16b0c9500fe04b85a70af2061c0b2868506ee06e41f0800f03be0c6c059894d028e074c1988586804f170400786d7004e158c2a785610ab202b401f849b011618ac36084890b063d8c7568115009100fe01385c1023200f49098561007e160c7b083dc807f009c2a78559001e170408c8621038600f490985610dae09fc01f40ad804e00f490980390a9e158c2e0800f015a18ec08c848902720c7c2c188e302b104e615080ad804e156401e86d70b82003c045862b03261b0447385f90c3d022e01385c109d21da411640278dae00662e0800f1e86048c00c802709ca15ec17c831f054e05b200cc0190b82003c36b8f430116192c86281510c3a1c1c315813f015a11b409c408b803217048ed86d71e86003c04581ef15220a9c09c41979ab60da46a840198dae003c7a185c102461c4c36b8f43001e139418c86270b82476c00c83dd207602d429e82ed05ed060e02d83dc82db497c3254027801e048c8ed86d70632022c013416985c6193a080c1010b5104e636b85e7063e15ec351888682470ce437240eb830242dc04c40d18c6e08a411b40b7835615842968f430346000200cc0970ac2006200bc0a3051e02dc4e682a705420a944bb89a313621ed400b873713921c9483d80d1024603aa051c0b7139a24740b480a315c618ac74d9045136206344ce85b5014e04e43e38ecd0f6211a414f86d108a1028e0518ae31361028e4d18291016e27340b4891d046a028c02d89be82d302dc4e6897715c626c400b89c902d205b44d18623052a1ed439b87330e4a3b3483d8ea9024505b657189b112ee0a5c74d8169016e273457189b1002e272448e881d1e8e08d43ea80a308c212444df89c70512331c1ed877d133a067c0ce821d00b21792075c0b7052a03aa0b4c0b707c225dc57189b1052e350a05bc0b706160a9405b41238776267205bc9b1016e048c1478194824702dc09189c50b7e26c440e819523520a2c0b48563091225dc3158295134505a60b480b71362247436b8f4309a626720b4c9b10d9e247405b907d0f321cf48d4828b103a20bc4e78305013e025205bc123138a16fc4d886d7016e028c3df89be8147118c05189c8816f048c4e285bf13620a3c7a3873b0f2a04ac4df8463016e2722095c5bf039a0f640c141239362048c09586eb0522268a095c91d13620496367867c824724744d8897701520a5c19a40eb923a2734366867d1389028e17e800f01ce18a491880a30dae192486285fb09ee22242ac85bb02461314089828b0c420f6c7e540c981ce0a9476e882d24c1028e4e68017823a0cfc48e80e7103e03244e28edd137e005c14782a7054208044bb80a31345005e07587990e7a247408e833f0192271440e86290d9a0bf48db828b024a1b4433080170f3d049617e86cd08d246da075c0e7123a047419f80c9138a3b744df862904e63d2423289c71f92421c1ed40c982ba1b3405485b316a611647638c830ede150439e8201236e0a3c33b86ad139d02de0738edd137e48c4314881d0dae044c13987d508ca271c7e480eb07b614ac0fe409182760322033c78d0f261cac73482b3026a02fa020d1a9149500e601c80090ac61fcc1538039801200e436b85e7223601bc0b680930122002436b80390bce16fc00c800f008202dc02a80f100c1010636b80390012110201cc5610bba15642a780390dae003c1ee80670082065c0958625034a0cba020c0390bba15841ee80670c66002436b80310f16005474b80c1008205a409283d682db1f7c3c581bd02d9073e91c88f6837b)))) (q (q (ReplayFast.packedGroup 6 0xa02025c09f001e05c429e8f8f00a2432402585bf016a15ec1028065248a40dc03b85bf001e08140328375007a1e6c00a80e705ae373c72a839682e300f400a88d5013f003c00a809e80f31da403c41558b7e003c2f1815502e213cc03240c7818e092c61a826904a63302062c2870069006e062801b030e1b5c00a8edb0bcd061e0c3803480373b6c54191148017006c00586d8818b07641bd80c483b32a0c32540c59db6031432541d38c7218fc1e0822907e50486113812083970f6c6ae41af89761b54260419b8c2e24520c9c27d212d06465538d3e807f00fc1f24149990e052470e842d18e505be260816e8317003c2958116803f007c01a40b98cca3c02013cae30172274c0c88ac5004e103c0644027804e0a8c56240278172274c4b4800f03162ba40138aef05c61b240c9873b236d064e007802715de1e5405c905113a5062e4b486cf03261cec3ca818b032b118c83e41938172274c4b482db236d009e15386ad0aca009a0c8c4a90005062e02d8ad8817325a41778ac502ba00bc57786c90316124426787990e7a1bb452e80b9055d062e0c582ef1589062e4b4815f0d9e000c7f98aeb092a133c3cc873d005e2bbc4b486cf05ba46da0b5c0e71db902e614780b882cf1a6c34f85d482cb025c0e641538af607ac8a19244802b0a9c00a4149a39e321a091c527064d02c6273819b03b1023e7f48002802b005401a831d07c9005600a816503bd00560e6801521ce1f9c7ef85bf016200d413785e3011e05c40df811300ca049c0178ccd0fc5023e01a85e30292003c35782a1051e162c0918001011d02c62df801521ce052400780351aca09bc2f180470ba6048c0584015879e43fc01a8097062e178c1508015050a02620a4c03d056e3b6c0a940278da20a9c08e92310f3e1ab42fd8619032613848b24003804e2b4c02d800281473d840084027804e0d840de40278006158c7db86d7054e009c05184630c9a18a456d402787ee000e50e802715c6258c55a815d00061b3c0c682971e8e204439b85410e4a05245708167151e3c5483d8f1d15b5059e4b182a10c56192c9058103093a005a001c9630002000c74d8561151e2b7c390803510ea00420a4ca1d00020634017801715c62ad40138a1d11c212b414b8303151e38e439b811d0e4a41ec56d402795a606f44b18ae3156a05242698027002105265718ab512c62874231802715b6004408e873f1ed2088474d8a8e81472b8455a88b1032a2a94171828f0182028a093c105032235b2085c51f248103fe0b5803481af05240c540c981fe28c45718a0f01ae28b4064897f0216289c09380e3051e183c7e74127819225fc0608a010216289c50b846505a103fe06481ca81af07bc49c80c912fe057c0b1802f1462041c51081d30f321cf409386c70216289c251800f0cfe27ac7908093070a079c07f40c98216289c0648a2b08c2129457181ae819324e40ab810b144e129406b8a31019207b40b381f483db042c51384a5035f283c16d8d188193039c0858a271272003c2328a171dba03242ad86d10c5204745128a0f02260cfc05486cf0b5e320a06bc6c70216289c25280e71272055c1749231023a0f9c19f80d708ca285c76e8a250152320c828869f0f1e1e8c17940d7920a1ddc06b410b927228840d78a3103da25fc08581ef95c6283a085c6c705c6042a0f6c93902be06bc5188a2103a61e6439e8ae3141e058c0608e17140227f41658418835f3f64507802f12fe0b6c0d783010e7600bc4bf8939144200143af41cb805e25fa0d7c28f0522331c4fe41738d9a3e5a0a4c24102e60aaa098c641030103ee0f88148812b00e401a408991f632f2020c0fb012a06bc0448a5f026229742308ae3008103ee09880fb14b904c657181310112297c5258f7d0e6e1c940e5828f001a0a9c51c89eb20f640e40c682310002190490c8308839704c45258f7d0e761bec39b87251282022452f800d14720a443ea8c3522d6290405d80c1039504c65718a4b03ca0b1416e81631482299425b86f480d3124403440ad87722bfa044c08914ba02b404a80fb894a2b8c52581ef0fa902b601780ac811302b40178629012a2504056808914ae12c4530813102be039c22e833f01f6296c7ea81bc811302540988941013602245ef4131815a00bc0f640ad94ca04c424884ab0946125c04a8a5d015a2982098c1f3026202520fac2a50e1104c6098894083e70b5c14787d5054a292a020ca4b05ba01020f7c00d052228e20f6d151012906be0178a648263299436382e90216295a068c2e903d90226044808514ad007e01c80d0800b0014017801f1b79002600485a8803f00143968048800b234445788bb0952124430d84450cbe0e7c2c4861b0da2245c40383fb035e07bc313809702620b0c4bf8ef3003e25e44b980b5000a00d20f7c00f0cbe1b4430d81af0c4e04c40de41ed8d8e0e6c7ed415b92460254161815b0d9e2b8c4ef415b82b6124473640b982c63c8405c41e781420d7458440ad820e02b2069c0d31a7634b41368c3281a7034c6b180d304b630da0f2c2db05b2025207dc38301f6079494284770d3a1e1c3b583b683cb1a6c34f914d0a9103e616780f881a30df406841d989d60762009c561002504ee0a3813a829b17fc0a641c9841a07220eec15f08ad076626d8354827704ec15a41d38d8e) (q (ReplayFast.packedGroup 6 0x42455c8399152a0a2c2a48f070a521dfc32c8ecb010201f405287b700cd013602f805b00b22aec0aa81b1009a0bdc09781c2809b005c4a8810f021a2ae41cc8a950a521dfc32c80a914da1bc4559822f0d320f9c1e9804d031d017e55d89510702017c039815500ea01c417b4073802e03c40798abb0d9601ac17b813302122ae457a8a9480d7005c4a880a1028e14a4034c491094a1d841cc8fbd0005017e078805900aa012e03080a100d214a2005c0350ed2024402d8a05157625440af83e106e6002c09e816300961a641eb8a6d24f23fbc542404b802e1b2c4a88381071a2ae41cc84991e0e1dfc3298659010a29b455e8a95201e291a005c37306f20f843b4809100b6281407f8abb12a2057c3fe8129150a3fbc53685cb0d32002c0578381071e3c5455c84e70a76096402f804b00ba328c25f405f92a2057c678878d00ba328c3c180171f1a2af202bc4910286024c07081e700c1014e2b0803c801f003c011884d0cb619748ef8139020206f2007c00f00a6186c8518126801f184c30c800f00ae00d4017805f06fa446c04f805f006a015c1be807280bf186434186d1022605f40e28057006a186c0178373038612ec333838b029a31441eb4057806a1a0c30c86d107be03d408981c50ed20362029c6190c3600bc3688ae30136015c029806b136a100417280d7019d014e074861901361b4402b81130c362b8c01186290c4e045c0e286c10c2600bc02984910196031c07b848f14a9014e00d84c900b6014c08d805f02fd03a604d86d100461a52065c08f1d4101ae07c80d703c9015e011809b0da2015c248869480af186c57186130c32015c03580270022032c3bf83628197186c309861900d6009c02b801115c600bc065891f136a05743668ef1099d032e30d8ae30c26186402b806b004e004416d80cb12a9035e3608113057a078c0be40cb9de21d8a007c06b0316003a04dc6610c362b8c017809b01f2100204dc61b15c600bc1c4809b0e561ccc39787950cbe03a40138f8312aa22f47a4409b95c6197c33086510c3600bc06580d70135032e2008a991586032c75383e3150d035e17e802f0712197c33086510c360a3c15080e9004e46bc39d87330f2a1cac17e838901ae03e616282db1355035e36584cf0d96035c065814a81af26ac2a48aa8819703e482589d08137026c35886af0c361b44326909d0196035c04c409b8c360a9c04d400f8012003a010c157004102c6058846a81fb07040c940e98012105a06ec0090bcd007600e81f881af1904074409b8d62054a009c01300730df401a4013837a00d401c90150026041c58481631c260a8406086d701ae0a9c04d801b005e12447ef828f006603f406e81d7039a073c31c81d30876071477f83d71df242fa06ec0dd061103f654088ad1aca00048df409b812a04b2047c05b006500fe19092008047056402d80fd004603f40478009007e066c28b802f0d1a3e540a284f5013607220a2c0091215023e07e8f95002a209201fc009006a00fc879812701fa00240ac803521e609bc03c803f002a0df488d81450af2023a0acc009037903f600480970379038e004831280bb0174071401f8012007c43e40b78dae002405b82a101f9027e00a8b930799003e007809e82ab003c42940b9801e02e20a9c00f033d05160078158822b003c08a4143801e2c72088c00f0221018600780608273003c187412f801e1cc2080c00f0ad903d6007850281df003c1c240b1894220d204fc6d70be900ce01a8033013e2e8488d80b107c9036600786251b8204ba058c0090c09027e42d803397422a6c0008033038e2e4c87f8aa301e603c409c8dd509be050c8f9826b08fa359450a409d80ee06f2045c00923c2022a046cc4904ce36b2014c3231abe070461b8d5b032e10ac01487470f020234265842f1dae35645fe8d52811b0094886841a810f07c488b820280f30024080407780b60122032c0090092158454b920a80bb058c46480f500720512028c09502c6012402a80590b71013e0078822809307342df8049009e158c01c803123cd013e00980488097110c1a18002809300240ce404785423a7a021c009042500f600485e8804b06ec1264023801216a2010c0872035002600485bf004600841eb80150ed100862bc8015001e0c62004c03502ca09bc87e81650042010c00440218042176c0b2826f007a003c16f8165008e176c13785e3037e1abc03292250af20f74007801500b201543e584bf004a179403c4047802a0a6a010c16503060f7402c805500420a0c82a81c8804309bc2ed803d001e0b7c2f18fdf04de43cc2ed803d001e005403287130aee217c0108001009232e46a4826318890086389885f244a00542c58f9f02ee01744d6809d00423fa417581ca8047008c0178023008e012c04f804f07b20944300404f813e1c4c0278b428047013c04f80510e262d0c00a8281009601441ec80150616027c389808d0b5615e492281470866036402d8f950045014602386d3009600f41b985ec808f013c0238758809f005401e82f0809700f400a82f1002a027c0258a811f2a42fc389827b1049012e01e80150096013c2df807701de18d40588e8700a20d6c0aa40779f1e05c2028c0150096013c01e809f0332054c00780b11d0e3a34445860700a20d042bc9245028e3f941234051802a) (ReplayFast.packedGroup 6 0x26f4053807b00b21634385801d0d3e3d4a00dc00f00ed004600780110036152c25f8d9a80230044019895c80230044017801b24021e343b287830066007c5678007019a0c4456080b50b9600d41c0869906e639da01acfa101822a7a019c0730023006c01e805100d200cc1c0806302be42143c98e690176001c011807b002100ce031815f210a1e343c18fa10182014a00fc03d12ba037c538401b80ce00cc01d80771f8601e40178043020e006c03280b505ee017200dc00700ee48043c98e69017601ec3d7803f014a00cc01d8079005e010c0338fc302be020c03e8035003e01b41c0807f075e16345fa84b308f22b1c035801b1b3101fe2488bf480fb0d84011832307560ea472185d1003e151403683bf1c6a1e9c36f8741065a393423c8c7a80870d840338fc302be008c02f89b3137a2054900803f0f26029400387610f5e010c2c6870b1e0e04842a285431c8616c4041806d07020efc1d78e350f4e0c5436f860d11e501e603b803b00fa01e4017407d80be037c4cd4079800601ac47c403b807601de003895d00ea018a01dc067007501ce0118027000d01b61e983730d31015e300805500ad01663e48942808717442c6895d107a26f201dc00702be016201cc00d000100de00b8039004900ce0198037141624ac0398005051e0a844fc803b12ea0304035801913fe45ac394879524023d2423084910892282201dc92b001e28440688006806f047419f892b00e6057c019834d1eca281a019ca031256003c508807302be00cc08e9231067e0f9c0ee8a0d07ea282423291390f221d5c01b836a8067280c49580730d96282c23181950ad200fc3c88a07014e1dec4f78033067e3e3c74d8836806f24ac0078a1100e648c41f381dd141a0fd45048325000d00ce02190688023006403f4003800600ca005c1411952000e00588510022008c1098037002200ec011918f072203c40798119000500de069803b01b6469401b815503c2091a01bc0110046084a016c47900da430475b8585005a405a00bc01701f607c403c8037002f07c40478ec4800b003c00b8077000a288a03bc017142201744c08073127605cc4f686cb0712133c7e588df1de2045405c905b13ed005e02e8077002e25d203bc16920a224ac3c98e6915fe001a00bc05d002e01cc03ac023004f163401240098012009a039c00901910106004804080e300242f7406b8012040a034c00914b1019e00481f680cb002455f40638012256a02fc0091375014e0048a9c80a30024566404980122b22021c00907c900f60048ad08073002488840378046080a017c009037900b61078011811e004200fc00907c100460858011003e0e440c48033058246940aa401f8216034a008c01f005e081c01b820b00f600b401e869723120d141c98b1b215e430c00189ad016605d401c8010807b00bc105816f001200b401386cb005e081c03d896b007a236c266403d92d6029c05480111ec22b9a017c20b004a081c03d802f1e3601448c78009004e0aec01a83e116be028a01cc0090922009c0d78b5f059100b678d918e804b367c00480ff1892009401c8cbc804b009401e805b06c200646b88c49003e00b42158da903d21d0c3708dad0c96096c87f841d1a720bd46884025807a016c00c8c49008600340008049197a2e4c0128dad04b634e2024cd71005a367c2158da903d21d1c3c0836104ae34e476b8d7b085e2ff46cb4043801203fc6a68615003e023201ec033011100e61348d60803300240c3400d81fe0026024803900920194095803d06f200245c9823e8013010c01e804906f2003404a80090422074403f8049025601dc02a8fdf00ca0a3c36b80190116087a021c03d009201941bc812b1fbe0a3c0068095001201fc043806a801b017c024806705060254004821100a60034021837900c6025400480691c7a01ae003893d024a2942034c063001a01ac029804306f201c401c800101c601dc14680688087018c03b80431fbe06a2038c09500ee27840ad8190801b0034035ced3012a4052006c06702623f7c03b80090506019c04a821100c60e042e786d7001a037446780010156278c16189df03ca02f2033c06700870a0c04a804280d3068c56e81a080cf01dc0c2406380c607c404a807700120e1a031c28300bf04ac0244059895202b2028c49111b63fcc058401782d2005a026c05b0139012e1079016803f00cc005c05b2139001e00f8a05000e02dc005401f80b6002a003c007001706f44a8800f157a057c0e685bf00a2005c82887931cd202ec05f80a1014e29b44a88085148e3e9c00f8a950e0a2af2003c05b140a01641b08abb0d9603fc4a8815f116a22e402580910016055408880ef0186005c02684cf1e0e14a43bf87910f1a1e3c040807d010a04d409b80a5015229b43bd872b1d92291c37380070e3e1eac3a587550eba018c0338ab900be01a455e84c116a2103406a8329046200d41588379152a07540ed823b02f634a2034c017201e12c41458ef50005019e0af86cb099e1e4c3d7878d0f0612647c6869f0cae059c1d985450b25018e0318af30b620eca02fc05f01aa39ec245823103722af202fc3e707fa0ffc0018ab708c2113c3d38e4a809b01a400b404b80b2015455d895101e2012c07880f315761b2c4a8815f116a22e400b804d018601ac03982f70266))) (q (q (ReplayFast.packedGroup 4 0x2a004c0091975008e0048cac8043002465b401f801206d200ec009183d006e0048caa8023002464e400b995e0026004817901310026004816d0012168c00d4009805e06940058361002e002400e904f1a4e0044023887e803b30e41348d50803705e40c040119886107c01184af134a04140168d92801f0a5c0054009835600245718007052e0502004c039001205e40078015042d003e02281ab001e06c40bc8b8104460bdc09d8098801f03cc14781ab15c6001c00b8011001205e40388041001e079487087370e3200e40c681b70a8200540128d5100522f52008c1ab01da0114062400f9c2e0304075400982f206ac004800f00160154006800102a203c4160801500620184025822301fa0262007c1ab03fe00e2004c1ab001a08cc0d58055001a06cc0d68d0f051e00c40049097034e1724644804f02a1002607281ab051e1bfc0a84007803a006c0af800f00ce0044003803d0012128c230802f009205ac03286f9099d001e003801b003a057c00780110046235c77287931cd2007c01389bd158e00842308ac1005e05ac565401f803a003c0088075158e11840178acb00d60174314811d01ce047c09f8148803b006400d8007001e00bc0118037003a019c0358057089100760af806711b2133c3c98e6900062bfc05f80bb00be) (ReplayFast.packedGroup 2 0x2c3ea800100220e9c0914005800a0792007c005008100360d48005805e003400790890009003e001850d000a0bbc037400580b6001c00f800f0009007e00182a1051e016c0038361012e0094004801d004213ec00c802b004610ac19687430dc23d1c39b87190016000473780108017063471c801f183a)) (q (ReplayFast.packedGroup 1 0x1400d4001809a005c007800d000e05848d787370e32013400b800d029e00740108015004a002427d800700320a84011802b06d210ac19687430dc2) (ReplayFast.packedGroup 0 0x15c6000c0268017001a053c00380010026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23638 : (runProg 6 (evenMask 217) (s23638,get4 s23638 0) p23638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h24 h26 h40 h48 h68 h72 h74 h76 h88 h90 h94 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s23638 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4040 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1094,Z5255,Z1094,Z1094⟩,⟨Z2128,Z7000,Z2128,Z2128⟩,⟨(R u113 Z2953 113),(R (R Z7717 u40 40) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,Z4426,Z258,Z258⟩,⟨Z1371,(R Z5589 u102 102),Z1371,Z1371⟩,⟨Z2330,(R Z7141 u74 74),Z2330,Z2330⟩,Z3208⟩,⟨⟨(R u79 Z645 79),Z4656,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z6114 u24 24) u74 74) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2545 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3420⟩,⟨⟨Z902,Z5072,Z902,Z902⟩,⟨Z1871,Z6486,Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R (R (R Z7541 u24 24) u88 88) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4156 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),(R Z5282 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2146,(R Z7040 u74 74),Z2146,Z2146⟩,⟨Z3018,Z7755,Z3018,Z3018⟩⟩,⟨⟨Z300,(R Z4478 u102 102),Z300,Z300⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5663 u102 102),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u48 Z2359 48),(R (R Z7188 u24 24) u88 88),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u63 Z3241 63)⟩,⟨⟨Z695,(R Z4767 u72 72),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6196,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),(R (R (R Z7404 u24 24) u40 40) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3536⟩,⟨⟨Z964,Z5116,Z964,Z964⟩,⟨Z1932,(R Z6612 u108 108),Z1932,Z1932⟩,⟨Z2797,(R (R (R Z7560 u24 24) u88 88) u108 108),Z2797,Z2797⟩,Z3773⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4224,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1282 u90 90),Z5360,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2183 u108 108),(R (R (R Z7089 u24 24) u74 74) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3112 124),Z7813,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4530,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R Z1497 u94 94),Z5731,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2400 u102 102) u112 112),Z7215,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z745 79),(R Z4796 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,(R Z6332 u108 108),Z1770,Z1770⟩,⟨Z2647,(R (R Z7503 u24 24) u88 88),Z2647,Z2647⟩,Z3632⟩,⟨⟨(R u68 Z1004 68),Z5150,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2006,(R Z6895 u74 74),Z2006,Z2006⟩,⟨(R u127 Z2841 127),Z7604,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4310,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1301 26),Z5409,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u48 Z2243 48),(R Z7109 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4594 u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1515,(R Z5801 u102 102),Z1515,Z1515⟩,⟨(R u113 Z2528 113),(R Z7247 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3320⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4867 u72 72),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1818,(R (R (R Z6382 u24 24) u88 88) u108 108),Z1818,Z1818⟩,⟨(R u124 Z2690 124),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u124 Z2690 124),(R u124 Z2690 124)⟩,Z3672⟩,⟨⟨Z1057,(R Z5199 u102 102),Z1057,Z1057⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R Z6956 u24 24) u88 88),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2897,(R (R Z7636 u40 40) u94 94),Z2897,Z2897⟩,(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4124,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1112,Z5261,Z1112,Z1112⟩,⟨Z2134,Z7010,Z2134,Z2134⟩,⟨Z2961,Z7733,Z2961,Z2961⟩⟩,⟨⟨Z263,(R Z4436 u102 102),Z263,Z263⟩,⟨Z1390,Z5602,Z1390,Z1390⟩,⟨Z2343,(R (R Z7157 u40 40) u74 74),Z2343,Z2343⟩,Z3215⟩,⟨⟨(R u79 Z656 79),Z4682,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z6128 u74 74) u94 94),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2549 49),(R (R (R Z7313 u24 24) u40 40) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3458⟩,⟨⟨(R Z914 u90 90),Z5077,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1896,(R Z6532 u94 94),Z1896,Z1896⟩,⟨Z2753,(R (R (R (R Z7547 u24 24) u40 40) u88 88) u108 108),Z2753,Z2753⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4168,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1177 u88 88),Z5297,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2150,(R Z7047 u74 74),Z2150,Z2150⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7761 u108 108),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4492,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1447,Z5688,Z1447,Z1447⟩,⟨(R u48 Z2363 48),(R (R Z7203 u24 24) u88 88),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z719 u74 74),(R Z4772 u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1734,(R Z6208 u40 40),Z1734,Z1734⟩,⟨(R u49 Z2606 49),Z7424,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3578⟩,⟨⟨Z969,(R Z5129 u102 102),Z969,Z969⟩,⟨Z1942,(R Z6640 u40 40),Z1942,Z1942⟩,⟨(R Z2803 u102 102),(R (R Z7564 u24 24) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4242,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1287,Z5366,Z1287,Z1287⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R (R Z7093 u24 24) u74 74) u88 88),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u124 (R Z3120 u108 108) 124),Z7839,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4544,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,Z5740,Z1503,Z1503⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z7220 u40 40),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z749 79),(R Z4837 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1788,Z1788⟩,⟨(R Z2668 u60 60),(R (R Z7508 u24 24) u88 88),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3639⟩,⟨⟨Z1011,(R Z5159 u102 102),Z1011,Z1011⟩,⟨Z2013,Z6911,Z2013,Z2013⟩,⟨(R u127 Z2850 127),(R Z7612 u40 40),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4328,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1305 26),Z5443,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2295,(R (R Z7119 u74 74) u94 94),Z2295,Z2295⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z550 79),(R Z4602 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1519 26),Z5840,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2532 113),Z7255,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4886 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1832,(R (R Z6392 u24 24) u88 88),Z1832,Z1832⟩,⟨Z2700,(R (R (R Z7524 u24 24) u40 40) u88 88),Z2700,Z2700⟩,Z3683⟩,⟨⟨Z1071,Z5203,Z1071,Z1071⟩,⟨Z2084,(R Z6984 u94 94),Z2084,Z2084⟩,⟨(R Z2908 u88 88),(R Z7672 u40 40),(R Z2908 u88 88),(R Z2908 u88 88)⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4140,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1125 u88 88),Z5267,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2138,(R Z7018 u40 40),Z2138,Z2138⟩,⟨(R Z2986 u60 60),(R Z7743 u108 108),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z281,Z4448,Z281,Z281⟩,⟨(R u26 Z1395 26),Z5633,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2348,(R Z7162 u74 74),Z2348,Z2348⟩,(R Z3225 u94 94)⟩,⟨⟨(R u79 Z660 79),Z4708,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,Z6176,Z1659,Z1659⟩,⟨(R u113 Z2569 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3489⟩,⟨⟨Z925,Z5081,Z925,Z925⟩,⟨(R Z1918 u102 102),(R Z6552 u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2776,(R (R (R Z7551 u24 24) u40 40) u88 88),Z2776,Z2776⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4190,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1235,Z5311,Z1235,Z1235⟩,⟨Z2154,(R Z7064 u74 74),Z2154,Z2154⟩,⟨(R u127 Z3061 127),Z7767,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4512,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1470,Z5716,Z1470,Z1470⟩,⟨Z2380,(R (R Z7207 u24 24) u88 88),Z2380,Z2380⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z726 15),(R Z4776 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1753,Z6222,Z1753,Z1753⟩,⟨(R u113 Z2623 113),(R (R (R Z7494 u24 24) u40 40) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3613⟩,⟨⟨Z979,(R Z5139 u102 102),Z979,Z979⟩,⟨(R Z1946 u40 40),Z6668,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2808 63),(R Z7571 u40 40),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4262,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1293 26),(R Z5382 u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2212 u47 47),(R Z7099 u74 74),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3124⟩,⟨⟨(R u65 Z450 65),Z4560,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1507 26),Z5751,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z7224,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u79 Z753 79),(R (R Z4850 u72 72) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R (R Z6366 u24 24) u88 88),Z1799,Z1799⟩,⟨Z2679,(R (R (R Z7512 u24 24) u88 88) u94 94),Z2679,Z2679⟩,Z3647⟩,⟨⟨Z1023,Z5173,Z1023,Z1023⟩,⟨Z2025,(R Z6935 u94 94),Z2025,Z2025⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7617 u40 40),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4343,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,Z5463,Z1341,Z1341⟩,⟨(R Z2316 u47 47),(R (R Z7127 u74 74) u94 94),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3194⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4618 u102 102),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6036,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z7264,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3378⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5057,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1850,Z6410,Z1850,Z1850⟩,⟨(R u49 Z2717 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3697⟩,⟨⟨Z1076,Z5212,Z1076,Z1076⟩,⟨Z2107,(R Z6991 u94 94),Z2107,Z2107⟩,⟨Z2912,(R (R Z7692 u94 94) u108 108),Z2912,Z2912⟩,(R (R Z4014 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,Z5276,Z1129,Z1129⟩,⟨Z2142,(R Z7027 u108 108),Z2142,Z2142⟩,⟨(R u124 Z3002 124),(R Z7750 u40 40),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4466,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u76 Z1426 76),Z5656,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2352 48),(R (R Z7166 u74 74) u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R Z3229 u94 94)⟩,⟨⟨Z690,(R Z4752 u72 72),Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),(R Z7349 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3510⟩,⟨⟨Z948,Z5087,Z948,Z948⟩,⟨Z1923,(R Z6576 u40 40),Z1923,Z1923⟩,⟨Z2788,(R (R Z7556 u24 24) u88 88),Z2788,Z2788⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4206,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1242 26),Z5349,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2167,(R (R (R Z7085 u24 24) u74 74) u88 88),Z2167,Z2167⟩,⟨(R u124 Z3101 124),(R Z7801 u40 40),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4519 u102 102),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1492,(R Z5720 u102 102),Z1492,Z1492⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z7211 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4781 u72 72),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1761 u102 102),(R (R Z6240 u24 24) u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2634 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3617⟩,⟨⟨(R (R Z996 u4 4) u24 24),Z5143,(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z6688 u108 108),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u63 Z2826 63),(R (R Z7583 u94 94) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3831⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4278 u102 102),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u26 Z1297 26),(R Z5389 u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2237 u108 108),(R Z7103 u74 74),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z481 u12 12),Z4578,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u26 Z1511 26),Z5771,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2524 49),(R Z7233 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u15 Z761 15),(R Z4854 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1813,(R (R (R Z6374 u24 24) u40 40) u88 88),Z1813,Z1813⟩,⟨(R u124 Z2684 124),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3661⟩,⟨⟨Z1048,Z5186,Z1048,Z1048⟩,⟨Z2062,(R (R Z6951 u24 24) u88 88),Z2062,Z2062⟩,⟨Z2886,Z7629,Z2886,Z2886⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨Z244,Z4358,Z244,Z244⟩,⟨Z1364,Z5488,Z1364,Z1364⟩,⟨Z2326,(R Z7133 u74 74),Z2326,Z2326⟩,Z3198⟩,⟨⟨(R u15 Z621 15),Z4638,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6076 u40 40),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z7290,Z2541,Z2541⟩,Z3395⟩,⟨⟨Z864,Z5065,Z864,Z864⟩,⟨(R u68 Z1857 68),Z6448,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2732 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3716⟩,⟨⟨Z1084,Z5236,Z1084,Z1084⟩,⟨Z2113,Z6995,Z2113,Z2113⟩,⟨(R u113 Z2943 113),(R Z7702 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4026 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4046 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1095,Z5258,Z1095,Z1095⟩,⟨Z2130,Z7001,Z2130,Z2130⟩,⟨(R u113 Z2955 113),(R Z7722 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z260,Z4428,Z260,Z260⟩,⟨Z1375,Z5598,Z1375,Z1375⟩,⟨Z2340,(R Z7144 u74 74),Z2340,Z2340⟩,Z3209⟩,⟨⟨(R u79 Z646 79),Z4664,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,(R (R (R Z6116 u24 24) u74 74) u88 88),Z1629,Z1629⟩,⟨(R u49 Z2546 49),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3451⟩,⟨⟨(R Z911 u90 90),Z5073,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1873,(R (R Z6516 u94 94) u108 108),Z1873,Z1873⟩,⟨(R u113 Z2744 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R Z5284 u102 102),Z1167,Z1167⟩,⟨Z2147,(R Z7043 u74 74),Z2147,Z2147⟩,⟨(R u63 Z3037 63),Z7757,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4480 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u76 Z1437 76),Z5671,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u48 Z2360 48),Z7189,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z706,(R Z4768 u72 72),Z706,Z706⟩,⟨Z1712,Z6200,Z1712,Z1712⟩,⟨Z2594,(R (R Z7407 u24 24) u88 88),Z2594,Z2594⟩,Z3572⟩,⟨⟨Z965,(R Z5118 u102 102),Z965,Z965⟩,⟨Z1933,Z6624,Z1933,Z1933⟩,⟨(R Z2800 u102 102),(R (R Z7561 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3774⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4228,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1283 u90 90),Z5362,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u124 Z3115 124),(R (R Z7825 u40 40) u108 108),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z406,Z4532,Z406,Z406⟩,⟨Z1499,Z5733,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7216 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3264⟩,⟨⟨(R u79 Z746 79),(R Z4802 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1772,(R (R Z6350 u24 24) u88 88),Z1772,Z1772⟩,⟨Z2654,(R (R (R Z7505 u24 24) u40 40) u88 88),Z2654,Z2654⟩,Z3633⟩,⟨⟨Z1005,Z5156,Z1005,Z1005⟩,⟨Z2007,(R (R Z6903 u24 24) u88 88),Z2007,Z2007⟩,⟨(R u127 Z2846 127),(R Z7605 u40 40),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4318,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1302 26),Z5411,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u48 Z2247 48),(R (R Z7111 u40 40) u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4596 u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1516,(R Z5802 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2529 113),(R Z7250 u40 40),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3321⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4869 u72 72) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1820,(R (R Z6386 u24 24) u88 88),Z1820,Z1820⟩,⟨(R u124 Z2691 124),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3675⟩,⟨⟨Z1058,Z5200,Z1058,Z1058⟩,⟨(R (R Z2081 u72 72) u112 112),(R (R Z6957 u24 24) u88 88),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨Z2899,(R Z7637 u94 94),Z2899,Z2899⟩,(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4126,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,Z5262,Z1121,Z1121⟩,⟨Z2135,(R Z7011 u108 108),Z2135,Z2135⟩,⟨Z2965,Z7739,Z2965,Z2965⟩⟩,⟨⟨Z267,Z4438,Z267,Z267⟩,⟨Z1392,Z5607,Z1392,Z1392⟩,⟨Z2344,(R (R Z7158 u74 74) u108 108),Z2344,Z2344⟩,Z3217⟩,⟨⟨(R u79 Z657 79),Z4684,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6148 u74 74),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2550 49),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3460⟩,⟨⟨(R Z915 u90 90),Z5078,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1911,Z6540,Z1911,Z1911⟩,⟨Z2755,(R (R (R Z7548 u24 24) u40 40) u88 88),Z2755,Z2755⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4178,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1179 u88 88),Z5300,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2151,(R (R Z7048 u74 74) u108 108),Z2151,Z2151⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7764,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4496,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1452,(R Z5708 u102 102),Z1452,Z1452⟩,⟨(R u48 Z2364 48),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4773 u72 72),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1735,Z6212,Z1735,Z1735⟩,⟨(R u49 Z2610 49),(R (R Z7437 u40 40) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨Z970,Z5131,Z970,Z970⟩,⟨Z1943,(R Z6648 u40 40),Z1943,Z1943⟩,⟨(R Z2804 u102 102),(R (R Z7565 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4244,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1289 26),Z5370,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2189,(R (R (R Z7094 u24 24) u74 74) u88 88),Z2189,Z2189⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z7843 u108 108),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4550,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,Z5742,Z1504,Z1504⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z7221,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z750 79),(R Z4838 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,(R (R (R Z6360 u24 24) u88 88) u94 94),Z1789,Z1789⟩,⟨Z2670,(R (R Z7509 u24 24) u88 88),Z2670,Z2670⟩,Z3641⟩,⟨⟨(R u68 Z1012 68),(R Z5160 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2016,(R (R Z6918 u24 24) u88 88),Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R (R Z7613 u40 40) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4332,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1306 26),Z5447,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2300,(R (R (R Z7121 u40 40) u74 74) u94 94),Z2300,Z2300⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z551 79),(R Z4604 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1520,Z5844,Z1520,Z1520⟩,⟨(R u113 Z2533 113),Z7256,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4888 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1840 u4 4) u40 40),(R (R Z6398 u24 24) u88 88),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R u49 Z2701 49),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3684⟩,⟨⟨Z1072,Z5205,Z1072,Z1072⟩,⟨Z2095,(R (R Z6985 u40 40) u94 94),Z2095,Z2095⟩,⟨(R Z2909 u88 88),(R Z7688 u94 94),(R Z2909 u88 88),(R Z2909 u88 88)⟩,(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5268 u102 102),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2139,(R Z7020 u40 40),Z2139,Z2139⟩,⟨(R u124 Z2992 124),Z7744,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z290,Z4450,Z290,Z290⟩,⟨(R u26 Z1396 26),Z5653,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u48 Z2349 48),(R (R Z7163 u74 74) u108 108),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R Z3226 u94 94)⟩,⟨⟨Z671,Z4726,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6178 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3495⟩,⟨⟨Z926,Z5082,Z926,Z926⟩,⟨(R Z1919 u102 102),Z6558,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2778,(R (R (R Z7552 u24 24) u88 88) u108 108),Z2778,Z2778⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4196,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u26 Z1236 26),Z5320,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2155,(R (R (R Z7082 u24 24) u74 74) u88 88),Z2155,Z2155⟩,⟨(R u127 Z3062 127),Z7774,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4516,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1471,(R Z5717 u102 102),Z1471,Z1471⟩,⟨Z2381,(R (R (R Z7208 u24 24) u40 40) u88 88),Z2381,Z2381⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z728 15),(R Z4777 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1758,Z6228,Z1758,Z1758⟩,⟨(R u113 Z2624 113),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3614⟩,⟨⟨Z985,Z5140,Z985,Z985⟩,⟨(R Z1948 u40 40),Z6672,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2814 63),(R Z7573 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3828⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z4266,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u26 Z1294 26),(R Z5383 u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2214 u47 47),(R (R Z7100 u40 40) u74 74),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z452 65),Z4564,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1508,(R Z5754 u102 102),Z1508,Z1508⟩,⟨(R u49 Z2510 49),Z7226,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z754 79),(R Z4851 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,(R (R Z6368 u24 24) u88 88),Z1800,Z1800⟩,⟨Z2680,(R (R (R Z7513 u24 24) u88 88) u94 94),Z2680,Z2680⟩,Z3649⟩,⟨⟨Z1025,Z5175,Z1025,Z1025⟩,⟨Z2027,(R (R Z6947 u24 24) u88 88),Z2027,Z2027⟩,⟨(R (R Z2883 u24 24) u40 40),Z7619,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4344,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1343,Z5466,Z1343,Z1343⟩,⟨(R Z2317 u47 47),(R (R Z7130 u40 40) u74 74),(R Z2317 u47 47),(R Z2317 u47 47)⟩,Z3195⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R Z4620 u102 102),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6046 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R Z7277 u40 40),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3380⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5058,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u68 Z1851 68),Z6414,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2719 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3699⟩,⟨⟨Z1081,(R Z5213 u102 102),Z1081,Z1081⟩,⟨Z2108,Z6992,Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R Z7694 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4016 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4152,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1141,(R Z5277 u102 102),Z1141,Z1141⟩,⟨Z2143,(R Z7029 u108 108),Z2143,Z2143⟩,⟨(R u124 Z3003 124),(R Z7752 u40 40),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4470,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u124 Z1427 124),Z5658,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2353,(R Z7169 u74 74),Z2353,Z2353⟩,(R u63 Z3232 63)⟩,⟨⟨Z691,(R Z4757 u72 72),Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6186,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2574 113),(R Z7389 u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3512⟩,⟨⟨Z952,Z5091,Z952,Z952⟩,⟨Z1929,Z6596,Z1929,Z1929⟩,⟨Z2790,(R (R (R Z7557 u24 24) u88 88) u108 108),Z2790,Z2790⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4210,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1273,Z5352,Z1273,Z1273⟩,⟨Z2168,(R (R (R Z7086 u24 24) u74 74) u88 88),Z2168,Z2168⟩,⟨(R u124 Z3106 124),Z7806,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z4520 u102 102),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R Z1494 u94 94),(R Z5722 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z7212 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z742 79),(R Z4783 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1762,(R (R Z6294 u24 24) u88 88),Z1762,Z1762⟩,⟨(R u113 Z2635 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3618⟩,⟨⟨Z998,Z5145,Z998,Z998⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R (R Z6887 u24 24) u74 74) u88 88),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u127 Z2834 127),(R Z7587 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R Z4280 u102 102),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u26 Z1298 26),Z5394,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2238 u108 108),(R Z7104 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3151 127)⟩,⟨⟨Z512,Z4580,Z512,Z512⟩,⟨(R u26 Z1512 26),(R Z5796 u102 102),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2525 113),Z7237,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4856 u72 72),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1814,(R (R (R Z6376 u24 24) u40 40) u88 88),Z1814,Z1814⟩,⟨Z2686,(R (R (R (R Z7517 u24 24) u88 88) u94 94) u108 108),Z2686,Z2686⟩,Z3665⟩,⟨⟨Z1051,Z5195,Z1051,Z1051⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R (R Z6952 u24 24) u40 40) u88 88),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2888,Z7631,Z2888,Z2888⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨Z247,Z4360,Z247,Z247⟩,⟨Z1366,Z5489,Z1366,Z1366⟩,⟨Z2327,(R Z7135 u74 74),Z2327,Z2327⟩,Z3200⟩,⟨⟨(R u15 Z622 15),Z4646,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),Z7291,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3397⟩,⟨⟨(R u26 Z875 26),Z5066,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u68 Z1860 68),(R Z6450 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2733 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3719⟩,⟨⟨Z1085,Z5240,Z1085,Z1085⟩,⟨Z2115,(R Z6996 u108 108),Z2115,Z2115⟩,⟨(R u113 Z2946 113),(R Z7706 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4030 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4048 u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1096,(R Z5259 u102 102),Z1096,Z1096⟩,⟨Z2131,Z7007,Z2131,Z2131⟩,⟨(R u113 Z2956 113),(R (R Z7723 u94 94) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z261,Z4432,Z261,Z261⟩,⟨Z1382,(R Z5599 u102 102),Z1382,Z1382⟩,⟨Z2341,(R (R Z7147 u74 74) u108 108),Z2341,Z2341⟩,Z3211⟩,⟨⟨(R u79 Z647 79),Z4672,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),(R Z6118 u74 74),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3452⟩,⟨⟨(R Z912 u90 90),Z5075,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1885,(R Z6518 u94 94),Z1885,Z1885⟩,⟨(R u113 Z2745 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4164,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1171,Z5289,Z1171,Z1171⟩,⟨Z2148,(R Z7044 u74 74),Z2148,Z2148⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7758,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4482,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R Z5673 u102 102),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u48 Z2361 48),(R Z7195 u40 40),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 Z3248 127)⟩,⟨⟨Z712,(R Z4769 u72 72),Z712,Z712⟩,⟨Z1723,Z6204,Z1723,Z1723⟩,⟨(R u49 Z2597 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩,⟨⟨Z966,Z5120,Z966,Z966⟩,⟨Z1934,(R Z6632 u40 40),Z1934,Z1934⟩,⟨Z2801,(R (R Z7562 u24 24) u88 88),Z2801,Z2801⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4232,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1285 u90 90),Z5363,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R (R Z7091 u24 24) u74 74) u88 88),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u124 (R Z3118 u108 108) 124),(R (R Z7826 u40 40) u108 108),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4536,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1501 26),Z5735,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7218,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z747 79),(R Z4806 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,(R (R Z6352 u24 24) u88 88),Z1783,Z1783⟩,⟨Z2660,(R (R Z7506 u24 24) u88 88),Z2660,Z2660⟩,Z3635⟩,⟨⟨(R u68 Z1006 68),(R Z5157 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2009,(R Z6906 u94 94),Z2009,Z2009⟩,⟨(R u127 Z2847 127),Z7608,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4322,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1303 26),Z5416,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u48 Z2253 48),(R Z7112 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4598 u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1517 26),(R Z5810 u102 102),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2530 113),Z7251,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3324⟩,⟨⟨(R u79 Z787 79),(R (R Z4875 u72 72) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1821,(R (R Z6388 u24 24) u88 88),Z1821,Z1821⟩,⟨(R u124 Z2693 124),(R (R Z7522 u24 24) u88 88),(R u124 Z2693 124),(R u124 Z2693 124)⟩,Z3680⟩,⟨⟨Z1059,Z5201,Z1059,Z1059⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R Z6958 u24 24) u88 88),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨Z2906,(R (R Z7638 u94 94) u108 108),Z2906,Z2906⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5263,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2136,Z7012,Z2136,Z2136⟩,⟨Z2971,(R Z7741 u40 40),Z2971,Z2971⟩⟩,⟨⟨Z270,Z4440,Z270,Z270⟩,⟨Z1393,Z5610,Z1393,Z1393⟩,⟨Z2345,(R Z7159 u74 74),Z2345,Z2345⟩,Z3220⟩,⟨⟨(R u79 Z658 79),Z4692,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6164 u74 74),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2551 49),(R (R Z7316 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3465⟩,⟨⟨Z917,(R Z5079 u102 102),Z917,Z917⟩,⟨Z1912,(R Z6544 u40 40),Z1912,Z1912⟩,⟨Z2767,(R (R (R Z7549 u24 24) u40 40) u88 88),Z2767,Z2767⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4186,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1180 u88 88),Z5304,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2152,(R (R (R Z7054 u24 24) u74 74) u88 88),Z2152,Z2152⟩,⟨(R u127 Z3056 127),Z7765,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4502,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1464,Z5709,Z1464,Z1464⟩,⟨Z2367,(R (R Z7205 u24 24) u88 88),Z2367,Z2367⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4774 u72 72),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1736,(R Z6216 u108 108),Z1736,Z1736⟩,⟨(R u113 Z2621 113),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3593⟩,⟨⟨Z972,Z5137,Z972,Z972⟩,⟨Z1944,(R Z6652 u40 40),Z1944,Z1944⟩,⟨(R Z2805 u102 102),(R (R Z7566 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4250,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1290 26),Z5372,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2191,(R Z7097 u74 74),Z2191,Z2191⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z7844 u108 108),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4552,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1505 26),Z5744,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7222 u108 108),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z751 79),(R Z4842 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R (R Z6362 u24 24) u88 88),Z1796,Z1796⟩,⟨(R Z2671 u60 60),(R (R Z7510 u24 24) u88 88),(R Z2671 u60 60),(R Z2671 u60 60)⟩,Z3642⟩,⟨⟨(R u68 Z1016 68),(R Z5162 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2022,Z6928,Z2022,Z2022⟩,⟨Z2855,(R Z7614 u40 40),Z2855,Z2855⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4334 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1307 26),(R Z5455 u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2303,(R (R Z7122 u74 74) u94 94),Z2303,Z2303⟩,Z3175⟩,⟨⟨(R u79 Z556 79),(R Z4610 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5846,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),(R Z7260 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3341⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4893 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1845,(R (R Z6400 u24 24) u88 88),Z1845,Z1845⟩,⟨(R u49 Z2706 49),(R (R Z7527 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩,⟨⟨Z1074,Z5207,Z1074,Z1074⟩,⟨Z2096,(R Z6986 u94 94),Z2096,Z2096⟩,⟨(R Z2910 u88 88),(R (R Z7690 u40 40) u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1127 u94 94),Z5270,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2140,Z7025,Z2140,Z2140⟩,⟨(R u124 Z2994 124),Z7746,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R Z294 u72 72),Z4458,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1399,(R Z5654 u102 102),Z1399,Z1399⟩,⟨(R u48 Z2350 48),(R (R Z7164 u74 74) u108 108),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R Z3227 u94 94)⟩,⟨⟨Z688,Z4728,Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6180 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),(R (R Z7346 u40 40) u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3496⟩,⟨⟨Z941,Z5083,Z941,Z941⟩,⟨(R Z1920 u102 102),Z6564,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2781,(R (R Z7553 u24 24) u88 88),Z2781,Z2781⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4202,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u26 Z1238 26),Z5341,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2156,(R (R (R Z7083 u24 24) u74 74) u88 88),Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R Z7789 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4517 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1490,(R Z5718 u102 102),Z1490,Z1490⟩,⟨Z2384,(R (R Z7209 u24 24) u88 88),Z2384,Z2384⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z732 15),(R Z4778 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1759 u102 102),Z6232,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2632 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3615⟩,⟨⟨(R (R Z991 u4 4) u24 24),Z5141,(R (R Z991 u4 4) u24 24),(R (R Z991 u4 4) u24 24)⟩,⟨Z1977,(R Z6676 u108 108),Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z7577,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z4270,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R u26 Z1295 26),(R Z5385 u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2231,(R Z7101 u74 74),Z2231,Z2231⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z455 u74 74),Z4568,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1509,(R Z5760 u102 102),Z1509,Z1509⟩,⟨(R u49 Z2511 49),(R Z7227 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z757 79),(R Z4852 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R (R Z6370 u24 24) u88 88),Z1808,Z1808⟩,⟨(R u124 Z2681 124),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u124 Z2681 124),(R u124 Z2681 124)⟩,Z3651⟩,⟨⟨Z1044,Z5177,Z1044,Z1044⟩,⟨Z2028,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2028,Z2028⟩,⟨(R (R Z2884 u24 24) u40 40),Z7622,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4346,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1355,(R Z5474 u102 102),Z1355,Z1355⟩,⟨(R Z2318 u47 47),(R Z7131 u74 74),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3196⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4624,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6064,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),Z7279,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5062,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u68 Z1854 68),Z6428,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2727 113),(R (R (R Z7532 u24 24) u40 40) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3703⟩,⟨⟨Z1082,Z5215,Z1082,Z1082⟩,⟨Z2110,Z6993,Z2110,Z2110⟩,⟨(R u49 Z2932 49),(R Z7697 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4154 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1142,(R Z5278 u102 102),Z1142,Z1142⟩,⟨Z2144,Z7032,Z2144,Z2144⟩,⟨(R u124 Z3005 124),(R Z7753 u40 40),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R Z298 u102 102),Z4472,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u76 Z1428 76),Z5660,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2355,(R (R Z7174 u24 24) u88 88),Z2355,Z2355⟩,(R u63 Z3234 63)⟩,⟨⟨Z692,(R (R Z4759 u72 72) u102 102),Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6190 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3517⟩,⟨⟨Z960,(R Z5093 u102 102),Z960,Z960⟩,⟨Z1930,Z6598,Z1930,Z1930⟩,⟨Z2792,(R (R (R Z7558 u24 24) u88 88) u108 108),Z2792,Z2792⟩,Z3769⟩⟩,⟨⟨⟨Z88,Z4216,Z88,Z88⟩,⟨Z1274,(R Z5354 u102 102),Z1274,Z1274⟩,⟨Z2170,(R (R (R Z7087 u24 24) u74 74) u88 88),Z2170,Z2170⟩,⟨(R u124 Z3108 124),(R Z7808 u108 108),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4524,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1495 u94 94),(R Z5724 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2397 u112 112),(R (R Z7213 u24 24) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z743 79),(R (R Z4790 u72 72) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1763 u102 102),Z6298,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2636 113),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3619⟩,⟨⟨(R u68 Z999 68),Z5147,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z6890 u74 74) u94 94),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z2837 127),(R Z7598 u40 40),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3842⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z4292,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u26 Z1299 26),Z5400,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2240 u108 108),(R Z7106 u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z524 15),Z4588,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1513 26),(R Z5797 u102 102),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2526 113),(R (R Z7241 u40 40) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3317⟩,⟨⟨(R u15 Z766 15),(R Z4858 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1815,(R (R Z6378 u24 24) u88 88),Z1815,Z1815⟩,⟨(R u124 Z2687 124),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u124 Z2687 124),(R u124 Z2687 124)⟩,Z3670⟩,⟨⟨Z1052,Z5196,Z1052,Z1052⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z6954 u24 24) u88 88) u108 108),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨Z2891,(R Z7633 u94 94),Z2891,Z2891⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨Z249,Z4366,Z249,Z249⟩,⟨Z1369,Z5491,Z1369,Z1369⟩,⟨Z2328,(R Z7136 u74 74),Z2328,Z2328⟩,Z3201⟩,⟨⟨(R u15 Z631 15),Z4648,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1606,Z6096,Z1606,Z1606⟩,⟨(R u49 Z2543 49),(R (R Z7293 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3399⟩,⟨⟨(R u26 Z878 26),Z5068,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u68 Z1863 68),Z6454,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2738 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3721⟩,⟨⟨Z1086,Z5244,Z1086,Z1086⟩,⟨Z2116,Z6997,Z2116,Z2116⟩,⟨(R u113 Z2947 113),(R (R Z7707 u94 94) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4032 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4122,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z5260,Z1108,Z1108⟩,⟨Z2133,(R Z7009 u40 40),Z2133,Z2133⟩,⟨(R u113 Z2958 113),(R (R Z7724 u94 94) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z262,(R Z4434 u102 102),Z262,Z262⟩,⟨Z1388,Z5601,Z1388,Z1388⟩,⟨Z2342,(R (R (R Z7153 u40 40) u74 74) u108 108),Z2342,Z2342⟩,Z3214⟩,⟨⟨(R u79 Z648 79),Z4676,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),(R Z6120 u74 74),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2548 49),(R (R Z7311 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3456⟩,⟨⟨Z913,Z5076,Z913,Z913⟩,⟨Z1894,(R Z6522 u94 94),Z1894,Z1894⟩,⟨Z2750,(R (R (R Z7546 u24 24) u40 40) u88 88),Z2750,Z2750⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4166,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1176 u88 88),Z5295,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2149,(R (R Z7046 u40 40) u74 74),Z2149,Z2149⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7759 u108 108),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4488,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u124 (R u76 Z1440 76) 124),(R Z5679 u102 102),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨(R u48 Z2362 48),(R (R Z7202 u24 24) u88 88),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4771 u72 72),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1733,(R Z6206 u40 40),Z1733,Z1733⟩,⟨(R u49 Z2598 49),(R Z7416 u40 40),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3577⟩,⟨⟨Z967,Z5127,Z967,Z967⟩,⟨Z1941,(R (R Z6636 u40 40) u108 108),Z1941,Z1941⟩,⟨(R Z2802 u102 102),(R (R Z7563 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4234,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1286 u90 90),(R Z5364 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R (R Z7092 u24 24) u74 74) u88 88),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u124 Z3119 124),(R Z7835 u108 108),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4542,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1502,Z5737,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7219,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z748 79),(R Z4827 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1786,(R (R Z6354 u24 24) u88 88),Z1786,Z1786⟩,⟨Z2666,(R (R (R Z7507 u24 24) u88 88) u108 108),Z2666,Z2666⟩,Z3637⟩,⟨⟨(R u68 Z1010 68),(R Z5158 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2010,Z6908,Z2010,Z2010⟩,⟨(R u127 Z2849 127),Z7611,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4326,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1304 26),Z5436,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z7113 u74 74) u108 108),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4600 u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1518 26),Z5822,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2531 113),Z7254,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4882 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1826,(R (R Z6390 u24 24) u88 88),Z1826,Z1826⟩,⟨Z2696,(R (R Z7523 u24 24) u88 88),Z2696,Z2696⟩,Z3682⟩,⟨⟨Z1070,Z5202,Z1070,Z1070⟩,⟨Z2083,(R Z6983 u94 94),Z2083,Z2083⟩,⟨(R Z2907 u88 88),(R Z7642 u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5265,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2137,Z7014,Z2137,Z2137⟩,⟨(R u26 Z2984 26),Z7742,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z272,Z4444,Z272,Z272⟩,⟨Z1394,(R Z5618 u102 102),Z1394,Z1394⟩,⟨Z2347,(R Z7161 u74 74),Z2347,Z2347⟩,Z3224⟩,⟨⟨(R u79 Z659 79),Z4698,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1657 u88 88),(R Z6168 u74 74),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2568 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3488⟩,⟨⟨Z922,Z5080,Z922,Z922⟩,⟨Z1913,Z6548,Z1913,Z1913⟩,⟨Z2773,(R (R (R Z7550 u24 24) u40 40) u88 88),Z2773,Z2773⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4188,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,Z5306,Z1181,Z1181⟩,⟨Z2153,(R (R Z7063 u74 74) u108 108),Z2153,Z2153⟩,⟨(R u127 Z3057 127),Z7766,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4510,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1465,Z5710,Z1465,Z1465⟩,⟨Z2368,(R (R Z7206 u24 24) u88 88),Z2368,Z2368⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4775 u72 72) u102 102),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1752,Z6220,Z1752,Z1752⟩,⟨(R u113 Z2622 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3595⟩,⟨⟨Z974,Z5138,Z974,Z974⟩,⟨(R Z1945 u40 40),(R Z6656 u108 108),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2806,(R Z7567 u94 94),Z2806,Z2806⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4254,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1291 26),Z5375,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2211 u47 47),(R Z7098 u74 74),(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u124 (R Z3123 u108 108) 124)⟩,⟨⟨(R u65 Z449 65),(R Z4556 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1506 26),Z5746,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z7223,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z752 79),(R Z4849 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,(R (R Z6364 u24 24) u88 88),Z1797,Z1797⟩,⟨(R u124 Z2678 124),(R (R Z7511 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3644⟩,⟨⟨(R Z1018 u88 88),(R Z5164 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2024,(R (R Z6932 u24 24) u88 88),Z2024,Z2024⟩,⟨Z2859,(R Z7615 u40 40),Z2859,Z2859⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4336 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1308 26),Z5457,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2304,(R (R (R Z7123 u74 74) u94 94) u108 108),Z2304,Z2304⟩,Z3177⟩,⟨⟨(R u79 Z557 79),(R Z4612 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5851,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z7261,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4897 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u68 Z1848 68),(R Z6406 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2707 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3688⟩,⟨⟨Z1075,Z5211,Z1075,Z1075⟩,⟨Z2105,(R (R Z6987 u94 94) u108 108),Z2105,Z2105⟩,⟨(R Z2911 u88 88),(R Z7691 u94 94),(R Z2911 u88 88),(R Z2911 u88 88)⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5274,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2141,Z7026,Z2141,Z2141⟩,⟨Z2997,(R (R Z7749 u40 40) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4460,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u26 Z1405 26),Z5655,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u48 Z2351 48),(R (R Z7165 u74 74) u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R Z3228 u94 94)⟩,⟨⟨Z689,(R Z4751 u72 72),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6182,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z7348 u94 94) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3498⟩,⟨⟨Z943,Z5085,Z943,Z943⟩,⟨(R Z1922 u102 102),Z6568,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2783,(R (R Z7555 u24 24) u88 88),Z2783,Z2783⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4204,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z1239 26),(R Z5343 u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2159,(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),Z2159,Z2159⟩,⟨(R u124 Z3099 124),(R Z7799 u40 40),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4518 u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1491,(R Z5719 u102 102),Z1491,Z1491⟩,⟨Z2393,(R (R (R Z7210 u24 24) u88 88) u108 108),Z2393,Z2393⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z735 15),(R Z4779 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1760 u102 102),(R (R Z6238 u24 24) u88 88),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2633 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3616⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z5142,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6684 u108 108),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u63 Z2820 63),(R (R Z7581 u40 40) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4272,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u26 Z1296 26),(R Z5387 u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2236 u108 108),(R (R Z7102 u74 74) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3138 63)⟩,⟨⟨(R u26 Z478 26),Z4572,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1510,Z5767,Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z7231 u40 40),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u15 Z760 15),(R Z4853 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,(R (R Z6372 u24 24) u88 88),Z1812,Z1812⟩,⟨(R u124 Z2682 124),(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3654⟩,⟨⟨Z1046,Z5178,Z1046,Z1046⟩,⟨Z2029,(R (R Z6949 u24 24) u88 88),Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7626 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3930⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4350,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1356,Z5481,Z1356,Z1356⟩,⟨(R Z2319 u47 47),(R (R Z7132 u74 74) u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3197⟩,⟨⟨Z618,Z4630,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6072,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R Z7284 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3394⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5064 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1856,Z6438,Z1856,Z1856⟩,⟨(R u113 Z2731 113),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3708⟩,⟨⟨Z1083,Z5221,Z1083,Z1083⟩,⟨Z2112,(R Z6994 u40 40),Z2112,Z2112⟩,⟨(R u113 Z2940 113),(R (R Z7700 u94 94) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4155 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1153 u24 24),(R Z5280 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2145,(R (R (R Z7039 u24 24) u74 74) u88 88),Z2145,Z2145⟩,⟨(R Z3016 u90 90),(R Z7754 u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4476,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u124 Z1429 124),Z5662,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2358,(R Z7183 u108 108),Z2358,Z2358⟩,(R u63 Z3238 63)⟩,⟨⟨Z694,(R Z4761 u72 72),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6194,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3524⟩,⟨⟨Z961,Z5095,Z961,Z961⟩,⟨Z1931,(R Z6604 u40 40),Z1931,Z1931⟩,⟨Z2794,(R (R (R Z7559 u24 24) u88 88) u108 108),Z2794,Z2794⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4220 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1280,Z5356,Z1280,Z1280⟩,⟨Z2179,(R (R (R (R Z7088 u24 24) u40 40) u74 74) u88 88),Z2179,Z2179⟩,⟨(R u124 Z3110 124),(R Z7810 u108 108),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4528,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R Z1496 u94 94),Z5729,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7214 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z744 79),(R Z4792 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z6302,Z1765,Z1765⟩,⟨Z2645,(R (R Z7502 u24 24) u88 88),Z2645,Z2645⟩,Z3620⟩,⟨⟨Z1000,(R Z5148 u102 102),Z1000,Z1000⟩,⟨Z2004,(R Z6892 u74 74),Z2004,Z2004⟩,⟨(R u127 Z2840 127),Z7601,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3847⟩⟩,⟨⟨⟨Z194,Z4302,Z194,Z194⟩,⟨(R u26 Z1300 26),Z5405,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2241,(R (R Z7107 u74 74) u94 94),Z2241,Z2241⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z531 15),(R Z4592 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1514,(R Z5799 u102 102),Z1514,Z1514⟩,⟨(R u113 Z2527 113),(R (R Z7243 u94 94) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3318⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4861 u72 72),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1817,(R (R Z6380 u24 24) u88 88),Z1817,Z1817⟩,⟨(R u124 Z2688 124),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3671⟩,⟨⟨Z1053,Z5197,Z1053,Z1053⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z6955 u24 24) u88 88),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2896,(R Z7634 u94 94),Z2896,Z2896⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨Z251,Z4422,Z251,Z251⟩,⟨Z1370,Z5493,Z1370,Z1370⟩,⟨Z2329,(R (R Z7140 u74 74) u108 108),Z2329,Z2329⟩,Z3203⟩,⟨⟨(R u15 Z634 15),Z4652,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),(R Z6104 u74 74),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2544 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3417⟩,⟨⟨Z887,Z5070,Z887,Z887⟩,⟨(R Z1865 u108 108),(R Z6468 u40 40),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2739 113),(R (R (R Z7539 u24 24) u40 40) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3725⟩,⟨⟨Z1093,Z5247,Z1093,Z1093⟩,⟨Z2122,Z6999,Z2122,Z2122⟩,⟨(R u113 Z2952 113),(R (R Z7714 u40 40) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4038 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23638 ok23638)
