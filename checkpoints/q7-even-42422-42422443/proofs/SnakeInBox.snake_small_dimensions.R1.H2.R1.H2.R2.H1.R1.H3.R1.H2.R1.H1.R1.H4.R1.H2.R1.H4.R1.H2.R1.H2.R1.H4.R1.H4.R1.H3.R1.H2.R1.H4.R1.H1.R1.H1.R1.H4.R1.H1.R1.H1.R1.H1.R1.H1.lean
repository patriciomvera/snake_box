import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050873) (lf 828760197098258440) (lf 57349)) (node (lf 8117414157133615939732) (lf 13825761358) (lf 891816092660973628) (lf 8117414157133615939732)) (node (lf 1564735) (lf 138552156323880) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 14966784012) (lf 7852564549) (lf 7852564549))) (node (node (lf 9739988966106397196292) (lf 3359023) (lf 108863999754252) (lf 9739988966106397196292)) (node (lf 98967120789636) (lf 1135030264486920288) (lf 98967120789636) (lf 98967120789636)) (node (lf 8634058124478226456770) (lf 16644669560) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1639371844329750628) (lf 990882084351082532) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 87970662170760) (lf 3277149) (lf 8117459186528457113620) (lf 87970662170760)) (node (lf 32439284424723) (lf 10201071640) (lf 32439284424723) (lf 32439284424723)) (node (lf 12617996332616565440534) (lf 136353133035584) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13724936103172250566708) (lf 12819300420) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14429905047) (lf 89619861864464) (lf 101166210711590) (lf 14429905047)) (node (lf 135802102669463) (lf 9150422815860589019164) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853197) (lf 9298122896727891165262) (lf 14832853197) (lf 14832853197)) (node (lf 16980599019) (lf 1004423676739420234) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1138823) (lf 3211529) (lf 7453331357280361742344) (lf 1138823)) (node (lf 1319055) (lf 963869282075574307) (lf 108864000065606) (lf 1319055)) (node (lf 614467) (lf 13691682868) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 134153237331980) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803498022609028) (lf 3522875) (lf 1044956066809085964) (lf 900803498022609028)) (node (lf 88859811120682653817520134) (lf 1008885487810969616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 136355548954736) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 105014501081126) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 3309929) (lf 9002758795676143108132) (lf 14161207443)) (node (lf 1482805) (lf 1008889885857677336) (lf 1482805) (lf 1482805)) (node (lf 14430052505) (lf 117661436018774) (lf 14430052505) (lf 14430052505)) (node (lf 16443547829) (lf 103358656929852) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715631349909) (lf 1135014318682636312) (lf 9002812842170206535722) (lf 101715631349909)) (node (lf 1116994424628740248) (lf 1135017067730141212) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1826911) (lf 122606687084582) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 122610311331932) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630618117) (lf 3326229) (lf 1098953083654602760) (lf 4630618117)) (node (lf 4362346525) (lf 13691846819) (lf 990895278289092668) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 136351656640566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 81370236354580) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 15944059559947) (lf 3211591) (lf 6936741465019331723284) (lf 15944059559947)) (node (lf 10994736874783047434250) (lf 112163608985616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 184725470445646) (lf 8265069185507607035956) (lf 184725470445646) (lf 184725470445646)) (node (lf 16175194345) (lf 105015709876266) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182836931263069331460) (lf 3277173) (lf 945857087824085028) (lf 10182836931263069331460)) (node (lf 103915996995733) (lf 9298140881439586730008) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133398278171) (lf 1008926176720978010) (lf 51133398278171) (lf 51133398278171)) (node (lf 9150697582724241866934) (lf 1099000917242314812) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 8117477213021594533930) (lf 10537361555)) (node (lf 138001394393243) (lf 9298239962830412316700) (lf 138001394393243) (lf 138001394393243)) (node (lf 876645) (lf 101164197077000) (lf 876645) (lf 876645)) (node (lf 1153060609204125884) (lf 74771354189832) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 1098968476816801804) (lf 4765048839)) (node (lf 319523) (lf 123158994116704) (lf 1098981670956924988) (lf 319523)) (node (lf 127556839325832) (lf 16107044928) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449976939) (lf 860280998322323492) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745239183) (lf 3342673) (lf 1044936278552674324) (lf 11745239183)) (node (lf 11745452199) (lf 9150593946049359642640) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 1135019268766662714) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 1004406082942500914) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 3539325) (lf 8560280132286187012132) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 13691486236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029675162) (lf 1080981572004216918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114409) (lf 7248535620) (lf 16712114409) (lf 16712114409))) (node (node (lf 51129505521685) (lf 12080930868) (lf 909824986230325298) (lf 51129505521685)) (node (lf 68723570860061) (lf 819754091852234792) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 1044957718224109576) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 6936714436824497684488) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 90119) (lf 17249018081) (lf 801715507710803976) (lf 90119)) (node (lf 270363) (lf 14631329882) (lf 1044938479991849020) (lf 270363)) (node (lf 516143) (lf 98967723868206) (lf 516143) (lf 516143)) (node (lf 15638241445) (lf 4563918860) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740061028098951421956) (lf 3162419) (lf 12348915724) (lf 9740061028098951421956)) (node (lf 1026919682161262724) (lf 8264825971336519286800) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058124478159274122) (lf 131955220676686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 90167202013220) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 3408225) (lf 9002920916466635718676) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 119856968712216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16577650887) (lf 1135020364117164096) (lf 16577650887) (lf 16577650887)) (node (lf 16980549875) (lf 111063493705802) (lf 16980549875) (lf 16980549875))) (node (node (lf 18143619751945) (lf 1008895936393117712) (lf 846767996659007526) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 927827290380304412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733389981) (lf 9150566962934502342742) (lf 121510733389981) (lf 121510733389981)) (node (lf 16846315707) (lf 122609103372362) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1204363) (lf 3178765) (lf 846751503984590856) (lf 1204363)) (node (lf 1269903) (lf 927841589735833654) (lf 1044950574619754578) (lf 1269903)) (node (lf 1728707) (lf 123157382692916) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1004392886789505044) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3408193) (lf 134148204101644) (lf 2885787659)) (node (lf 819750800901554310) (lf 9664200720) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532717255) (lf 109963242897460) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 909832139229970470) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 765702101170208804) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 927851484602286104) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843353) (lf 136353133691000) (lf 1843353) (lf 1843353)) (node (lf 8121147479) (lf 1004411581171810364) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 878297595318222876) (lf 1044936280029069354) (lf 12416393365)) (node (lf 33539064487979) (lf 1008918477186793500) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 122609103093823) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 1099005860212703327) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000343173) (lf 3473689) (lf 846758097832804364) (lf 10000343173)) (node (lf 6509830169) (lf 119860190797914) (lf 8560181066288524214332) (lf 6509830169)) (node (lf 113812943986823) (lf 113262180548666) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835915977) (lf 1004418175557320724) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1206980094371930122) (lf 3342663) (lf 9002776801278559600660) (lf 1206980094371930122)) (node (lf 129204361715851) (lf 1080973871396290576) (lf 129204361715851) (lf 129204361715851)) (node (lf 184725470445584) (lf 927851486615552054) (lf 184725470445584) (lf 184725470445584)) (node (lf 7986913395) (lf 93464864260138) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 3408249) (lf 1098979475154960420) (lf 99516339626131)) (node (lf 134702322573461) (lf 9298239960631389061144) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626072694811) (lf 1117015866312949856) (lf 67626072694811) (lf 67626072694811)) (node (lf 1693423836756623476) (lf 111063492804676) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12550627475) (lf 1135014318951071772) (lf 846777896961278002) (lf 12550627475)) (node (lf 138001260044443) (lf 12214255656) (lf 138001260044443) (lf 138001260044443)) (node (lf 843843) (lf 860290892048072712) (lf 843843) (lf 843843)) (node (lf 974959) (lf 1044909887320064008) (lf 974959) (lf 974959)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 101166478606348) (lf 13355786375)) (node (lf 1368227) (lf 963883580894396494) (lf 120953527566404) (lf 1368227)) (node (lf 58829174300683) (lf 13826064462) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960523) (lf 105015709827108) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745222791) (lf 3293523) (lf 7305757411287486660628) (lf 11745222791)) (node (lf 16040452263) (lf 702645109048705048) (lf 16040452263) (lf 16040452263)) (node (lf 16443482323) (lf 9298239979323086733370) (lf 16443482323) (lf 16443482323)) (node (lf 16309182643) (lf 1004411580500721714) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838675991) (lf 3441023) (lf 6936741474914936373286) (lf 5838675991)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 68725987057755) (lf 1080983771027472474) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 134155384815684) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569877) (lf 12214362166) (lf 97863783186482) (lf 51131384569877)) (node (lf 68723570810909) (lf 113254932676648) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 1099000913752653832) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 6272640657369000624136) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 891813890416492552) (lf 548875)) (node (lf 221199) (lf 16644333688) (lf 111063023042628) (lf 221199)) (node (lf 1441187619047702560) (lf 13423198254) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7449944167) (lf 122608834625548) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432581) (lf 3359031) (lf 103361341259788) (lf 84122371432581)) (node (lf 56628003282983) (lf 900805697044971536) (lf 56628003282983) (lf 56628003282983)) (node (lf 14765629642) (lf 123159664394326) (lf 14765629642) (lf 14765629642)) (node (lf 7584210991) (lf 860280998456541222) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422773267) (lf 3539297) (lf 1098959680724369428) (lf 3422773267)) (node (lf 133603213615283) (lf 138548666662936) (lf 133603213615283) (lf 133603213615283)) (node (lf 1843415) (lf 1008926169741606976) (lf 1843415) (lf 1843415)) (node (lf 16980582645) (lf 127555697705023) (lf 16980582645) (lf 16980582645))) (node (node (lf 1261025489527685128) (lf 878287699444989976) (lf 1098969576328691750) (lf 1261025489527685128)) (node (lf 9076653868811560468630) (lf 1116978477548437532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218701) (lf 9298167937122211463254) (lf 139103322218701) (lf 139103322218701)) (node (lf 9298289549712696230074) (lf 1044957723190165586) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 990866690986770440) (lf 7158066364012550996100)) (node (lf 1564823) (lf 102265520652346) (lf 120958627971164) (lf 1564823)) (node (lf 1459221259480481796) (lf 102266795671606) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 1004396185324437524) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033385995) (lf 3547567) (lf 738671707312914452) (lf 5033385995)) (node (lf 22542605918217) (lf 131951059927056) (lf 22542605918217) (lf 22542605918217)) (node (lf 999912930287337614) (lf 1080973873812209716) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 1004423674323501094) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496389) (lf 3211631) (lf 828760198977306660) (lf 15944596496389)) (node (lf 64325524299813) (lf 963882480644571160) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711950537) (lf 1008919579651211342) (lf 16711950537) (lf 16711950537)) (node (lf 7986667575) (lf 990895278490615868) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393353) (lf 878304192388087836) (lf 8117414162626811232298) (lf 12416393353)) (node (lf 67623924949035) (lf 7896134290838605381660) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 12818677855) (lf 1827023) (lf 1827023)) (node (lf 141304224719037) (lf 134155384815724) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1105927) (lf 3391773) (lf 1098959680723648524) (lf 1105927)) (node (lf 10805813401) (lf 136352865214584) (lf 9002920938456868274236) (lf 10805813401)) (node (lf 7896134315035445444742) (lf 136351925076026) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 105013293449236) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3154255887) (lf 3260747) (lf 8117369114535909539860) (lf 3154255887)) (node (lf 1053944578863022218) (lf 981896878617214992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026183699) (lf 8855401025763917086774) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896979) (lf 1004423674591936554) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516339658901) (lf 3506553) (lf 8117414159328276348964) (lf 99516339658901)) (node (lf 101716973625493) (lf 112160655343644) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003542139083) (lf 1135043458961997944) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554793) (lf 115455096930372) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698373275) (lf 13422100515) (lf 1098979476094484530) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 1671208) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 74773166587912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 828743704423596040) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 101167015542796) (lf 13355901063)) (node (lf 29139809902597) (lf 1135020368882270286) (lf 1099005860212736104) (lf 29139809902597)) (node (lf 12175328519691862294538) (lf 16107765872) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 105014366863396) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 3490135) (lf 8560136008302017871892) (lf 9346855575561)) (node (lf 1425552) (lf 8264843990133075312664) (lf 1425552) (lf 1425552)) (node (lf 1810581) (lf 123158724870208) (lf 1810581) (lf 1810581)) (node (lf 68727597867109) (lf 1044932977064665138) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893331) (lf 1335363) (lf 801732000385220646) (lf 10268893331)) (node (lf 11437512784544503578662) (lf 810733699129049116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1567320846489067610) (lf 1117015866581385312) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056315) (lf 990900776048754758) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 1335360) (lf 8560235103986494619698) (lf 121506572230805)) (node (lf 139100906021021) (lf 117661166649384) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 90166329114636) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 747672312182259720) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 101164197445640) (lf 1138821)) (node (lf 778263) (lf 1008913530592428078) (lf 12348915780) (lf 778263)) (node (lf 1441222253865320480) (lf 100067638165556) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7449927751) (lf 127558314950668) (lf 7449927751) (lf 7449927751))) (node (node (lf 684626317392527492) (lf 3359035) (lf 120952453627916) (lf 684626317392527492)) (node (lf 56628540203047) (lf 9664004112) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 138553095848026) (lf 5302214727) (lf 5302214727)) (node (lf 7449927727) (lf 105015709843494) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 3342691) (lf 6936723459416915230756) (lf 10403094675)) (node (lf 8929061901273753084066) (lf 109961363849240) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101255881) (lf 1117024657037197376) (lf 15101255881) (lf 15101255881)) (node (lf 16712114357) (lf 12819300460) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715094462601) (lf 112161126023192) (lf 828760199379959850) (lf 101715094462601)) (node (lf 136901614280857) (lf 981894680399265820) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832738461) (lf 122604673818632) (lf 14832738461) (lf 14832738461)) (node (lf 68727732019261) (lf 1099000918718709842) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 9002956938666584981512) (lf 2483101701)) (node (lf 8191210140627507527822) (lf 1135014320964337722) (lf 134152767570028) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 113261912113206) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500754985) (lf 860290892853379092) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476885643) (lf 3260741) (lf 6936723450620822208532) (lf 11476885643)) (node (lf 1333088032240467976) (lf 109960826978320) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7584096335) (lf 1008918478797406260) (lf 7584096335) (lf 7584096335)) (node (lf 70926084186217) (lf 1098983323579875366) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10182728842672787832836) (lf 3539313) (lf 846777896021753892) (lf 10182728842672787832836)) (node (lf 101716973740197) (lf 7896134288639582126104) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117015867253129368) (lf 981902379933450326) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16577880279) (lf 103361341284412) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 927848736091652124) (lf 909820588183814186) (lf 6107144219)) (node (lf 103916399648923) (lf 8043744272225569259548) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821469) (lf 1004392885984198664) (lf 17248821469) (lf 17248821469)) (node (lf 1153060609606975676) (lf 765686706262343688) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 101166075904012) (lf 4764803079)) (node (lf 15100813465) (lf 119860459233370) (lf 990895279363031100) (lf 15100813465)) (node (lf 15638012103) (lf 13825065024) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129425608) (lf 1098959680724262932) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5301723143) (lf 3211601) (lf 101165002424340) (lf 5301723143)) (node (lf 61026049810471) (lf 1135019265948090384) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668770955282) (lf 1008908577555349562) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896691) (lf 1099000916034355242) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147957909) (lf 3375485) (lf 891802890871013412) (lf 12147957909)) (node (lf 134702859460773) (lf 98966515908636) (lf 134702859460773) (lf 134702859460773)) (node (lf 120410684874907) (lf 1080977173957705806) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130745) (lf 127556167467076) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537051025429) (lf 117653516083240) (lf 8117414167024857743410) (lf 33537051025429)) (node (lf 35738222026781) (lf 15033172008) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 1004418174752014344) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 666607518889443336) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13745036271623) (lf 3162411) (lf 97863783038988) (lf 13745036271623)) (node (lf 10773348921001831055364) (lf 1008926176385433690) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410282221707) (lf 14362968150) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772246187) (lf 909817291058266148) (lf 15772246187) (lf 15772246187))) (node (node (lf 2214731789) (lf 3440987) (lf 990873288056537108) (lf 2214731789)) (node (lf 1466419) (lf 112160386908184) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 113263388508224) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389300) (lf 1098983324385181746) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159251) (lf 89619861667856) (lf 891813892429758502) (lf 12282159251)) (node (lf 101717107957911) (lf 900822190524940316) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 1135043459230433400) (lf 15101305051) (lf 15101305051)) (node (lf 8389615675) (lf 122608834936902) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719763613) (lf 1671203) (lf 1044932977333436466) (lf 121508719763613)) (node (lf 1135011022429913244) (lf 117661435084840) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047258149) (lf 97860763140108) (lf 7047258149) (lf 7047258149)) (node (lf 8658034753) (lf 765686708007419912) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 90117) (lf 17249050865) (lf 6936777487219280986120) (lf 90117)) (node (lf 990895282853224602) (lf 14362632278) (lf 909830491170488380) (lf 990895282853224602)) (node (lf 532543) (lf 1135020364117164072) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 105015977410572) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740061023700435124228) (lf 3408175) (lf 111063023042572) (lf 9740061023700435124228)) (node (lf 125356406513826) (lf 1135039060579942512) (lf 125356406513826) (lf 125356406513826)) (node (lf 8043708269824413548682) (lf 16913105020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1639378441600868458) (lf 1004423674189283364) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1204243) (lf 3293533) (lf 891794097328144404) (lf 1204243)) (node (lf 63225878470707) (lf 13423018008) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248672278) (lf 138552156323904) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028083) (lf 12348809284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7896026202252887867526) (lf 109962102702096) (lf 1098979475289178150) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 9297996768450533867548) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 8265123242996786741326) (lf 16980353243) (lf 16980353243)) (node (lf 16980599003) (lf 1044946171204460618) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1204359) (lf 3227913) (lf 7748479262460251439112) (lf 1204359)) (node (lf 1564833) (lf 1008913530995081268) (lf 1044946176573243466) (lf 1564833)) (node (lf 680003) (lf 113261777895476) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 134148203995148) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3178813) (lf 120953527566348) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 1134986279256391696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43435743043599) (lf 138554572243056) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 91265841004582) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 3342697) (lf 6567806592340562624548) (lf 12013756563)) (node (lf 33538661834789) (lf 1080947480969347096) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711868569) (lf 119860459274330) (lf 16711868569) (lf 16711868569)) (node (lf 9298276040563618513076) (lf 105015977476156) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10805780629) (lf 85764591607836) (lf 846777896424407082) (lf 10805780629)) (node (lf 136351858475160) (lf 927853683893977116) (lf 136351858475160) (lf 136351858475160)) (node (lf 794719) (lf 14966784063) (lf 794719) (lf 794719)) (node (lf 68727329235005) (lf 1099000919389798492) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 738671705165299724) (lf 2483200005)) (node (lf 6509830173) (lf 13691846851) (lf 1044938474622844988) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 12482773050) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196222757368004648) (lf 122605479165972) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9887580933094851559428) (lf 3227975) (lf 765693305077186580) (lf 9887580933094851559428)) (node (lf 10994736881380117200906) (lf 927851484065415184) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 184724396556304) (lf 109963377115190) (lf 184724396556304) (lf 184724396556304)) (node (lf 17248952553) (lf 122607895920682) (lf 17248952553) (lf 17248952553))) (node (node (lf 86321931657363) (lf 3309941) (lf 990893084097871908) (lf 86321931657363)) (node (lf 134702859460787) (lf 8855446045267516456984) (lf 134702859460787) (lf 134702859460787)) (node (lf 67626206978123) (lf 1117012567778066522) (lf 67626206978123) (lf 67626206978123)) (node (lf 2039929) (lf 108858027065412) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 1116999920441557020) (lf 8560199070791429079082) (lf 10537361547)) (node (lf 102816351084699) (lf 9298275991627431346204) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 105015709597704) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 909801896485683208) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 101166210138124) (lf 9597689991)) (node (lf 352291) (lf 136353133650040) (lf 108858899480644) (lf 352291)) (node (lf 1663051) (lf 16643981376) (lf 1663051) (lf 1663051)) (node (lf 8255283307) (lf 765702102982148132) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892722831) (lf 3162451) (lf 101165002752020) (lf 13892722831)) (node (lf 11745452175) (lf 9150666003643397701648) (lf 11745452175) (lf 11745452175)) (node (lf 1810643) (lf 8043744288718243676218) (lf 1810643) (lf 1810643)) (node (lf 16577880243) (lf 105015306387506) (lf 16577880243) (lf 16577880243))) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 1044925280752042020) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 113260167282716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029609626) (lf 1117010369023246422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238713) (lf 14966161476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129505521677) (lf 12080144436) (lf 945853783786160178) (lf 51129505521677)) (node (lf 35738221977629) (lf 112162266054696) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 74774039224328) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 738665110243147784) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 155655) (lf 17248952545) (lf 9002812823478508863496) (lf 155655)) (node (lf 270359) (lf 15033720928) (lf 103366441926716) (lf 270359)) (node (lf 1564859) (lf 100067235512366) (lf 1564859) (lf 1564859)) (node (lf 16443547813) (lf 12818350092) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432583) (lf 3227955) (lf 134152767569932) (lf 84122371432583)) (node (lf 1368103) (lf 702640709391581200) (lf 1368103) (lf 1368103)) (node (lf 14765629642) (lf 136353267253326) (lf 14765629642) (lf 14765629642)) (node (lf 7584211051) (lf 122606553235492) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570207763) (lf 3440993) (lf 8117513229723985657876) (lf 5570207763)) (node (lf 102816619602099) (lf 123155503644696) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430036119) (lf 981902372551442496) (lf 14430036119) (lf 14430036119)) (node (lf 139104664576181) (lf 122609103994954) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330320810210796666888) (lf 1008913528579162128) (lf 9002857875967457067046) (lf 10330320810210796666888)) (node (lf 9076653869361651925158) (lf 963856087936139292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 9298140915524447191126) (lf 15101305037) (lf 15101305037)) (node (lf 16846250203) (lf 1099000918181838922) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1335435) (lf 3195149) (lf 9002857859474782650376) (lf 1335435)) (node (lf 1564827) (lf 963877534855512118) (lf 115461069832274) (lf 1564827)) (node (lf 178127595151426) (lf 131953475846196) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040911047) (lf 860278798225293332) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033271307) (lf 3440961) (lf 6567779561946705330196) (lf 5033271307)) (node (lf 1035927981531652258) (lf 13422952464) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 112162266153012) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1004413778718703654) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 3244397) (lf 7453250307880231714852) (lf 1220629)) (node (lf 64324987412517) (lf 1008916277895102488) (lf 64324987412517) (lf 64324987412517)) (node (lf 2040009) (lf 138552156946556) (lf 2040009) (lf 2040009)) (node (lf 8121147447) (lf 1004413780195098684) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349897) (lf 878300893853155356) (lf 101166479147050) (lf 101715631349897)) (node (lf 67624059232307) (lf 1080976071224852508) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843423) (lf 122609640030271) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672121417788) (lf 1099005867393450088) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074084997) (lf 3490073) (lf 81368424022028) (lf 11074084997)) (node (lf 4362346513) (lf 123158725419104) (lf 891816087560699964) (lf 4362346513)) (node (lf 127008023109831) (lf 117660227125306) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 990873288056496148) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1206980094170578948) (lf 3162443) (lf 828760197903564820) (lf 1206980094170578948)) (node (lf 837765199679471754) (lf 1135017066924834832) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 963880283634581558) (lf 1728595) (lf 1728595)) (node (lf 8255348851) (lf 122606955561002) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537312403) (lf 3424633) (lf 846766894463025188) (lf 10537312403)) (node (lf 103916265447589) (lf 9298275989428408090648) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608357357961242) (lf 1135030264822464608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693419988264583272) (lf 111057050353732) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14698111123) (lf 327715) (lf 101167015690290) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 12482723880) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843811) (lf 846751503112175624) (lf 843811) (lf 843811)) (node (lf 974943) (lf 74774038544392) (lf 974943) (lf 974943)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 846770192460890124) (lf 11208351879)) (node (lf 1400995) (lf 1008919579315667022) (lf 127550597431364) (lf 1400995)) (node (lf 12175328519692063694914) (lf 14362935382) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255266891) (lf 122607895871524) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892706439) (lf 3342675) (lf 7453331363877431509012) (lf 13892706439)) (node (lf 131403384971407) (lf 900805697581842456) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832787605) (lf 9298276008120105762874) (lf 14832787605) (lf 14832787605)) (node (lf 9224480056519836713138) (lf 1004413779524010034) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175955) (lf 3506559) (lf 7453250308979743342630) (lf 3691175955)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 1117012568046501978) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018041) (lf 1004413780866187334) (lf 17249018041) (lf 17249018041))) (node (node (lf 51131384569869) (lf 13087719478) (lf 1098976173398458418) (lf 51131384569869)) (node (lf 11658900734477227950108) (lf 123151745286184) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990851) (lf 105013292728332) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 828753600028393480) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 286739) (lf 3195139) (lf 909828288926007304) (lf 286739)) (node (lf 516123) (lf 16644595832) (lf 115461069619268) (lf 516123)) (node (lf 1441222253865320508) (lf 13691633710) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7986815079) (lf 115461539381260) (lf 7986815079) (lf 7986815079))) (node (node (lf 110510650499205) (lf 3424567) (lf 1098981670956531724) (lf 110510650499205)) (node (lf 30239321546759) (lf 918820095554453520) (lf 30239321546759) (lf 30239321546759)) (node (lf 14765629642) (lf 131955757547606) (lf 14765629642) (lf 14765629642)) (node (lf 7449960527) (lf 1004396186532397094) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570256915) (lf 3162467) (lf 6272640672762163413028) (lf 5570256915)) (node (lf 102816619585683) (lf 7600869289869380583448) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761481) (lf 1080987063388209216) (lf 1761481) (lf 1761481)) (node (lf 139104933028021) (lf 127556168122472) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1261025489527668744) (lf 10939990040) (lf 891803992932794406) (lf 1261025489527668744)) (node (lf 101717107974297) (lf 1134992876326354972) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709890863261) (lf 9150593986731289870426) (lf 123709890863261) (lf 123709890863261)) (node (lf 2072701) (lf 115455969452114) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3326221) (lf 1044909887320522760) (lf 1089541)) (node (lf 1826967) (lf 109964250529850) (lf 1098999267706437724) (lf 1826967)) (node (lf 1459221259480481796) (lf 12214337590) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 1004400583371014164) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3178821) (lf 8117306064141126238228) (lf 5033517067)) (node (lf 57727112241189) (lf 136349106503696) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998050958) (lf 927853685504589876) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 1044957720237375526) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004497941) (lf 3285391) (lf 6936777502612443775012) (lf 29139004497941)) (node (lf 64325524299797) (lf 981896879154085912) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101141145) (lf 1080977173689270350) (lf 15101141145) (lf 15101141145)) (node (lf 16712130791) (lf 1004423675799896124) (lf 16712130791) (lf 16712130791))) (node (node (lf 6789122479188201341064) (lf 89620667170844) (lf 8560136020396645777450) (lf 6789122479188201341064)) (node (lf 94905178124558541550665754) (lf 8265069172313467502620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 122604673400840) (lf 1843297) (lf 1843297)) (node (lf 141304224522429) (lf 666607512983797768) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 747687700647411724) (lf 1006706695)) (node (lf 10805813393) (lf 138551888470140) (lf 8560235109484052758588) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 138550948364346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 81371108990996) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301739535) (lf 3293515) (lf 801722104780570644) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 1008918476381487120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668972421186) (lf 109963645550650) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332435) (lf 1044957720505810986) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537345173) (lf 3539321) (lf 8560136017098110894116) (lf 10537345173)) (node (lf 134702591025317) (lf 927827290380107804) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510733373595) (lf 963883583645859918) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554745) (lf 122609640030276) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8043618171440365453450) (lf 13423108136) (lf 846774591044419634) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 13825065000) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 122604673859592) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 6936642379230459625480) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 846774590507466764) (lf 13356032135)) (node (lf 55528894308389) (lf 981902379597906006) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416455883) (lf 16644636792) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 90166329376804) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973577) (lf 3539287) (lf 846758101054357524) (lf 1140973577)) (node (lf 1966254) (lf 8855139800492854706200) (lf 1966254) (lf 1966254)) (node (lf 2007189) (lf 131954818023488) (lf 2007189) (lf 2007189)) (node (lf 68727597867061) (lf 1044957721042681906) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268893319) (lf 13691805731) (lf 9002812839971183280166) (lf 10268893319)) (node (lf 11437512784544503578646) (lf 918833290499489820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1567305453124927516) (lf 1135030265090900064) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8389615731) (lf 1004423676470984774) (lf 8389615731) (lf 8389615731))) (node (node (lf 121508719730843) (lf 548928) (lf 945853785531105330) (lf 121508719730843)) (node (lf 139100905971869) (lf 123158724870184) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315726437) (lf 122606552645644) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 6567806576947399835656) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1098979473275912200) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 1135014320159031342) (lf 134152767569988) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 102266661453876) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 12818677772) (lf 7449927719) (lf 7449927719))) (node (node (lf 900799099506311300) (lf 3391803) (lf 127550328700940) (lf 900799099506311300)) (node (lf 56628540137479) (lf 79169132494864) (lf 56628540137479) (lf 56628540137479)) (node (lf 5302214671) (lf 131956428636256) (lf 5302214671) (lf 5302214671)) (node (lf 7449731119) (lf 122607895887910) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 3178857) (lf 747687702660694052) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 112160387104792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950551) (lf 1135039055815114816) (lf 16711950551) (lf 16711950551)) (node (lf 16980549861) (lf 14966784108) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893321) (lf 112163273506840) (lf 6936777505910978658346) (lf 10268893321)) (node (lf 101717040857240) (lf 1008916278163537948) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980353181) (lf 12818571276) (lf 16980353181) (lf 16980353181)) (node (lf 70926889558125) (lf 1044956066809110620) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630585349) (lf 3227925) (lf 8560280116893024223240) (lf 4630585349)) (node (lf 1318945) (lf 13691805760) (lf 891816085010546748) (lf 1318945)) (node (lf 56630687883271) (lf 117659958689846) (lf 56630687883271) (lf 56630687883271)) (node (lf 66527500738601) (lf 846758100181942292) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624369291) (lf 3293509) (lf 747678909252026388) (lf 13624369291)) (node (lf 1333122667058085896) (lf 112159850233872) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 6510206993) (lf 1080976072835465268) (lf 6510206993) (lf 6510206993)) (node (lf 7584194665) (lf 1099000915765919782) (lf 7584194665) (lf 7584194665))) (node (node (lf 10182836931263069331474) (lf 3178869) (lf 101166076166180) (lf 10182836931263069331474)) (node (lf 101716973740181) (lf 8265105198911463276568) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 1008923977697722454) (lf 1794139) (lf 1794139)) (node (lf 16577880247) (lf 105015977803836) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644171) (lf 963877533110681628) (lf 93465736675370) (lf 3959644171)) (node (lf 138001394393267) (lf 8265105201110486532124) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101304993) (lf 1004393985495842824) (lf 15101304993) (lf 15101304993)) (node (lf 9445872513900345000124) (lf 801715503818178568) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 846766893925957644) (lf 2617368583)) (node (lf 15100813457) (lf 123158993305635) (lf 9003002003250161090620) (lf 15100813457)) (node (lf 13490512009) (lf 14362001472) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664621465800) (lf 1099000914557960212) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5301985295) (lf 3244369) (lf 891813891221798932) (lf 5301985295)) (node (lf 61026049777679) (lf 7896134284241535614992) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 1080966172667019322) (lf 14698602707) (lf 14698602707)) (node (lf 16846332147) (lf 122607895986226) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516339626117) (lf 3391869) (lf 1044925280483311652) (lf 99516339626117)) (node (lf 134702859460757) (lf 102265050841116) (lf 134702859460757) (lf 134702859460757)) (node (lf 138003407790235) (lf 1117005970976735310) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283625) (lf 127550328922180) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237069845) (lf 131952334995496) (lf 8560136024794692288562) (lf 51129237069845)) (node (lf 68723839311931) (lf 16107044904) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 1004423672310235144) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 9002677715489687502856) (lf 2056431) (lf 2056431)))) (node (node (node (lf 22541666164743) (lf 3244331) (lf 1098976173398310924) (lf 22541666164743)) (node (lf 88255274414891845003001860) (lf 1135026965952036954) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129206375243915) (lf 14631403610) (lf 129206375243915) (lf 129206375243915)) (node (lf 1126030764498567338) (lf 1004413778584485924) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10035172900632860393480) (lf 3490139) (lf 1044916484390289428) (lf 10035172900632860393480)) (node (lf 32439284441139) (lf 927825091356852248) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 117661435084864) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936103172250681396) (lf 1099000916571226162) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14429642899) (lf 10939924496) (lf 909828290939273254) (lf 14429642899)) (node (lf 135802102669491) (lf 918836589034422300) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977997) (lf 8265105228598277226574) (lf 123709890977997) (lf 123709890977997)) (node (lf 8255266907) (lf 1098987168514957382) (lf 8255266907) (lf 8255266907))) (node (node (lf 121508719730837) (lf 1671331) (lf 9003056040948131495986) (lf 121508719730837)) (node (lf 138551150198940) (lf 119860458373160) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852630117) (lf 105015306240012) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 7453250292487068925960) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 155653) (lf 17249050849) (lf 801715505026449416) (lf 155653)) (node (lf 990895282651873428) (lf 14362894422) (lf 945859288189517884) (lf 990895282651873428)) (node (lf 516155) (lf 1008926169741606952) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 103360468844556) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740061028098481635332) (lf 3506479) (lf 120958627840012) (lf 9740061028098481635332)) (node (lf 125355399856260) (lf 1135043458626453624) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634004080183119200394) (lf 117661569302606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639378441399517284) (lf 1044957720103157796) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1543675923) (lf 3318163) (lf 9002902902068126203924) (lf 1543675923)) (node (lf 92487031319406406334308386) (lf 13691453464) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248573974) (lf 963883575726948416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114419) (lf 14966784068) (lf 16712114419) (lf 16712114419))) (node (node (lf 1253401) (lf 927820693310300176) (lf 846767993974652966) (lf 1253401)) (node (lf 135801968418983) (lf 109961632284700) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 9150593980134220103758) (lf 14832853149) (lf 14832853149)) (node (lf 16980598971) (lf 1044957722653294666) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335431) (lf 3293449) (lf 8117414143935113560072) (lf 1335431)) (node (lf 1826977) (lf 109964250497078) (lf 111063023321162) (lf 1826977)) (node (lf 1630403) (lf 117659824472116) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 134155384815628) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3350935) (lf 127550597431308) (lf 1006739467)) (node (lf 100617059360903) (lf 98965710602256) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556239) (lf 138555109113976) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194287) (lf 122606687125542) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 3391851) (lf 828755800930730020) (lf 14161240211)) (node (lf 33538661834773) (lf 1134990677303099416) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843401) (lf 123158994157664) (lf 1843401) (lf 1843401)) (node (lf 2023543) (lf 103360468910140) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 10940022812) (lf 101166478819370) (lf 101715094446217)) (node (lf 136351858458776) (lf 963882480913006620) (lf 136351858458776) (lf 136351858458776)) (node (lf 778331) (lf 122608163479612) (lf 778331) (lf 778331)) (node (lf 68726792364093) (lf 127550597431391) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 801722100888010764) (lf 4630683653)) (node (lf 2214797329) (lf 113263120769102) (lf 103361341325372) (lf 2214797329)) (node (lf 118211393167559) (lf 13423296570) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 1004411578487455764) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887580933094851559428) (lf 3260743) (lf 7453250299084138692628) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 981894679593959440) (lf 102816082649227) (lf 102816082649227)) (node (lf 184725470298128) (lf 112162400370742) (lf 184725470298128) (lf 184725470298128)) (node (lf 140753663541480) (lf 1004406082405629994) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516071190675) (lf 3252619) (lf 1044936279626416164) (lf 99516071190675)) (node (lf 99517816152213) (lf 9150593950447406153752) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398212635) (lf 1135026966287581274) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528440393833) (lf 122608834625604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550643867) (lf 1134992876326117404) (lf 909820590465564714) (lf 12550643867)) (node (lf 138001260109995) (lf 11677319208) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 122607895642120) (lf 876647) (lf 876647)) (node (lf 1056863) (lf 945830694041518088) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 91264028819468) (lf 10134560903)) (node (lf 417827) (lf 138552156323875) (lf 111057922768964) (lf 417827)) (node (lf 58829979639883) (lf 16912449600) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 1004396186398179364) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222795) (lf 3227987) (lf 1098979474081218580) (lf 11745222795)) (node (lf 16040452267) (lf 85772107743256) (lf 16040452267) (lf 16040452267)) (node (lf 2007251) (lf 9298140900131284402234) (lf 2007251) (lf 2007251)) (node (lf 16846315731) (lf 97862910771250) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 3383707) (lf 1098968476817391652) (lf 1237015)) (node (lf 9002839869819446395028) (lf 117658213859356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956382669815962) (lf 1135024767532761174) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712114361) (lf 134153237332036) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537050976269) (lf 13087703092) (lf 990889780730953778) (lf 33537050976269)) (node (lf 68723839311925) (lf 981883680853491752) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 122604674187272) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 8117306057544056471560) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 286727) (lf 1157563659344281824) (lf 846777894142705672) (lf 286727)) (node (lf 778273) (lf 15033983072) (lf 1098981675520393276) (lf 778273)) (node (lf 1564855) (lf 102266258800686) (lf 1564855) (lf 1564855)) (node (lf 134155989721252) (lf 6375899148) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 110510650499207) (lf 3309875) (lf 103358656905228) (lf 110510650499207)) (node (lf 30239724216359) (lf 85771570872336) (lf 30239724216359) (lf 30239724216359)) (node (lf 14765629642) (lf 138552290541646) (lf 14765629642) (lf 14765629642)) (node (lf 7584211047) (lf 1098968476817285156) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422740499) (lf 3490145) (lf 1044916484659019796) (lf 3422740499)) (node (lf 100617462112403) (lf 131951596797976) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116066455) (lf 1008923970718318656) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662517) (lf 122609640865874) (lf 16443662517) (lf 16443662517))) (node (node (lf 1261025489527685140) (lf 1116982327450206224) (lf 909818389160558630) (lf 1261025489527685140)) (node (lf 9076653869361651925142) (lf 1008892084880932892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386013) (lf 8855446079352376918102) (lf 16980386013) (lf 16980386013)) (node (lf 16846250171) (lf 1004423677276291154) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3244301) (lf 909801896486141960) (lf 1597579)) (node (lf 1826971) (lf 1008913531129298998) (lf 1098993770148298834) (lf 1826971)) (node (lf 178125514752004) (lf 136351522422836) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040911015) (lf 1004393986301149204) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3506497) (lf 828752501322055700) (lf 2885804043)) (node (lf 1035923583015338118) (lf 13691387920) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717199) (lf 927851486481334324) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 1004418176765280294) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496403) (lf 3309933) (lf 8560054952304818077732) (lf 15944596496403)) (node (lf 64324987412501) (lf 1080973871933161496) (lf 64324987412501) (lf 64324987412501)) (node (lf 1646745) (lf 963883583377424462) (lf 1646745) (lf 1646745)) (node (lf 7986798679) (lf 945859282216828988) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780617) (lf 878301993364799516) (lf 846770192997908522) (lf 10805780617)) (node (lf 33539064422427) (lf 1117004868243882012) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827035) (lf 122610311200831) (lf 1827035) (lf 1827035)) (node (lf 139105067245757) (lf 134153237332076) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11074183301) (lf 3522841) (lf 909808493555515404) (lf 11074183301)) (node (lf 6509830161) (lf 123158725681248) (lf 9002902924058358759484) (lf 6509830161)) (node (lf 118211393151111) (lf 123157785346106) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388489) (lf 1004423673115541524) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1206980094371930116) (lf 3195211) (lf 6936777493816350752788) (lf 1206980094371930116)) (node (lf 1053944579064422562) (lf 927853683088670736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63228026216531) (lf 1008916279908368438) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 1004411579963850794) (lf 7852679251) (lf 7852679251))) (node (node (lf 12147925139) (lf 3449251) (lf 7305757420083579682852) (lf 12147925139)) (node (lf 103916265447573) (lf 10469310492) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357895706) (lf 1117024662405972080) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1693423836756623464) (lf 122609103093828) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 12550627467) (lf 1335336) (lf 1044936280565940274) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 524328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 1004406080123928584) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 1098953083653816328) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 93463052107788) (lf 13355835527)) (node (lf 1466531) (lf 1080977167783411747) (lf 1099005860212703300) (lf 1466531)) (node (lf 12175256455500754599946) (lf 14631370842) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 860290893927120932) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892968591) (lf 3359063) (lf 7748479269057321205780) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 918820096091324440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400341) (lf 13691846720) (lf 16443400341) (lf 16443400341)) (node (lf 2007157) (lf 1004418177570586674) (lf 2007157) (lf 2007157))) (node (node (lf 5838659603) (lf 3539327) (lf 8560054953404329705510) (lf 5838659603)) (node (lf 30239992635415) (lf 136349911810076) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 1135026966556016730) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712016057) (lf 945864779774967878) (lf 16712016057) (lf 16712016057))) (node (node (lf 85837127663781805736280084) (lf 12483584058) (lf 891810590002561074) (lf 85837127663781805736280084)) (node (lf 103916399665309) (lf 13691846696) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990819) (lf 122605478772748) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 6936723444023752441864) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 990893082218823688) (lf 77978150488493595035746308)) (node (lf 188431) (lf 16912769148) (lf 120958627840068) (lf 188431)) (node (lf 11806492703664705601568) (lf 123156980039726) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 122609640030220) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370117) (lf 3506487) (lf 111055641018380) (lf 110511187370117)) (node (lf 56628540153895) (lf 8264843985735028801552) (lf 56628540153895) (lf 56628540153895)) (node (lf 1802445) (lf 138552827412566) (lf 1802445) (lf 1802445)) (node (lf 7449960495) (lf 860285396503117862) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570453523) (lf 3195235) (lf 6567788577942053109796) (lf 5570453523)) (node (lf 133603213631667) (lf 837753097870065688) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040023) (lf 1117015860944044096) (lf 2040023) (lf 2040023)) (node (lf 16712114405) (lf 127558315606120) (lf 16712114405) (lf 16712114405))) (node (node (lf 84122774184073) (lf 13087473688) (lf 8560280133385698639910) (lf 84122774184073)) (node (lf 136901614297269) (lf 112163609083932) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103322218653) (lf 9298167939321234718810) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732084845) (lf 122609640243282) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 872488965) (lf 3490065) (lf 74774039003144) (lf 872488965)) (node (lf 1564815) (lf 1008913531397734458) (lf 127555697737832) (lf 1564815)) (node (lf 1630279) (lf 13423263798) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 122607895740436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3195205) (lf 9002749779680795328532) (lf 11476787339)) (node (lf 57727112241161) (lf 138548129792016) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998018190) (lf 963882482523619380) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211053) (lf 105014501408806) (lf 7584211053) (lf 7584211053))) (node (node (lf 29138736029701) (lf 3441009) (lf 801730898189238308) (lf 29138736029701)) (node (lf 64324987297813) (lf 1008918476918358040) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950489) (lf 1117005970708299854) (lf 16711950489) (lf 16711950489)) (node (lf 16712130775) (lf 1044938474622804028) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 109964250284060) (lf 846770195682263082) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 9150512887853136592924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321697) (lf 1004384089891045384) (lf 6510321697) (lf 6510321697)) (node (lf 139104664395965) (lf 738665108095467528) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 765702099425329164) (lf 1543577607)) (node (lf 15100813469) (lf 113263389466702) (lf 945859283089244220) (lf 15100813469)) (node (lf 8486466154191170060422) (lf 1638464) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465828) (lf 122605479493652) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301723147) (lf 3490127) (lf 9002812830075578630164) (lf 5301723147)) (node (lf 1433647) (lf 1080976070419546128) (lf 1433647) (lf 1433647)) (node (lf 12470404365078690807826) (lf 112162668806202) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332403) (lf 122606955888682) (lf 8255332403) (lf 8255332403))) (node (node (lf 99516071190661) (lf 3187075) (lf 846766897147379748) (lf 99516071190661)) (node (lf 134702591025301) (lf 1008892084880736284) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003542139035) (lf 981897982155374670) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130793) (lf 120952655151172) (lf 16712130793) (lf 16712130793))) (node (node (lf 1286173) (lf 13691543592) (lf 7305757427780161077298) (lf 1286173)) (node (lf 1548349) (lf 14362001448) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 1004411577682149384) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 8117233999950018412552) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7305658333200028598407) (lf 3424553) (lf 97861098684428) (lf 7305658333200028598407)) (node (lf 10773132748219717271556) (lf 1008923977362178134) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 129206509478091) (lf 16913072252) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 122606552907812) (lf 16846250187) (lf 16846250187))) (node (node (lf 18143082815497) (lf 3359067) (lf 9002857866071852417044) (lf 18143082815497)) (node (lf 16107552912) (lf 9297861658262689251352) (lf 16107552912) (lf 16107552912)) (node (lf 16443482261) (lf 136352864600128) (lf 16443482261) (lf 16443482261)) (node (lf 66528306044981) (lf 97863783145522) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12282175639) (lf 123158389325859) (lf 846777896155971622) (lf 12282175639)) (node (lf 11437512784544503480342) (lf 9297969746852769595420) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1567320846287716380) (lf 1117024662674407536) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8389615723) (lf 1044957722384859206) (lf 8389615723) (lf 8389615723))) (node (node (lf 103914654638229) (lf 1638563) (lf 8560280139982768406578) (lf 103914654638229)) (node (lf 103916332548252) (lf 138551887888424) (lf 103916332548252) (lf 103916332548252)) (node (lf 7852597349) (lf 105014500835340) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 828755799051681800) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 846751501300236296) (lf 1335429)) (node (lf 1319067) (lf 112163273736244) (lf 909835988728627270) (lf 1319067)) (node (lf 565315) (lf 12080119860) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 7248535564) (lf 7986798663) (lf 7986798663))) (node (node (lf 900803497552822404) (lf 3440955) (lf 7248314380) (lf 900803497552822404)) (node (lf 88858040197222780681601030) (lf 109960826781712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 136354475212896) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 860290894061338662) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 3211625) (lf 8117315080136474017828) (lf 14161191059)) (node (lf 8929061900174174208146) (lf 927825091357048856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101255833) (lf 1135043453861691456) (lf 15101255833) (lf 15101255833)) (node (lf 139104664461493) (lf 134152767570015) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416393367) (lf 927831143637172248) (lf 801734196724121642) (lf 12416393367)) (node (lf 136351858475188) (lf 1080973872201596956) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103053652125) (lf 122605479125012) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926889558077) (lf 1044957723861254236) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 1044909887589253128) (lf 1409392645)) (node (lf 2214830105) (lf 113260637044800) (lf 909830483788464188) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 123157516910646) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642281) (lf 1004406080929234964) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 3342661) (lf 9002758786880050085908) (lf 13624500363)) (node (lf 1400875) (lf 1008885487811166224) (lf 1400875) (lf 1400875)) (node (lf 7583948817) (lf 1135019268364009524) (lf 7583948817) (lf 7583948817)) (node (lf 8657969261) (lf 1004400584847409194) (lf 8657969261) (lf 8657969261))) (node (node (lf 10182836929063844724740) (lf 3195253) (lf 891813892295540772) (lf 10182836929063844724740)) (node (lf 134702591025331) (lf 8855401009271242670104) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 1080981571735781462) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 103361341546556) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107127819) (lf 981891931620196380) (lf 1098971775351947306) (lf 6107127819)) (node (lf 103916399583387) (lf 9150593952646429409308) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564941984) (lf 1004396184519131144) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153060609606779068) (lf 101164196659208) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 4764852231) (lf 3440927) (lf 90164517175308) (lf 4764852231)) (node (lf 1008894837687255184) (lf 123158993854560) (lf 1044938474891575356) (lf 1008894837687255184)) (node (lf 128106595147913) (lf 14630469696) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621449416) (lf 860278799299035172) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9731956875) (lf 3260753) (lf 909828289731313684) (lf 9731956875)) (node (lf 11142328850567594852366) (lf 8265105194513416765456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309248211) (lf 1116994970222854202) (lf 16309248211) (lf 16309248211)) (node (lf 16443662547) (lf 846774590708875314) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 3416479) (lf 90167201792036) (lf 10537312389)) (node (lf 134702322458773) (lf 10469507100) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675210) (lf 981902380201885782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018101) (lf 127558314950724) (lf 17249018101) (lf 17249018101))) (node (node (lf 18143888187405) (lf 11678277678) (lf 846774593728774194) (lf 18143888187405)) (node (lf 33539064504349) (lf 16643981352) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 1044940126038065160) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 6272631650169745866760) (lf 2056415) (lf 2056415)))) (node (node (node (lf 22541666164741) (lf 3309867) (lf 103366441533452) (lf 22541666164741)) (node (lf 10773348927598900822020) (lf 1080987068958376032) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 15034056800) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 945846088077295652) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956873) (lf 3539291) (lf 81371108769812) (lf 9731956873)) (node (lf 32439150206995) (lf 98966247473176) (lf 32439150206995) (lf 32439150206995)) (node (lf 47834326425623) (lf 123158993305664) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724918087124272316468) (lf 122608164470844) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12282159239) (lf 9664225296) (lf 990893084232089638) (lf 12282159239)) (node (lf 101717107859607) (lf 8264979100320919928860) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 8855401038958056620110) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255135803) (lf 1099000917913403462) (lf 8255135803) (lf 8255135803))) (node (node (lf 846764701413228692) (lf 1671235) (lf 1098976173398786098) (lf 846764701413228692)) (node (lf 1135011022429913244) (lf 123158993305640) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315693637) (lf 122607492284428) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 8560054936911655288840) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 286725) (lf 17249018097) (lf 7748434226463977652232) (lf 286725)) (node (lf 990895282853224596) (lf 14631067738) (lf 990895284463304764) (lf 990895282853224596)) (node (lf 516151) (lf 1135030259721961512) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 122608163454988) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740061028098951421958) (lf 3522863) (lf 127555697704972) (lf 9740061028098951421958)) (node (lf 1026919682161262724) (lf 684626312492679184) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058123378647646346) (lf 123159127523406) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639378441600868452) (lf 105014367191076) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1812111379) (lf 3375457) (lf 8117477200926966628372) (lf 1812111379)) (node (lf 92487031301390908245950482) (lf 113259898847256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134471) (lf 1117005965339246656) (lf 14430134471) (lf 14430134471)) (node (lf 136905641320629) (lf 122608835559494) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13745439023113) (lf 963859940119330832) (lf 8560136018197622521894) (lf 13745439023113)) (node (lf 135801968320663) (lf 112160655540252) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766861) (lf 8265123247394833252438) (lf 139103053766861) (lf 139103053766861)) (node (lf 16846315739) (lf 111057922941002) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1597575) (lf 3326217) (lf 8560136001704948105224) (lf 1597575)) (node (lf 1269911) (lf 112163273752630) (lf 1098989372101787722) (lf 1269911)) (node (lf 1663171) (lf 119858847760436) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 738671709124853780) (lf 15638257863) (lf 15638257863))) (node (node (lf 1812045835) (lf 3375425) (lf 1099005860212703244) (lf 1812045835)) (node (lf 127005875364007) (lf 102264245534736) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644899552838074382) (lf 918836590645035060) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 1004411579695415334) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 3178861) (lf 6936741473815424745508) (lf 14161436819)) (node (lf 64325524299827) (lf 112163609051160) (lf 64325524299827) (lf 64325524299827)) (node (lf 2040033) (lf 131955087179888) (lf 2040033) (lf 2040033)) (node (lf 8121147495) (lf 122608163520572) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876937) (lf 13087506460) (lf 909828291207708714) (lf 10268876937)) (node (lf 1531963) (lf 981896879422521372) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 122608834625599) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419804) (lf 127558314983528) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 101165002031116) (lf 4630814725)) (node (lf 4362346521) (lf 117661167542358) (lf 1098981670956597308) (lf 4362346521)) (node (lf 127007486189767) (lf 13691732026) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 1004413777510744084) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1206973497100812292) (lf 3293511) (lf 765693307761541140) (lf 1206973497100812292)) (node (lf 129205167055019) (lf 1008916277358231568) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271053890732048) (lf 112163609296950) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 1990771) (lf 105014769516586) (lf 1990771) (lf 1990771))) (node (node (lf 10268876947) (lf 3375481) (lf 101166076493860) (lf 10268876947)) (node (lf 134702322573477) (lf 9298167903037351002136) (lf 134702322573477) (lf 134702322573477)) (node (lf 50033349713947) (lf 1080987069293920352) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926621122665) (lf 111055641018431) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698127515) (lf 1134996726765027356) (lf 9002920928561263624234) (lf 14698127515)) (node (lf 138001260109979) (lf 12080021544) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 846751500964691976) (lf 942183) (lf 942183)) (node (lf 1007735) (lf 990866690986311688) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 1044926379994693644) (lf 11208302727)) (node (lf 1351843) (lf 138552156905596) (lf 1044956066809086020) (lf 1351843)) (node (lf 50033081278475) (lf 1671368) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742763) (lf 1004400584444756004) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706443) (lf 3277139) (lf 846758098370002964) (lf 13892706443)) (node (lf 11745419407) (lf 6862891440528599253016) (lf 11745419407) (lf 11745419407)) (node (lf 1728661) (lf 9298167921729048674362) (lf 1728661) (lf 1728661)) (node (lf 16846315699) (lf 122607492431922) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 3408255) (lf 828755801064947750) (lf 3691192343)) (node (lf 9002857884217955877012) (lf 119857237147676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 1008926176989413466) (lf 1810525) (lf 1810525)) (node (lf 17249018089) (lf 134148203995204) (lf 17249018089) (lf 17249018089))) (node (node (lf 51129237020685) (lf 12215148598) (lf 1044932977064706098) (lf 51129237020685)) (node (lf 68723839311901) (lf 13690732584) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 1098953083654496264) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 738665112927502344) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 101164197117960) (lf 155659)) (node (lf 221207) (lf 16107462768) (lf 108863999754308) (lf 221207)) (node (lf 1564847) (lf 11677466670) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 14965833740) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 3326259) (lf 1044938474622779404) (lf 110511187370119)) (node (lf 25841275035655) (lf 702640711002193936) (lf 25841275035655) (lf 25841275035655)) (node (lf 1679562) (lf 119861129461846) (lf 1679562) (lf 1679562)) (node (lf 7584211023) (lf 1099000915631702052) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570224147) (lf 3514795) (lf 9003056024455457079316) (lf 5570224147)) (node (lf 133602945179827) (lf 136349643374616) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 1135024762163740736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 122610311954524) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1261021641035644936) (lf 1135014318145765392) (lf 91266713419814) (lf 1261021641035644936)) (node (lf 9076653869361651826838) (lf 1080949679992602652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 9150593984532266614870) (lf 15101304989) (lf 15101304989)) (node (lf 16846119099) (lf 1044950569250971730) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597587) (lf 3260685) (lf 945830694041976840) (lf 1597587)) (node (lf 1237135) (lf 1135014320695902262) (lf 1044956072177893468) (lf 1237135)) (node (lf 1459221259480481796) (lf 138550545711156) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 860280997248581652) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033287691) (lf 3522881) (lf 6936714443421567451156) (lf 5033287691)) (node (lf 1035927981061849222) (lf 123154966773776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998051014) (lf 1008916279774150708) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 990896932522786854) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004465171) (lf 3342701) (lf 9002776810074652622884) (lf 29139004465171)) (node (lf 33538661720085) (lf 927853683625541656) (lf 33538661720085) (lf 33538661720085)) (node (lf 2039961) (lf 981897981886939214) (lf 2039961) (lf 2039961)) (node (lf 7986798647) (lf 1004418178241675324) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458905) (lf 837759151358033948) (lf 7453331375972059414570) (lf 12416458905)) (node (lf 32439015923739) (lf 1135019266753396764) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 127558314950719) (lf 1827031) (lf 1827031)) (node (lf 139105067049149) (lf 134148204101727) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 90169886703749) (lf 3375389) (lf 81371108376588) (lf 90169886703749)) (node (lf 6510092321) (lf 131954818441328) (lf 8560199080687033729084) (lf 6510092321)) (node (lf 8486466157489772093634) (lf 131953878499386) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899593) (lf 1044957719029415956) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3244363) (lf 801722102096216084) (lf 1171471)) (node (lf 1053937981793255562) (lf 963882480107700240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033618214931) (lf 1080973873946427446) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 1004418177033715754) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657349) (lf 3473785) (lf 7453331372673524531236) (lf 86321931657349)) (node (lf 134702859493557) (lf 109961632088092) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510733439179) (lf 1135039060915486832) (lf 121510733439179) (lf 121510733439179)) (node (lf 1693423836756607080) (lf 115461539381316) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 14698111115) (lf 548904) (lf 101167016017970) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 1638440) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876579) (lf 105012487815176) (lf 876579) (lf 876579)) (node (lf 2105595) (lf 6051198663690790535176) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 909820588183601164) (lf 11208417415)) (node (lf 1351717) (lf 1117005968225271886) (lf 134148204101700) (lf 1351717)) (node (lf 12175328513094792527882) (lf 15034024032) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288176133265261412394) (lf 1004406082002976804) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187857) (lf 3424599) (lf 8117414150532183326740) (lf 1187857)) (node (lf 16174669969) (lf 8043483061248158040088) (lf 16174669969) (lf 16174669969)) (node (lf 2007261) (lf 113263120072768) (lf 2007261) (lf 2007261)) (node (lf 68727597867123) (lf 1004423675128807474) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 107212852977692) (lf 6936777503711955402790) (lf 5838921751)) (node (lf 65424633258023) (lf 138548935098396) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 1080987069562355808) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 1004418178912763974) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736280076) (lf 524323) (lf 9002920932959310135346) (lf 85837127663781805736280076)) (node (lf 139100906021045) (lf 113263120072744) (lf 139100906021045) (lf 139100906021045)) (node (lf 8929278100447367282850) (lf 105014366601228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 8117315064743311228936) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1044936277747367944) (lf 1106053)) (node (lf 516119) (lf 16913031292) (lf 127555697705028) (lf 516119)) (node (lf 11806492703664705601568) (lf 138550143057966) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 122610311200780) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187435657) (lf 3522871) (lf 115454224400396) (lf 110511187435657)) (node (lf 30239724199943) (lf 9150287701274697891856) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 131956025983066) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 1004400584578973734) (lf 7449927759) (lf 7449927759))) (node (node (lf 10134659219) (lf 3309923) (lf 828753601907441700) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 9297996766251510611992) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761433) (lf 1135030259721961536) (lf 1761433) (lf 1761433)) (node (lf 136905641205941) (lf 12348915775) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268893333) (lf 109962102767640) (lf 1044926380263669798) (lf 10268893333)) (node (lf 136901614297241) (lf 927851484870721564) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353229) (lf 9298240000213807661152) (lf 16980353229) (lf 16980353229)) (node (lf 68727732084797) (lf 1098993765584724050) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 1098953083654275080) (lf 1409359877)) (node (lf 1826959) (lf 1135009371618508858) (lf 1099005864776204392) (lf 1826959)) (node (lf 56630687948871) (lf 13691699254) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 846758098034458644) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3227973) (lf 828753600833699860) (lf 13624270987)) (node (lf 57727112224777) (lf 8264952072126085890064) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 981896881033134132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211049) (lf 122606687453222) (lf 7584211049) (lf 7584211049))) (node (node (lf 29139004465157) (lf 3482023) (lf 9002812838871671652388) (lf 29139004465157)) (node (lf 103916265447603) (lf 1080976070956417048) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711753881) (lf 1135020369217814606) (lf 16711753881) (lf 16711753881)) (node (lf 16712130743) (lf 1044957721713770556) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 112163273539612) (lf 9002857878166480322602) (lf 3959660571)) (node (lf 103916399648939) (lf 9298086840443081441308) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 738665112055087112) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975708) (lf 747672307484426248) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 801730896981164044) (lf 2617319431)) (node (lf 10805780625) (lf 117661435977814) (lf 8560280145480326545468) (lf 10805780625)) (node (lf 8486466157489704943750) (lf 1671232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461640) (lf 1098959680724000788) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3154239495) (lf 3178833) (lf 846777894948012052) (lf 3154239495)) (node (lf 25841409253391) (lf 1117004867438575632) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512451469747699730) (lf 927843783054721082) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7718199347) (lf 1098983323848310826) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268876933) (lf 3219847) (lf 9002857874867945439268) (lf 10268876933)) (node (lf 103915996881045) (lf 95667980976156) (lf 103915996881045) (lf 103915996881045)) (node (lf 138003407855819) (lf 1008919579919646798) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456441) (lf 122610311200836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944730714125) (lf 113260637044776) (lf 7748479285549995622450) (lf 15944730714125)) (node (lf 35738222026805) (lf 14630469672) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990885) (lf 1004413776705437704) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 8559955857719852957704) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1122313) (lf 3457321) (lf 1044932977064558604) (lf 1122313)) (node (lf 10773348927599102173218) (lf 1135024766928781398) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 113813212455051) (lf 13826097230) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 1004411579561197604) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140957193) (lf 3391835) (lf 909808493555908628) (lf 1140957193)) (node (lf 1966224) (lf 10200875032) (lf 1966224) (lf 1966224)) (node (lf 134155184259220) (lf 138551887888448) (lf 134155184259220) (lf 134155184259220)) (node (lf 13724936103172250681444) (lf 122607492759602) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429659287) (lf 878287698908119056) (lf 101166210383910) (lf 14429659287)) (node (lf 101717107957927) (lf 900819991501651996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846489067548) (lf 1135039061183922288) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8389615707) (lf 108858899685446) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682645) (lf 1638595) (lf 990889781804892210) (lf 121506840682645)) (node (lf 138551150198964) (lf 113263388508200) (lf 138551150198964) (lf 138551150198964)) (node (lf 7047258181) (lf 122606686879756) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 6936741458422261956616) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 7305757404690416893960) (lf 1597573)) (node (lf 1319063) (lf 927840484519739427) (lf 1044943977549987910) (lf 1319063)) (node (lf 581699) (lf 13423247412) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 14966161420) (lf 7986798631) (lf 7986798631))) (node (node (lf 900803498022609030) (lf 3506491) (lf 134148203773964) (lf 900803498022609030)) (node (lf 88859811084653856798556166) (lf 112159850037264) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302181903) (lf 138553498501216) (lf 5302181903) (lf 5302181903)) (node (lf 16175194347) (lf 1004406082137194534) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 3228009) (lf 747687705345048612) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 981868287690801176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711868617) (lf 113263389507662) (lf 16711868617) (lf 16711868617)) (node (lf 16980549813) (lf 134155385372788) (lf 16980549813) (lf 16980549813))) (node (node (lf 88520954912905) (lf 1008913529116033048) (lf 7453286339975785627690) (lf 88520954912905)) (node (lf 1116994424628740248) (lf 1117002669220626460) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9298167940976811278492) (lf 122606552866852) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727329366109) (lf 120953527591004) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483134469) (lf 3293461) (lf 9003056017858387312648) (lf 2483134469)) (node (lf 2214830097) (lf 138549404860480) (lf 945859281344299068) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 131953610063926) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 105013293121556) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 909820593553129611) (lf 3162439) (lf 828755799856988180) (lf 909820593553129611)) (node (lf 58827831894059) (lf 1116971880478670864) (lf 58827831894059) (lf 58827831894059)) (node (lf 7584096273) (lf 7896134304032744914996) (lf 7584096273) (lf 7584096273)) (node (lf 13577380161132323242088) (lf 101166478778410) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182836931262867980292) (lf 3228021) (lf 909828290805055524) (lf 10182836931262867980292)) (node (lf 103915996995749) (lf 8265123213309972791320) (lf 103915996995749) (lf 103915996995749)) (node (lf 67626206978131) (lf 1135024767264325718) (lf 67626206978131) (lf 67626206978131)) (node (lf 16577650871) (lf 122608163848252) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 1008892084880695324) (lf 7748542331546732412970) (lf 6107389979)) (node (lf 138001394393259) (lf 9298167905236374257692) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 1004400582565707784) (lf 843877) (lf 843877)) (node (lf 1139548161054572732) (lf 846751500762972168) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4764917767) (lf 3490079) (lf 1044925280483049484) (lf 4764917767)) (node (lf 303139) (lf 123158993305667) (lf 9003056046445689634876) (lf 303139)) (node (lf 15638012041) (lf 15033172032) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 1004393987374891044) (lf 1925227) (lf 1925227))) (node (node (lf 9731956871) (lf 3293521) (lf 990893083024130068) (lf 9731956871)) (node (lf 11142328850567594819598) (lf 8855401004873196158992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 1135017069743407162) (lf 14698569875) (lf 14698569875)) (node (lf 16443662515) (lf 846774592856358962) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147990677) (lf 3506557) (lf 1098968476817063972) (lf 12147990677)) (node (lf 6936804533563976614036) (lf 13423050780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191345281055680184474) (lf 1008923977966157910) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283577) (lf 12818677828) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537319477269) (lf 11677491246) (lf 9002857882564526833714) (lf 33537319477269)) (node (lf 68723570860085) (lf 16912449576) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990887) (lf 1044909887320743944) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 828752500516749320) (lf 2056383) (lf 2056383)))) (node (node (node (lf 22541666230281) (lf 3326251) (lf 12348588044) (lf 22541666230281)) (node (lf 125906229436549) (lf 1117015865977405536) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416439435) (lf 16107798640) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 1004418176631062564) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10805715081) (lf 3244381) (lf 1098959680724041748) (lf 10805715081)) (node (lf 63225878454323) (lf 102264782405656) (lf 63225878454323) (lf 63225878454323)) (node (lf 12618104422856248672326) (lf 131955086458944) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13724936101522781798452) (lf 12348588095) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429642887) (lf 819744752043212816) (lf 1044936279760633894) (lf 14429642887)) (node (lf 135802102669479) (lf 8855274910680699322396) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 9150548944137946316878) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599027) (lf 1004418179181199434) (lf 16980599027) (lf 16980599027))) (node (node (lf 990879889489084564) (lf 1671363) (lf 103366441599036) (lf 990879889489084564)) (node (lf 138551150149788) (lf 131955086458920) (lf 138551150149788) (lf 138551150149788)) (node (lf 7315693605) (lf 12819300364) (lf 7315693605) (lf 7315693605)) (node (lf 8657838145) (lf 9002776794681489833992) (lf 8657838145) (lf 8657838145)))))))
set_option maxRecDepth 524288 in
private def p37334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121e2138486a7871a8c94345658b5a15922b0c5ad0ac1157e2d6855e8ac716b42b15281884e4a022dec5ab0b794e8621293a0a6c709ac9b1435d8c160d72962c40d25891a1e1348686a7830424183933b027d4efe0c693bd9216211e4a6884690b7216c10d53bb808a10ca9dcc13f276f4d2c21953b5821610c29d9c5df0e4521d64a68874a7632254478c90f11e1224e4a68892a75f01fc814428785520aac00b85d3050d4eb637e93ab88664ea645d8942a74f042421853a585c602d416753a3907e250a9d0c0730c66115a9cfc26d0f0a1dfc18f40e981d20394018539d8b461ffc2db539b84ce012c9b985d305094e661338629251e005c157539784820f640db81eca72b073c06e823890af22c442b5309849e4c229c9c25703654e463c283cca71f18a432c538d8d421a7c2f75025881a05d41c44fd79216252e4a6894a9fab409c7e481e51fad3f1e8128fc703d207ac7d94fc79faa07947e3538b8c521952812cfd31f7e079c812538980ce012404c538785d21b041795385911222ca9c1c7d10fb21eda218c41d008a04f49a5843098a331445b6538190064c0431885eea613168c3ff85b72612105a9bfc4270cf217ba628cc6307b231421e7c40b079d4df610e822703654dee0258067013121fe33380a90ba20b0448c88a510fd4de6112823303654dde3189372a6eb008c04c537380ce0aba318c6310c5a1fa2183c265060d4dc612881b2a6df1e141e7530190064c029b6c921104b2414412536b8092069c04e536984d218a4155536584a60fc42ce936487a3102c1e8536788161e141e85365838a080a9b1c679017a0b429b0c7ed0de61ea2144c2670c160d1c144535f8152199c061935da6a64d5a9adc26100ae0a8a9acc5f70c854d5e13180a905854d562fb8430a6a74a444145351809a058a217c041085d20462fe8667083a098c0548041102122ee48288ba907f241441f534f8d861b043f4534d883a079c95f92ff269722f4420c8a510814cc62ee85df0f214a263199288882b1fcc20a435d84ce0d749985349883a10be2fe842ea68f03dc569534581524b829a1c5fb0f421a129a0c5ff0cce098c05492d705824cfe9488862a67b1b3c084813d060e4cee4448836a6734c5440087e8a66f10942d885af08ad1d5e3ab87690fd14cd617680b701da1212444c95511114cce133835126630134143532f84ae4cb60718100a65745dc158913aa6534ca430185ff24dd4ca68ae85fb22bd4c9e09384e086e7101c1b95325807610bc0409323904222d2982c40326094c8601d842ea63f109403680ed08ad4c761bb9288959b12fc25c8acca637229c440c96511014c66111823502014c5e484885192ba214298ac7810efe17ba989c56b18f50ab613482aca51309a494453118cea1214240802b0f0e17ba987c6070ec61952986c1b90a9912ce2d880ed09654c2e3c384dd0ac14c26456890d921e2432983c407260b093c20c530388161e34980c69f0fd11eee2d6840b0f1e1fa2103c7110f750816102821d040d4b6e2e892db0d094bfe1968109027d4bf62fc827aa5f718840308442a5f302e42f185e10bba0b4c0e48030a5ef0ac497ac27925e7020c432882192ae2082978c33104f94bbe3c287e8a5db200c3db52eb9256219a974c7830f6d4b9e476896510854b9615b8278a5c71e7c34252e1806a4b7e07b80c68857107421552dd8ba24b6e493895512254b663cf86fea5af097c01f827ca5ab19943404433883a10ca969c6670d014b463d08682a59f10bc966c685259722dc495c94512554b2635882f4a58f176c2ea82cea5831e8437f4879a58221e240bc81712821bfa408c2c310f220444598432a58b1cfc0c0838ca587176c2eb833f076e0c72465c8cb25832554459419f83ce032a0cac19f032a08e295fc601008a10ca95ec10b027d4aee301833504f94ae6121821b0b6e21644b28906a56f108c366810b09b14ad609f92b390d220f6499883c8eb7232c4aa88288ea31d443ad87e8a56305a439481910e9a4abe425890f12a14ab622f809ea557101c0b3872b06ea4aa63a692a7912225944a352a58f061582050c6090505027e0508017013d4a8e3aa87670fd14a4e21392928d0f18a41be806f055d1a0e34385c10d054a863328684a52719e405e848490df1e341e641198b8a190208bc119022e08e23e0d29310dd12ce35784b28f7f1efc3e787c0a53f05d41c981b2a53b16c425948c7920a231a94dc2e105e94a664aa88caa52f182c94548bf902222fa003c0070002185c14f5295917e4a4e4aa891aa523255443c48c191822332473c81711cd247630a8440902b205448e48c1902a2302140c26706a20a02947c609050921c64ab887091a7099c140481b9036234a858d0b122760d348a5428584ce0a12946c95510dd21ee4a2887aa517099c144417f8c2e190a0bdc17b02fe00c20b9c17d02f200c20b8c17302e200c2944c073055d4a1e2d684730965256644c896512b1105e2018416a50b0cec08d831aa507087c1138202a503070c0e38486a4ff0884114820284f3097c13c527d8fae1f3c0e283cea4f749ec93e8327066244c293ed1490646474293dd13923920cac9065279a4121aec90552779a4a12fc560442d883a10b27e7d2751f9e00d401c90429f9f49d47e7803f1f6549d601b803d00863ed2939c24f0829) (ReplayFast.packedGroup 6 0x4f92a3bc60b050550b616782cb0cf250b2963c8d3050600649635475889212d22c8c5910b7951ce47b8908a8370954405941aa8e309542c9944ea8df105c0f78855115951b6a1d8432a8a306dca28546b8382070c018545187c25142a34c1670321519e11c838305d94d9e0e29366a8cb1f443ec87bca8c71a14a30c833125d1b8e37187e885bb1a6c16e545f902a2192a2ec041019515f63c1857d0f79516e407886304f951661f384148d330f8434c54578fc20bb2a2ac04d0365514e0db94518ef20ed2a27c80b0b79513620b87ab289724cc4545449829e050c0185447922e23bc28253e1900a4f82a22c1c72819510e9de8190a88305740ff543f900a16449f452a584524a92a1ec27b287721b445e5439845e06caa1bc417286b4f7c0c8543382e60e3aa18c78f0ac91a663bc81b7080a15bc3f882430b46241c484889910a224cc1da83b303da07bc3d587a925c602a433386cf02121a0449392911112244c16083070e5e1a6448a542f82ea0e32a16c1d10ac52586428885a90af1eac42b89608e131c243db542b8b321252a14c175071d509e314942580ce0ab29f3c80b27cd508e35286c4a84318a4156541f8362027aa0ec1690321506e2c785bca833071c2b154178c661152a0ac1ff282708a40805411837215b43bb854ca81f165c24a540d88e6158aa05d3c525d61a12a04c4730965501e12a85930b79501612d94038b1616f2a00c1d10f1e158a97ed2fd12bd4ffe42688fca7fb09049fdc7fd082d4fe641a88aca7c316549f053f780964a2a9fac71b0f6d4fce98b81eea7e3116436253ef8c0e196247dc7ff11f54fb63c18562927322bc49c53eb901e22ca9f4c25b0b794f9e12d93e58b1a16f29e4c04b27914f8e128815303fd4f8612a85bca7bf212c45653dda6ee026a9edc69b05bd4f6647388b8a7af1ddc2a553d58d620bda9e9c93312494f464998908a5ef05a497b53cf915a24349ce53cd9176217a9e5c04d279318249455395903a241a9c0c45708c14dde031806504714d360e3934d020207fc06e80df02ba052c01853559032217a9a6c1c7011a024c0ff848d029611e4018533d8436246299ac6a309694c960108098a64318049d653118d461b12986c77712994c1e02588d2a6031fc497fc56f0b6d4bf648685b6a5ef211c0c852e38f5217ec3d552d984d24e0243fc26310fd4ae62d192b8a59f107496752bb84d24dda939c265267925b620e932492d7109c99a496980724bda4b3c5fb25b125962fd92e292c716b49ca495d80764d524adc78126011056201841492af10749904955808a4d324a6c5a52619247620f891c928b010c95d494184be4bf249bc7ff260d243e2139310920b011497f42079002081a13ac25f04e91066201841885bb102416e42c384c60b0a160c263058110f620f843c8887107c2214375880e0dd2150c26105410a7e130829e853b098414e42a384c20a8a16fc40905bd11be210846e86e3101c1b8427b84be09ea13bc25f04ed09f612f827c86130994184430584ca0c1247dc40324e5104e20184128823100c20848b1808a10b226bc42309ad10fe20f843e8883107c22044d38846134a26ac42309a915362d2854c90bb22c442e48af916222ba450c8b11141225e4588896910f22c4443484d9162213210dc90f04352156487885491ab243c46a48a5921e23ea41ac90f1069212e487884a802b229400a486d914a21b2419c8a51065209e4528826911f22944474819920a2062481c9051205237e48288de9063241441848e9920a23a243bc93710ed23be4a688ee8cdf2574337493392ba256a47bc95d11ed226e4ae889a922b259448a481d92ca207247ac96511e923b64b288ec9133259444c489192ca2242498c93312812406499890091ff251447f48db928a236a467c945119d20b64a2882c8d3b255c34e48d992ae2362489c9551225203e4aa880e91c7255447147cd92da1f32492c9670f9924664b587cc922f25a43e6491592c61f3234ec9310d3919be492866e8ba324542e8491392261742430c9190ba1217e48b85d08437217c10d485d90c2086a42cc85d0435207642c821a802b207400a481990320052409c8130029203e4078014a78f125424352f184be17ec97843b3880a0eca1dac4050769152e2d2854a89ff169c27f45038b4e140a280c5a70a0114162d38504894f16a4253446d884211b2238c42108e111ae210846a89b3108c26c45b78b4616da9d2c26b27494e76127939ca723102c9c852a58b5a4a929b9c26926e54dfe135937ea6df102c9b7531d8c664c72982c7ff26094c9e3749326a57f107495f53c58bfe4b5a050c26701414bee20f92faa61716b4985486f881621ba140c04d05010bb620782ec8507099c14144b78b6212da165c26b05950b3e13582ce859b09ac166455d8b5a1572244c4270911120e21384828903109c240528584da4a12258c5b1096112be2d884ae896b16c425a438b881a0e2a1c7c40d071d0e46206839087a7102c1e943cd88160f321e5c40b07950abe13482ae855709a415542d184d60b4218bc26d062d0c6e136831a89c310a427042a984d20aa222ac42508a9143e2d7850e871310341c4438d881a0e3218fc26d063d0c661368318863b09b418e42d384d60b4a22bc42508ad114e2128452889f10942274451884a1142242c4270909)) (q (ReplayFast.packedGroup 6 0xc244478860914722244515573848e1062a8cc7f90e92254c4578418a8db1fe420c4e2187ce314a02dc261015a016c00a4e0388be069c04f44018802380c6f74e1b901e20da701c40b081a380ca8c4e138bae4a2a701ce21067e386cab9946d1bea382c6f583211c26380cab8894311764afa710ce210816103436f8347063155ce205840d068a52b2a36d46d0c02382aa36c40128da38842fe840b081a1b7c18c83471d0d55b622e8454a8db0be4738952d068e3d92200c4010c0a17fc7af4d9b88664b2c34044019c1655b4a36840090d310340d8876d074510066f5835b008e37d41308d9b1c2637fc4348e21066a10044a248698816103436f833d06311006366810b08460d6c130840110c621ac43488e3107e24c426b84d9257a04f437e86ff0e5205a43bb856d037208f43f6874d2562254402b88a50436203c057854caae31b34960556f8cce19faab6c40d081652b419d8dfea8db0d6c205840d0566382c023956d295a0c84a36556d9bd6382cab6956ea7ff4ffc0c8556f808e0d6c159946da8da2502ab6ce0b008e0d6c30b82b3081610342078321066a0c5c18c80290d8e179436f82d31dae09e420e835b04c2218c48986671f5955ae3338964aad314f423852eb8c2a01643208083097a110213bc2771c574bac340435b8fce1f5c1ad8e2aaacf1854ab2c6bb0c81558e065856d25415586041955fa6da1902aaec49908dd556e41892e0aab318543205557925a20c4a9d48c1918211baaaad52910fa20c4a9555538ec2194aaa8c0a901563b1ca9c8f48aa9f00ec2199323010555362718562aa97231c42f48c5902e2312aa4c0170509551e4498858aa8b103c178554382360c7aaa0d2af031954fe02c8084aa7b011ca36827aaa5b102c2068f652a5a3b8aa9dc0a9018d54e6205840f2a6f19e405e82d2aa2b23c448c4eaf8cce244a1adceaf06b55446336846eaa17042c36684d69d73239c4624eb58b52036c10d4819903221aa757c40d081e4da2754c86310d6219c94c8831125611bc06384bd0d013a86302804728da09f274ec61508793a6603484549d2b02ac9704e9183ca04fa72ec3e1188538ae207951086b73a5472e95151d2a3974a85832106b6010c13e886b11760d6c74a8e5d008610cc7504df588161034093c1270dd20c7a1adce2b1d6a3a5472e950b1d320d6c75c86031d3a3a446fa4e9daa160d6c75c840b0f261e7c1fd81fb1d5d3a467488e951cba542c190940a9d333a7474a8e5d2a160c8475a8df5278a219c4958e9126863ae41aa8e989d23199c7548e90aa6b09d4a99d527018d54c630582849d2b3a5474c552f859a0b2c2ea801905093a56a85834b06a60ce41a88e9d1d723a547158df51d42079420e8905107a22e42178eb4aa5b1b7c18c552b8152032a754c40b081e197c33282d3017a3aa2a94c3a926af199c9ab5527905a219a9d8d3b129cd54963a1839eaa471854a90c05908854ace09e92b304f5537e02394deaa3f141c22c862708a9547636b811509ad546e4988868aa330c6418b85d72a2f006c94555158bfe3ad2a89c6cf0df9544636282f2aa1f4ec4282550baa16103474c950d8a5e0e6aa85c40d073a3a6294bc04b252d5426206840f2a0f019c1545505880a1de448a4ac99122229a561cac9158634c425e8ac6958712fc25c8ac295932b2469984bb1a8d540e0239501885650ec13c46e38dce1b8aa7fc7790f5553f640593e89faf16dc7eb874ea9f7094c10154f980ae00ec04294f7a64610b2a7ac72902d21fdc124818d1086212c47689510a0a1d3421a94f38c6e1182a78c1d10f1e1582a55c7f1295553be06e80df006107060e181c129db024404580308b2309644028590a7f34fe420c54eb836e1de41d954e98e7a0e42a73c73102de0dd2a72c56f03dd538e0b487290a05538617c86ed06cd2c1e25c8b06a9bf1814219465d836e0f8432e485787c2215aa6ec5691ad5197632e94529a9b05cc018830d071934d66a684b91a69536e25c8b9ca7e7090c0dc856b27e616daa6cc1670e560dd264cd4d9193215ac5b754d98ad215bc5b354d78302143aa6ac56915e9534e1248190a9a30924a0e54cf8e521d2261dc16702d230ea090c125024208e2a66c15f03f9532e0e283ed03f95326123841587ca1052a63c40b038a08e22bfc57f0b7951d607586a328e952c625d8d06a8831664a2094b10061531635780ed0969530e9d486f6a943226c454536787e24d9aa4acad71ae212fc6ba542da9420744a1683d08cbb52540f7465b8cb6174c32e54c182de1cc410d889506e552fe0a38157006152f642c8847031552ee02b82a0a97319dc16854b78eee1eaa422c89b108952d6a4a81eca96705e41c454b18382052c0ff54af82d2086aa56c11b062d52ae2db93d10f51225e44b87cca953136c3ec8560a94f10a4213855ea94b071410054a38b32089c9f154a188f2073c2b1549f88e6526aa4ec1cb0471526e3e787d32933158ca4bc2292539525642a889e90af06dc3bc885703dd524e423885892c325840f654918452158aa47c04108665236063948b906622f2a44c815116949fe102927f04060404024808d28d550d6a1a8418a90f01249bb8030a90b4ddc04c548381b60af416e54818ade4c22a3fc84728fb22ac20c540d8f065032a3dc24128b222b4486856f273951e612d93e5900a) (q (ReplayFast.packedGroup 6 0x13b409b8f90972716bc2d893a108a23acc0288261002913b67ae804515b622f442085af0b5a10a499384e91de613b47d54b8380d24cda56dcfa71eba4d2402294c2826f3e9c7ae813715b6133c2668b831bc22e4c4599349008a069c7274b939f4e3d742fe843b1f0a199421085af0b624a6423784991eea4e840348eb3266e0984307891297073e9c7ae85fd08763e1433284210b5e16c401d895711664a6423784991eea4e84759826112cb015c4074817902e22e2276c109065a04f221dd5eb1da625947c8843b1c9e13ac2768f5d1f3a3eac3008e19008210cc45b892b2ad63e9a5bac5af0b5a16c4241848100521794270443b9f4e3d7470c803d0b5e16b421389651f224c9c77981090b62107421d84890052138436e8fab085e0cb4577d593117910ee2fe841d2bd63b4c3338e19007a02a42d785ad084e25947c893271de604241318adb0bba17942708023085e204499b88b3117a3dd44078841087604f417f891292cb3864af5813715de393c7d38d352be63e74af28ed30fba16ac11685ad02b2054c4b28f3707a21e940f58b8316ea0f5c5c9496582a60564333835d1f562594493929126ae57e61d383fcabcb2bbc72795f32bca34d2af9caef298713c47274d35826e2bbc7278e851a6a3cdc7d387dd0faa05640a994c309ea3e743de87a503d62dbaa61cf371f4e1f743ea8fab0f720cc43d08c2e9a6b04dc5778e4f02a63e9c2ff95eb1da6199ca618829106620c4948892f10d64d5c34293c5074e34d2af5c5ad0b6256fe05e86790911530e01f8aef1c9e54eca6180f71bc1530e0d381369a6b0c843c983f896831b7c18e4aef9f4e2bbc7ae803d0216108c56e842e95df079c7ce8aef09de3eaa577c03d02162d040f28f37026e3d7457792bf065a22f478a8ef3106606c46f093452b7e3b4a5a0c1370fca1f542d585b11eba1b1495f852d0a5e22f4420813d0de62bb669a8d48826f16ac5768567026e13c427184ef2986393c7ae8f911f56042c02286cd257e22cc45e88e31082136409e87771682253447e88f51f4e386445789070f36077420a85b71641128e27e84fb0946128499e4b419682118c24754c389e2138c2778e4f1eba3e447d58045257e042c56e4137826e2d063f287d50b561b145a08b35169712e459b4b418b622cba09bcaed09de04da06cc0d501b2203a09bc5ab15da165c5a3859915ea090c2d68b412be6393c7d38adb1f5617ec5a5874309c657ac7ae8f91026e4d2426694c2969716ac5a38aed0ace2b6c5a595f78e5257d63fb85b71216252c3a655f389e22bb2af5c4e31eba3e44022860102161b34af04aef8b5e16b40228601257e22f445c8841126204f437f810302161b1c2708f9095db16ac112822d0b5a3e745768aef03fe13cc7ce8fab2bd657c63cf8fa6abdf0edc1fb55eb96222bb6af58e4f1f3a08941168e1903fe079c24a8aecabdb16bc2d695daabd713ccaf4c7dd0faa1edaaf3c3b707e957963ee87d506ba1edaaf1c2b129f1578609e93a3a7461bfa6c6c15f03fd2bbe5778d8d167e15bc5a04d8d8ad615b45a34b09961215a45884d7d89e6393a16ec0db05b92cf6aed84f68513012c1444b3b88b6575259cc047008a3a141408e4e95bf0d2c1ff4adda69604e256dd5e115b5208e416882295b72ce411b85af044a16c456e8adb1afa12ec69e8b3b15bd2b6e11b85af044a16c425c84bf1a5a2cec56d4add846e16ac2d782250b6235ec6c684bd1a762b7459dc09702012ce62d585af0b622ce459d95e109722cf2af0c7e50faa1b12a25d44b0f51577e1bb839a9bfb16bc2d681030216042470a8dfd0dd21382ac2c6cf021210cc45988bd117222244209584abbb38546fe95db88524c9aaecc34b0505575e45a8815117a209c45988bf25d5384670893a11bed57560348450aba71e3c0e883d0962b0f9c1f08b14a89b1fcc3bb944caba31994ae7c5fd1b351b5636a87790611505e0399416a9b70fbc9b754d5a9b62e5a577caef29aa2bc2977c80325dd4cee99d8308ab9b52243205413843a504a9f4c80927d1572e1d382d0ab931db432c55c785c20ab2ab4c0ab2ad13aa605586651d5157163138452905f04fc41e882eab870c74ae0c5e505a156fe1db93628ae712ec2b955bd90c223a6474888cab771f8436255b989ae002c22155b7a5ba5682adac33303ca4af2ad9c7830ab94ad619781e5256a09f2ad8c679090d56be2f9956728be09e2ad6c0a5043556ae07b80ccab5302ac06341af835e067411c55a7912e0dd2ad2c2e1059d568e33295a18d761a02acfc3b706395676055866508dd566e30a805908815666199957103ca250c41f92bc9d73136475c891cab2f0ddc15755958c2e52ea409c871102523ae4759593908204f2ac8c7d90fa21c7638e87b8ab1f02ec05e83d0ab1b1cfca6b558b808e09f2ac4c03f00723f02ac3c11506460c247ac827c9bbb0d6c20682b305620e6c1ce81a50ec63772ac2c9312b070c244828dfb87c21bfa6f5cdef1c1610046fd8deb06523a82ac0c4172aff33943a4557d8c061b3c13d83071eb322244314dcf86b60acc1588f011eb221a46e7546f848251baabdc79b0e9a252c44e4861822a1b5c26c42d39d6a246214cc35b04c2102c2078299052e2184407865f01460b4aabcc00f061155de1ed8c1c99cb22bc4a94b8399ca339c2b58b82aaeb) (ReplayFast.packedGroup 6 0x35f63a185ab0b5e14e424685ab0b5a359ca7a8b3291cf02ac2d680770092069c2b98745091a2ccc0c78499108623b428248d18b9a15dc2a38013008202bc2fb84331166238c29e84d902064a64055846d0e4e22e44808931117a20cc4738049034e23442b9c6fd0642058c0ea8573018923460d385ab0b5e1d0c29c88d108b6126473b48e78a8e14f42d688e70926348a473c5770a8e004c02080af0bee10cc45988e30a7a4a64055846d116a205445c89010b8a239c31f852b0b5616b425c8d92996f01fc06248e78cca239c0d48f1a91cf02bc3a387450b9a14f426c81030e4e23446cf8dac91a316b4468935103aa15d43798493196d23461a283511db5004e27380af1e9a3da47a985f50d9a38646be853d084255a4468881b11ce217c00984d89c3316bc2d886170c2a36be75293a11e8936b633485a10cd62464478853d09a613640b685051b2b10d4230443b83c603d421d80c49afb19947b145458a8a150c99e4d3d809206945dbc06701392ece75b93a11ef12e4e2d785b11d764e847be49c582360c722a3c54709ce3e322a3c577015e3e8c4e28f570bea10cc45a88150a8e1d0c295848d137e16ac2d8863f1a3e12e469245478aee3e040578fa3138a3d5c2fa8433116622fc4df8dad0b5616bc2d085ad0b623c3c0d485391726116c2468f7309322cbc6a98d551aae11040b48249031a151c02e9492972716ac2bb80af1f4627147ab85f5086622d440a8f0f137e08dc11285b11bb62e4c320848d02022b349a34b93856e0a047414b39809a234a4e2c0411ead26fe2d785b10c2e185475893a11ee515de2798e4d1c8e15dc72a48f98bf24b5a393c53d10c115de05580af0be619947218041086622cc45e88b7253220cc495857708e10d2636f811b06920c722bbc0ab2ac502be05784ef0e4e23e42bb8225045a16b40ff8b6691f313cc0574727815e35f470c80af03ce1c9a472c6052b15212e00d93748e4f13bc7ce45779eba386402080af09ca13bc2798f911f3a393c29e81e71f0a57ac7698fa70a9b54aca4593488a97252c48b44a59a7612e469e443b9046020a0dec0610c42110209bc6cd27464af2057cf5d015e2ce478a40af9f56180409b8433117224c4472854b09961b3421d812b0216129437b86fd026613dc057879b1f4d02be21988b311c6135c45e85670eee20cc20e81bd0b3215342bb8f851c3204dc0b488331b5e16ac2d085b1015e02ac4df8bbd1766203c295843917263dd22a6c547037e3e14af58ed31f4e204470c41bd8ace1ddc09b8169106636bc2d08e190a9a02bc0de80ca8a9b16ac6b8852b1a4902be12485b71216241c42388f5103a06442a680af01e20312252c1371f56152c3668601086622cc471843b0216135c0b4812b0996239445e8833083a36bc2d5872909ee159c25286f3026615dc7c285470e4e212c450c2492be9212e6b9859b17511c9e2b385ab0b4216c42cb8599177e2edc4e282490fee16dc06c93948aef57ac769952b1c3112962b381370d9a180421988b311c6042c26b872902d222e449888bd10824a646d785a1257a1bfc11e87770fda1d340dc8951128e229410d8915129a02bc252866908dd10ee7d5854b0d9a180421988b91262393c21d88a10dfd10ee47c8e4f1f56152c36688e50c0210cc45c89011166238c94688bf083a04dc6d787dd0faa16ac2d785a10de613c47ce853d0a823e14af58ed3087615dc11e87270f6e3642393c26302d21ca4267818d108623b440e8505015a0174407443b8e8604dc0c285ab0b5e09243fb85390e4e10ec95847278b5e04dc3fb82491b5e16842d884d70016043c0c68843109620744a8874d0e4e1cac2218f7527423acc16b82a291f3393c7d5854b0d9a180421988b912621bdc450d5f11b29152e4728fab0c0210cc45c89311166222445e81371b5e16bc2d085ad1f2210a49938ef300b6139c727405b8d9e2104300841d065a241408486ff0dfa08f40dc86d506120c1c2b6854b07c2059c47c88fd1126228442e94d900b6514a472cfab0c0210cc45c8931117a21044598889083a04dc6d785af0b5a23947c88429264e3bcc13286cf09c63e742738e4f065a241408486fd047a076c1838d830ade1bfa6c1c5ab0b5e16842d685b11b0e360c0b794e301b23786477885891cb3eac30084331166238c36684d90216393c4728d9589e23e7269ac16904921fc49df85b691cb04dc7d58601086622e449886cd1166238c26984d9021623947d34adb8e8614e2472c5670c0206143ee87d50b5616bc2d6879f0f6e365437b82490e861fdc9588539087701dca7a413788763e147d386651eba04dc7ce8adb1f2214f446788e51f561b3426c800f000a11c4465934891cb2b6c7c881371f3a10ec7c2853d1eba3e9c46788611de634d472783491e6e378474248cf8cca239447388cf117211c400193489e6f34d41ae8e4e9bc334d47278f5d026e3e7456d8f9108763e1429e8fa70bfa19940239349116622dc94c88e3125611c443080b31de63b4c36f811b063a0edc79b87a50d0934d67ae81371f3a2b6c7c8843b1f0a3e9c3328045269222cc94c95691c312b6e09b8f9d1f4e3d742d785ad08524c9c77984e71c9e01140849349117a210409c81e71c3104de21d8f85026e02ac70c44ed8baa0b4209bcadb11664a647d3843b1f0a199423884f11c9e)))) (q (q (ReplayFast.packedGroup 6 0x151c0578e4d044a08b40ff8667087617cc5ba8e5b09ca392472180411afa204496786d7074e1e4c3d28e331c7a0d1c1fe4b75909a390a1a4c54702d6004c5ba80af2bd639942788e831cea199c05485f3083a01044268e8f09ce39fc2178811116622f445b83a711c620cc495834901961a14733856d10c12dd6009854709e22dd26d6d48926b136ae76693a11d2536a6a4484329b3b13cc5c94d7d883a199c1318bb09a871b345d8d3cd085d2dd605785f32bd6139c2798b751d963d4c70c8f571ed2098c33384230f3e1b3496d4b75abd62dd41408ec296eb199c0208a658be62342426c41d2ad64b2c217454782d639542a38e8a904b1b3437e454796720d4478d44cd86422ce20b5c0af099a213472a803f14ca37942a382b70aee21ac412816a94cb17e401f8b7504f221ac45d8a6496eb00fc2fc82b31e363adc0d2938901de54ec41988bd14cb10cc7b1496980ae25a2473c8bd106654ea426c4cd0cce00fc05785f9109a0754a958833125e5682426c4cd109a199c01f80af0bf2239c33385f92b42249c497929110da4d5c9e283a706420fd2473cf2711a356849658432909b02bc3f287d50d8a213435d8b6a909b199c2fc95a1124e24bc948886d26ae0f749e244cd802657ac71895eb015e17e412f85ad0b621dec5ba848309023b3c010865f0bba4cdc766861508463b5405787e50faa16bc2d686c50d7656dc6b084cd1ad11dee27884948cdf046c0b1466b893206f2334c3dd1bf505b6219948b0195004e00984f102d916d630b8057056a0a7a2bbc5f925c915ce2fb84328a8f16bc2d8805900ae2eca2a2c04d06ae234a2a1c38f063513fe0d2809889fb0d341ff44d18c2e1854267ce5f274239da250c24f0ffe4f3c20c4465a91610ca0b6c0af1c8e05b472185f7008210cc45992990932567472a416d82da004a0f1c80f09a2244a0b6c0af0b6216bc72293a11c5a2cec6da8e4302da13bc72d416d8bea015c15a8035086622f4413816b81ee020a009c0af0b5e089411685a10b6215dc0098e4d1c8e36740ff8e5b084202ac2fa8e43008210cc45988bd116a4a3494c88271066205421d816d08e2173c334866b08ca39149d08b3b1c5a36d402b81e3056a203c9ac8085054205ac3a28747109a0632232ce5b1c9a390c2fa8041086622cc94c80ab044a08b40ff816d093211b20b6c43b0bea010421988b9126222cc45f84211b3a16bc2d085ad0a7a150c7248429264e38cc13286cf02da1d143a389130cd2119448c88f1094213fc281805f088112862d585af0b6235ec2b58bb0887716bc2d886170c2a38b49d08e4482db1b3c37b879f1ca9043e5d6856b1ae103e65cf856b1a91004e2a38577015e1f743ea84e7002610742fb804101f2043c7bf8f8b0d9a10cc459811312261edc2498f890f3e2992089c5af0b62185c30a8eab27423daa087c041015e17dc20e84e70b5e16842d880ab099e36ac7cc843b12ba044c45988bd116a22fc9469299104e20cc40a847108de078c2a1810f02da3dbc9d08ead0c2e015caca829f29f2190c320872b0d22059c3a3854482db185402c84a102da110a267c0412ad2232c219443b815e17dc2738dd9167610cc7b788b32532557207cc4e701f23dfc3328f9482db190c04287450e8e5454a7141138bee014c078954f021f0adc73f82811e1903e62e685c50a8e15dc0098041015e17dc2d785a10b6210cc45988e302da36a47c588d11bae03e443084d309b2003c0058113021e10ec75593a1099d078e02081e301ea0312267c237044a03dc246810108c22b0221dc8b3251a010415a9595053e10ec06d94c0821f16b42d888e681f336a402085f7086622d440a88b3251a22fc2e285af0b4216c43bd854101f2566c7b593a11d56015c15a9595053e53e4321954f0c821cac34881670e8e03c407a933c81f315043bd8da9008217dc21988b511b222cc45e85cf083a16ac2d084fd021e16d4267857301b202a407c45b58b5616bc2468d5e8ae716bc2d884cf1afa00547b5805727423aaa07cc6931b5216ac2d0848d1a4a14ac6b887450e8e2464492821b0cde03e435d84c8821f238c2e6810f09ae05a42468d250a5a2cd227ec6930a821dec02085f7086622e449888bd106622cc47188bf0b9a15a437b87450e8e246446a8573094e16d427e8dac8ae703542b948d18aee05b47c58da90a8e004c02080af0bee10cc45c89311166238c45f85cf0b9a171420e85a100ee069c468877b0a822cec7b58d430d2636b426784fb09fa03642468e4f0ad21bdc3a389190b6b16d410d4e4f8b5616846928b350a5635c43a3818f109b21343e64dad8b9a1714adc4d7d899e10e44074573808215ac2b94d4396763dac0d380771b5216ac2d085b1087a110427e805d091a355c59785b529792cee2d785b11675234602085f7086622f441988b311c616b42d8886109b23bac007810311a2239e2468d5491a3069c02485ab0b5a3c2c19d848d02c6359c0ea8573897603120b6c5770cca3ec42e685770a8e004c02080af0bee10cc45988e30a7a1364269816d0206002c94c80ab08da1c9c33688b5102a22e44808931117a20cc32f85c511a2239c6be86f70f46350c6c98dbf1b9a36f42b983b700320b426c9c5f7056e190a6a1c7d50fc616b40d4852d0ede350a6bec5f7086622f44138d7d030a06a46e282b70109) (ReplayFast.packedGroup 6 0x1e5c2bb841d01aa36ec4ae88bd108218dc08984cf1c62225401b843102720c8419981d50b9214045f0c5b10b5e27649d08577083a03546dd895d1166015472395e71d2527662bb841d01aa36ec4ae88b9126222f445986370226133c7188895006e099c02a8ea713b22e4c0f08f7309c63c543668bb301f22f8421883211d360ddc14385011c8e0b847664be19d4e044c26781851d360ce4aef4bb3883a257445988e311120cb421881871b3907865c98841111215dc20e88950256369c2d785a10b5a159c27b842909964c9c3cb80f904ca0cb40edc905275a10c437f830703b6078402d856f1b0527667538577083a03546dd895d117a210445986370226133c718803700aa182c2728f1509de27647b98b831d360d4c9458019176606141d0837701f12ece47185ad0b62099436b872712263dac32f8488970722546ea813893b31d9474d44cf8b5e16c426745018b5e16c45d941138c6e140408945778b5e16c46d74501912a03546dd8039056e17e42d785b10aee09ec431886b1112238c45d92b31706061c9d08c8901f2367478a89d90a0255f42728b9293b316bc4ec8be08a034ec42804d9d8dae0c1c26b94e70e62543a644c5b10b5e4e8406a8dbb2bda3c542118be192ba3d1244ac10b0212225478a86e901f12e0e06a8dbb056e00e42fc827b10d622ec2198ea48aef03546dd8321066a0ca45c98e9b01f21d94af68f15084626fc2bb886b11762574752457781aa36ec01c8576937f0ddc1ce45c98b5e16c474f40d59c222cec2e48ea701aa3ca40b58e77137e1f943ea863700262e0c36285ab0b6230ac64d8c89065212ec07c8e9b18e22ac41bb809707352e0e59d85c91d4e0354794816b1cee019c11987e306420d3c1a1838d05520b541708ecd26823de20b5c359252d035659d80d50ba638440b585bf1ced05ae06a85df0c6e17e40b549bf9676245e35d8f7882d705ac44a8043256922562d785ad0206042c2708f148b932cec2e447978b5e16b436686cf1e2a4c9c07c45c98c6e044c5c985c91cee17d47a2804304be10cca1d89448b9303542e985bf80960a1206ac0d50b9203e206acb831d4e019c11987e305f203541c682ae89a3222413289130612197cae540d597063a9c9b9942501aa134473b85cb17260cb42e58b930bea16fa2e5c353252d16fe75386cf0f2e223445d93bb1e89134606a8043065217e416a8ea71c220b8476680a904fa218c9488889058217343cb40d58c6e044a02ac6370c1e185c30a80d500aa36ec5c185bf1c62350c26885cb01f20cac6ce45cb8c1e185c30a80551b76172674d8b831f2116fe30b861500aa36ec06a83210c1e3a9c2e484d127ee4a5c2eb8b93065a3a6c2df80f88b930ca407c8f851d3516fe753843b86ee0c6c011959680ab185430b863700aa044e0098e1080ab185430b805517263cdc06a83210c1e0cd419684d101f2044c00b88d282274cdcacb8ea681f316bc2d88f5c80ab185430b8e190076369c30985bf0b8e17242e585af0b4216c4279843b09de139421989bf1e2a22cc08588e309ae136429e8541022657ac02a8189030e1414479885d00a6203c0568daa80ab03e430b861509ca3c5427789bf0b8e3cdc279843b0216386401d85bf086622cc47184d90a82135c45e882710821d946d386130b56168409c856b00aa18e45a240f98c2e18542728f1509de26fc2e38f3709e610ec0858e19007616fc21988b311c613642a084d7117a209c42087651b4e184c2d585a1030a14b409c81d500aa18e407c40558112021411f805500a6378428240d581aa38621b8c10b09ae04f426c86fd0dfe05a43a38777288d04de0f487a3026d03567d380450c2a185c79b8da70c2616fc2e385c90b96183c2d785a10b620dc45c98433116622f44718841122e4e8499b8b3b00a236ec44a8e972bda0cf478a810b09b2135c218813f101e06e40b4850503123b4c06a8de0922f3e9c02285bf1e6e185430b8371172610cc45988890c26171c3078ea70f2e4dcc6dd88951dd21b7c19e831b00460aba44ac045086622cc4718889021210c4183818706ea225427288f11e2a141426b479786d60ddc7748109060d0dc67d380451f3a134430a86171e6e184c30885bf0b8e183c9d687470c720dc47539337167601446dd954f01ee38421b8c045086622e449886ff275a369c2d785a10b624e843cb891711262f94774837106720ddc5f04be5808a10cc459888902120c1ca6c84308f2f16c42d793a10b5a1ddc3cb8be506963ca26d3c5af0b62369c9d08da09f3b16fc2e38f9c9f4f185430b85bf0b8e18dc7188d4309a213cc0238b931f3b4eb4219863928793e467538f8580ce565a7bac04302793a7e79493a11d3d3dbe45b892b0cf93d7677493a11d2d3cde30b86151d353c562d785b11d5a4e847b74ef38c6e393a769c5ab0b623304277856b137d37560f38e109b7716bc2d88dd5274236ea74dc5af0b623c1c9d08e9a9c2316bc2d88e109d5f4a3440f4e858dfe011c9d544d18b5e16c42684e4f89e6350a6f6c4f11bd9393645f92fa9c8f098c2f98eae9c63350c00982811c0137ee0c68d7da7be105a6a1c0131bd92dd61a588d28a8f045436b9574869312ec6464013802657ac05785470be60d2421d8e3104c6199c5ba84e309de392472d8e430846350a5bac34902d638a400995eb1c62)) (q (ReplayFast.packedGroup 6 0x2f7c5a683e717994ec601082cea75b02e4167539589a222ca2a3c4230a8d09de2ff8276a6eb1b5cac3536b8b4e53029a8c59d09294b3e2fe92cea68f17fcad15337807e56ba993c5f32ac94bbe1999570a5cb17ecacc52db806a56aa95dc5f32b414ad612194e4a5671e3ca165297aa124aea939c32d24e525ae207896a9b3b048c6ce4b9384862e4a93fc03f04f13eae2fb93ba9bbb102c977435586aa37727d3c03d2b693e7602084329f2317ccab34f858bfa4a827b9c5f32b453ad62048eb49ed7165c9fa428784ce0a1a5d9c73f17653d7615a95949e6f011cac44f1587c253aa2bfc2550afd3bce12094589d67161ca064a3f8b125112217c41d085d251612f8944946f012c94749c7825638c24d9c0e3266900360068eb2935f26cc4d78a3707b2271a4d7c3db07ce26ba4d9ca31147e0f844d94ee984da09ac769c3f707fe07141e94ecd8bee255a75bcbf709762ff2758c0a90cce0b02755c54f090d3a9e129927e9d3f11dc07384b09d2f01a422d936a9d27181c3b0845f271d3a4631186250fd1386631495c69a5f161469743738e560dca697c4db1c212b166a08ac5097634ba708c1c70ac137de3f087db0dd64e326f0c07108a1375633884889b7718ac2294daf80da08e2253c0db0d36129a6d5c25301be08e26d3c617053d36861ad82b31e253676116822b1b071b8c18e4c898b62038c11c4be1848e06325d9c4e529ad2e4e2b585b68d4f1a9c2f74b838af611cca4f8b538b7a087411085630fb64a72599c7d30fb61eda56dc25712c653b42d6949c93b3094c996495d848607b244ac7f7299d1e5e7c595eb1db114f6367830689970cd41968e6687fb12e4634413782160424776405f80be04dc7b141db8dbe1c8a09bc6371c9e017c1fe8e750bf2035409b9567124621b4006804312823c14194876503b63b9a1fec05f07f904de02f813707fb182c2658f04826f017c77981371cea3c1415b87651ba606c40cf413780be39d42fc804309ca3d4c7938e0f02164ad202fc3fd0bee003431b853d00be1d942798d43008a042c21988bd108204dc1a784ef0f2e0e940c281b1086204e4a3b8895056e0ca46df48959be6079c7414797869e26fa09bc63700be13cc6a180450bee10cc45e886d10820ff43b2800d03b61e5c13781372b151e5e08580450a0237cc73781371d21017e1fe85f70c6e3804009803d021610cc45e884100be39ac30587271dfa079409f832105051c9e30583590505017e31b8e01002600f406a85f7086622dc49588bd10da20cc459929107fa042c6d1853d001a107c02a85a104be0adc95a8dc51dfa3c6c9e283291db617247618e470cce02a4408953b2a561b4436986810582203c0db81dd0d721acc068805f2679172617083b7284a1774166453d8a7a011c2fb95008a7b03542fb86370a7a37cc7008e310b9601142e48db28a7b0ff406a85f70c6e004c01e810b086622f4420853d1cd61c9c6e2929702d60c847488efc8e4f17dc31b8013007a1726aeb84328a7b01542fb8637002600f421988b5102a1904280812b0b56089411685b109de3a0c0ff81e716a612e45aa43fd81aa17dc27286ed001a015431b8e15002600f421988b3117a22d445f882710da205478687650a7a190c32087f507fa39fc2e58dd900b254fc22194e3299e15de476894687fb18dc009803d07fa09ea29ec7650c6e004c2fb84e50a0239fc15b8dd90362067c797832f2b15140630584cb86a60a0a1fec321065226fc77641db867a26fa0cfc34f074904de09b8e67065e3b8209bc329064a39ba058c52d0131003631b800d002637da006ceb703b63ab406a8ea50c6e04dc2fb8433116602c475884ef1d761b340cf8eab117e107c02a86651226003424c891c83c30edc1fe419f81aa107c02a95eb1d26391c75b40b181aa3a9431b81370bee10cc45e88331166238c94c81db1d5a07846d085ad0b62132c0588eab0906028c0cf8df6816316ac2d085ad0b6214f426a8d6709b2355469185cd0da614b42958471166635ac05882490fee128a265c6371d4a04dc2fb8433117a20cc2b38df703ce37dc24995eb2a563a4a0edcea501aa107c31b85f7026e10cc45c8931117a210445988890b5e16b421493271d2e099426581e11b42168427184e51d623aec19686cf03b50dc60c28ada83c316bc2d6810b02123ab4aed8e96826f01140238e311cbd044e30585be81ab03542fb857681f30ccc09b40d581f23c5427280f91e2a16c42d789d9274215dc20e80d51b76257445c8931117a22cc31b8113099e38c401b81e109c63ac207cc57701aa36ec31b8113099e38c444a837101f214045d98b928a0313bc08984cf0aee107406a8dbb12ba22cc02a837101f2099436b89130cbe16c42d789d9274222f4419884111c6222431b8e31112a00dc2d68eb117061c9c0c38eab1b3a122409980a31c2203dc06243718226133c1b88347022651dc2674371899627642128577083a03546dd895d116a236445c8931117a210445988e30c6e044c2678e31112a00dc0958da70b422e4c0f084f70f2e135c26c8c890312061c28093ad257a1d1c3a281b906e2141447988ed10ba241c35b80f30b6e1322280c113099e03546dd86371c623a6c19c89d9084a1e5c2d885af274215dc20e895d1166015419985c90a02391c5f08e930b3657ba644c9d9084a) (q (ReplayFast.packedGroup 6 0x15c13d56c580ae4bce2ff827b80724bcc13d519380b2015c8c956c380825af2b60c045264154d60549534ad7f0d7c3da8364ad7b199c0549463018d5aee2fe9328acdf1f6c3e996418e3e5902622cc4518a92efe5df966ead73220416e4c4596be0f64622567984825a52b37d6792cdd5ade1ec8c4699cb1fe46728418ad6b1ca4ac556b38bfe25a2b58c24f048e2caab57c24704822baab56c1b90ad6257249accf1126a33caa93c5f92a4d5aae3fe8418aa071814a814cef8972347a664c4b9199124d625c8cee8d7f24d435f4ce799ce2da2b54c7fd0d7d5a9e389876e99d711cc2584ce787b231325e1c21f045e04025dfd679048e09045784b7d977e0f6c1f38b7c977f339c1ec8bbe97032f0c1ed83e717012f0e5e183d919d55a962c187b6a9931bcc67294c8ad4712ec6774ce599ca1d2ab50cce52ad15a7e03082a0ad3b057c102569b82be58da97fc7ed25fd5a662d38729267925664ac9450ad171fe4b454fd78dda159c7eb569782a24dc2b4ac72b2b155a4e25f8cfead2309041f1958a80eb112403a47098fb61f4c384568f840613c40fe568d8482562ab45c7ed1a2d2ca65948b2aad130f4418e52fd8ade4bf266ccb8d19b20f8468b4ce199c22ebc1ed8b7a99c351ec1ec8ce0969351ec5a44b7987b62de2b43c62b08ad5536aa68564ad0b1ee427787bcad071b7c18d568181c612c2b3fc7f70ff2344aac5c7f92b1559f606f8074a5eb00e497a55938ff2564ab3dc03925e609d2668c7290e563342b3cc24f04860924574567780520c72b3ac62b089d05f606f817d00e959ce19291d099b7346c5c783e119b559c690690d7065a4722665c16902ce332ab37cb21047a2e32b36c169140959ae67f8cfd097233e2b34c56d1acd1c6e38d8b32accf17f4aa7545987ca516275bc67109092a7e75b8a9eaccb048c1dc8316acc719cc1675661817208e2b2fc33f07a559760b79650acb713bc2718df6acb308a41e956578b1e53f22cac59529f95956376874a92b32564a7f565382ca0e429b0c6f30fee4d82b28c56b03724ae295ac42929e229ea44bc56f112e4ad2b27c673059955ae47888ac965312e459444dd8b0a13724fbc1670e5655aa4fac9f713ea17bab26d3671795592e1eb8bcaac93188c32b55ef82660f8c11e8417115622b442388552bdd228e0b3872b2a810fae45183ea96b72d6c5ac83d918354b663f387db0fca1f849c692d904d609b4b1e4b5b87c60f5c5ad5647871a0e2c0be82aca75b4eb41e756458fb61f4cb2056318fe204cc2b79630a92705a4a495643921616dab20c5970f6d58f6b1e8390aaff5324379957eac5f1fb4121962eac7f4ef42db563d844e0f4ab1dc1332a8158e60e283ed06160f3ab1bc5990409540638f9500ac6b09a4136838aac671f6c3e987b8ac5f0fa4b175631847a16dc4858909108e2144af7d5ef031958be2b786f326c34d842db562d8c461952a5acf1507c206dca5a46a78d561a9ab15c311079d58a61f48b5c89bb13747085627a55e2f82502c2472c4d27ae2148425140a56344f5562782660f8c6fd562584da10a437485ee9427264c4ca85ee941b284450985ee8f87282c50685ee8e9f0c3c1c6474b8e9e1f0c3a55623838e07fa547c243151d4d864858909129624cc3a487c726c1588605a82cea5cf4b9ca69561f82d250da9e9d3d3296d587603b8d94a5fb4bf4a7f5619ac3214e2b0dc3e716d1586626d958caa8355043a4561786164b1298bc18107213ade2d98eb6912f4c5c2db4731880e1cc444b94e6ac2b0c2c1b35613a5ce0642b08c30b29b5583e18594db2c1b089c1c8437382ce0dcab05c7290a0925264998948ac13059c0c65607a7421182b02c4610a3e4e829b6c05926da5562b01c11703055806390860ca927524c0c64d7d848e04cc1f18d7d031d48ce3d287a1246557fe08584d6abfb1fdc0c892af0e9157ee0c0838ea5534aa4a73557d824655f247bc8f7115157d62cc93e2aa4f00fca9d952704f1558e3b69562abe71db432d55f18266062a38ec3b706c9082e021827883271f6c3e9871c831f064c105818eabdf083c0f65489866a3a829acd359291210aaaf2c5990925575e1db83faab9714e4271850eab8f1fe4a1b55c58ace1252adcc06f055d50de1239436ab6f0d2c98355b58b0e1edaad5c1d107a5568e03982acab430d3caccc7650749565602b954e8f83185c2da87c10c812b263fc82471591564e123958b882e5626672874caa031f6c3e99500ab0f01c42858454aafb0ee418e556b908e224c4a58373031a0cb43a455698fda1bcc3a455678032008404e55658e56059c99e55638eca1832032c06700ca0e42aaec777122954fe9659348918f21cc46392fa9593536456484169123251c4a98891115e0dd41058416aa2b0ef4168550f822e058a9b6d36d010554062c687b6a9d70e3c5e454e582421382066c72b0e99032606680030191535e22e80692b894c8e9918956a987028c06354c198be12e462c549d8a961d3249ac94b12695166379920c98a751641f283d718a5516662183df18c9514e6418c4707b6315a70dce1b027d3abe01d80570b6a3abc0415447969a511612981fca87b01143679320a8770b542da542d80d2114a003c6170c82246c490928d1176001c219540da6c6123a9fbc6cf02120c229fad5cd08654f3e084853ca79b) (ReplayFast.packedGroup 6 0x16a47118e59008a13542f89745086513567118e5909aa3e5c02285a90b4610b445988b5117e236426086b10ca65d0c7d446538b4e168cb968f7b0c4e141c32985271a755cb62d485a7087a183c32b44d5808a10b49ec85a50b4e042c26a4e239c463d9a746c80b2621379e6f38f7b00b210fa711ce231d1a5cb46f385a90b46537c45a88d92e82130ab96c0491c463a342d485a329be22cc45a88bf11b2130c07781a7013216a42d3805100d210fc7bd4faf8b52168cb964e239c465d246f380410b52168c7d79349116a236426086bb146e3ea2ba4c04d0b52168cba084c311b222d4766928f1f515d1e9a48faeae8b22d446c84c12e871aec7d7574181ee388ab9fc6d7060d11c63328470ae7b00d4041467f8f4217ec33f573b8096019c04d57399582349425d8d1eae6f103439b87e8ae6b091403f92b0ab6302f4ad8445380e6114ab99c3f30f7d5cc632586450bdd5cbe40586a30b7a088425a44538c66114a99fd33f04f952e61df94b8969f17742ea865886331b8c18c46e5969e01fc57546e18dca1b843f4541f88be507ab96d4df0db61302b75c34b01415b0e31482aeac172c9c560807f17d955be26486db91b622da36cc6db0db21fa29efc78507a54f6e32886c49d7305240ad80e89d0f036c9ed46d38ffe093c20c88ab12961ca43a681691d0e1ca43ff824f0b46100c25c86b70942106445588a7108e23bc48a8be11ca2538c369853f0216016475c5295915623bc72884bb2ab24a5448e52818e521d327d6c39728511d6ead4875b2b393b5e03f8e87a9a639869ef93049ca305a4b054e2fa7be5aaa6f7c6490c9e4c526d0c8010f6d1e0622294c48a931a6c20485a5115622b445388ef1d6a24542a485028ea328dc08040c3a6a2030a286c5150cb1030e35188030d8a038c4d989d900d2368421286a3253a16c440186b101de189c74c80c30f02143430386590e6a1d444ad93390f0600ae01584868f03012404e8195038217a4940450d84a637bc28681ff0f021eda6f7d4450f721e063c092808a1b1ebc0f987e90a1a08e2061ca370f2607543ef95391bde39843db87b903f60fcc0618ed71c5e0cd461040c39bd600fc05480c3106620c4497886b1ca25aecab74e519ca225147d64e618c0e1c4432c4def9cc237bc7388e870bfa5b0a9f8c253020136864d986a310064fc2044c40d0746021e6d08e688003022400080868aeb4afcb758574ae57180448286cf27455ca631787e8ae4f3a44329572584d20bb2a2bd457072101b60368450ae47092c20b572182ea06cab8fc8bb29bd5c761258ce4ae37109c2455719983e31541f28c74ae2f054c100571585a20bb2abbc44f08aa01b494e4c1b983655dc617571380d2026aac4d58908314fee2cd87be9a131f6c3e786c499b3191c326931491071c7c3df42098c96191498a41419106220444d88a7076a08249fd405f80be02ba09dc141000a04ea40cc81904e9335e085810923c52e265c48cd707c234225e0c3db17812df65be8cd8ae23352c67883e717355c3e12b8151038207f2977c5fb25dd4b9601e92e4adab1814b6a568b8fee5a2ab3fc7f52cfd1d3e39d874eae1b17fc93f44dd8f0e1372afdc73f2bf5568e31995a283c7108c0f144a38b52128a9a6c585269955d61329574a8cf103ca33570b8e3e0da2b37c6af0d460bcaa80d5012cdd5c2667684a11a4959be3e987db0e3e1edc2b387b907aa59bcb7f57078cbe0b42b82c7f70b6d5c0e965842a91cf239c2194d6b807e0acca9a410f821e35aab80c01b00460272b7fcc7d2612315ab7ecc7718fa12e463f56fb857621d643a88aaadf319c424056b798ae5adc5b056f7803a009404e4a4f8972293a6ddc0691b755bd60cc8238909321dc42456f383225bc69ef8410addf18ac254942caddb019cb6856eb91fe22da2acc0bb0ab2074aa9ec6052a795ba68c2914b0566490ab73c4f106cd4eae03082a2a07b180402293ab0e012ffe81e8bfe95930a3456456e5906624bc34156e391b220aab70c52b0745465619c8390a23b096c9964fef9fde447415b82b1232918b631682aa927324e4b5556dfa2ea40341589138a6a70794aaa519786164e421fecc7107fa31ba757d019230248647579234a2c71824b16511fa28e40641589180a07b2ff425c8bf69fe34d149a98eb09fcf3f9c8cb9163056240f27f3d11f1fce0acc7f8511f856e447ab54c507025159ee02b967a99cf339c62f493992725aa2a88c0e102012cb612b810096532ca45964cef99de349a81dc0b32a213fbe7f78fe5056640ea9aacb6b20cf12e45b1505fa0be0ac483351838562460a7e4c06126a93ede7db82b31f91414e82f82b520a544768b082b522395b5eb6b83a2adbb042cb6dc6010861447e88f82b522c55b661b496d786ee0d9ab66d6d71fbe5b3480b56d7adae445c15a9144adaf0adc158917eadab17f42fb9162ada717e42ff860524d55b4631682acad9f18b417482acad9b0acc7f556cb80764c82757c2b51d5d401e36686cf200d09ee158827aa2371b3c37f4ffda2b6446c15a8fe29fd33ff41598fe8ad931b3437f56c7ad8e409c7f082b31fd95b1eb639153056a4462b63c2b1056e461ab62c2b12d891c2e31e8ce483271f6c3e987b903261c2c9c6516d97b24c245e6512d87460cdc98b5113a25a0ad415b9112a25b44b4158916c84f7))))) (q (q (q (ReplayFast.packedGroup 6 0x159611484ab0ac900ae01585ee919f08bc2874653895e12c43ed94908abf15742af87db292d135675493c489a70744a18411d96a616942d18d810a2604746a0446b819a4a9c1b9411d96a6360428985a90b4634c408e865316a636042d1846b253a12bc11484250a0e34142af858114b911ae08e86531b02144c23584d50b4a16843e987db0fce1a8c28a84db2e4e3e0c7c784d31eb6233c7d24d818b4e168c5a98c909aff16046af4b538a4a14445a985790b4a169c2c58d5c96a7144469c86531afe526c5a94d7f8a2216a42d38d2c9a0b12bc94e8507089608a42b2878b8f0e1e2c2f747398d464a72329cd050a22341439c86529a0b168c2d38d050e72357a682c46b0e721f2c10687c50b4e33ec29395891ac51ce62d485a71c82379c239846b0e72394c7318d7f0b4635ec68284d50f9608347138d812b161e847cf4e638b4e168c2d48d7b0a6234b2729c5a70b4616a46f384731c8235ec39c846b09aa149c2d385a90b4635ec68287cb041a35fc7138d810f46562a720c5131bce14442d184730b5234c2713c80525d1379e69c85111bcd38763008f9c9bcf34e46f1c5131199248607184b48e7316942d385a30e7224846f1858b1b0d378e2d485a70b4615ec2398d7a9bbf18047b34dd18b4e168c6af49218e7216942d385a31abe15e46ae48ff90da5c32466c5a50b463502254c7e10952143a39cc739119a1ce42d285a30b16144c6a048cd8b4a168c2888d668e73160428886538a26131e2d18d2488db189439c85ee88d713546f18ddf1c1a194c26a8de31bbe1aec2d485a308da3d2c23588cd2532236449384c7268e23fc739446d8ca613546f18ddf0d7617d42d485a3098211b447088df1ce620cc4908de71ba24d147648679017a387430b95a51d45387699382b51d4637c617095a29bcf116c03489031e05194e26a8de31bbe1aec2d485a31e86194c64784c09bbf17d46ef4de389aa17d47b0842b116622fc471865309a63ddc7c985071a72138c6f14c8f91b6230a481c1b11c451e0646c88cc88db16a42d186bb0982238446c88df10da24a449093c50d021a0c2e286f30c7d10f622289b2823b04747b0843d09aa3834236848f0f0218347ad85a90b463d8435d84c111ae22fc3298f4311c220cc94685d50ba6240c6e893451d9202f416782d505c216d47514903809601a422d8e990a2e027247fc0ef01ee374402588fe8f0317542d485a30c1239cc4818e41128a0cd443588df0986130407786b10f023b2464793409207182473985d7120603dc6e8858b0b4a168c2c0845f1a811e062d485a30f0211cc2bd8c86920700fc2d485a309862384419886d2a764f149788ec906420cac6f3446d823a3d8426a85d70b52168c23684c311c220cc43689030c1239cc01f93c5128a54ec9788321065639047648de79e4a3b9408d959e920704747b084d50b4616a423684c311ae4a642358f4b11c220cc47188bf087a17547ad86bb0ca63d0c4818dd1268a3b2405e8eab09a63d42481c45b1a4a349cb7785b90d8911b608e8f610b52168c07780f71ba211b47ad860d0d76012c26088d7117e194c7a188ff88b65c4a236c0f71ba203bc2d385a308da3484692851d013d11b607b845f1ba110f608e84d51eaa379c7ad8f611c1a12544818f610f3e17c42d485a30d061a1435885c5087a11b4261443d8b52169c2d180ef01ee37446f8845d1e8610f42b888ff118537c632d8d250a6a027a481c92d120615c26f3c11d09aa3d547b085a90b461aec260846d91ba24042b8411d89aa17c408e846d085622cc6f38df09bbf3a746ef4df1916622d445f88d90ca6377c7c98f770a0e34e46f1cdb1091611cc6db4ddf8b52168c35d84c09a7316942d385a31a7214946c34db78b52169c2d18d2d0a4a35ea6d8c5a70b4634842928d5e88db047426a85f10b52168c23680411ece36c4219446d88da04726d8c8b511b2130435d84e31f2511b62f885a90b46387435d8e9d0981047626a811d08da18246d885f112ae378c6db8047269136c645a88d90be216a42d18f1d098203bc9ea446d8be2377c2368f9b12ae22e448085711f4911b62f8803b1ece138c7c7411d89aa17c408e846d085622cc45c88e31202134c2b88f8f09c63e6a236c11d0be216a42d38db100a201a421588b3117222fc4718901087e134c2b88f6d1ee213ac2364db18be236c4459842a9b63238c2698f7b08da01240d3809888db047494c846b0c123dec2d485a308da39e473e8e27257e22e445a890111b213042b88e810a9e37c435892910baa1e047318eb1191f0b5417a47818b4a169c05e82cf091231b43c08c8e88db3dec9ea8fae823b3dec2f88e89008e3d9ca6f88b3117a4a6443688bf1f263e5c08e89451ca504766d885db0bb216a42d285a10092047401880a308da3e1c05d80b7032a02627cbc5a90b4e0144034843f1eed3a267448fa49ef703bc2f88f1c9ecf10cc9ec84d29d1318247444f1d8b52168c2618e9d8db610aa711c04b0139134e36685a50b4e134a2b8c5a50b4615c26f3c6cd0b4a169c47184d28ae31e7c2b8446b8b521694332846a89ab13547b346538b52169c74e44d59c463964022974709aa16a42d385a3116622d445f88d909825d0c7d4845908be379a26ace231cb201142d485a309aa17c421988b511b2130435886531f5257cc78e46538b46) (ReplayFast.packedGroup 6 0x3bbe0208ee58bee185c9fa45c1875255e416142c1808202a4063882910664a4445e82c10b8210ca771c04527713b46444853c9d9305a4b098e509d8f05a49738e509d57038c39c4ea38c523a2274ec59707fd3a260ba95b89d074edc09d4e81979e2aac03f8b029cfb1cfc98b4dad9b5a3b3273cc445124139ce00c928e9ce318249994e638cea15442434e3f817a19e41674e2786560cc419a90cc9c2f385c194832f23bd385e87a832321a920d606985a9115622b442388350436062c0eb80fa9c171cdc7d64deb82ce551c1b94de78e221eda14dc88904c21b3c0848913101e0a6c29e4de38bbe175c32c4ddb8dc60c7a6e8c2e70559373e12982009697101c0b3885c965f2cd45a58b2e9b3b089c1e74d8b8fe606e42b6946e9b131cec1c78391061e0e926bfc7f72cb935ee15a874c98631e24b154c1980ae30362fb954e98170aac15485dd27610b2e16580b52cc10c1636783a906090c0e2ff8302981317742f2831d2c8d266e19d83a49333266c4cc803093d318f415d49e3831e277e123947e90cf0454b9f48198fc25bb41c74813ac0608e226ac041086611c6a4580c488cb320c1ed8c46880317f42fb860124e10d5623280c8860700fc26a43018bba175432a42fb8bc6176c32a42cd84d65c9214cc40f10161a943f442978e6e0e32147c30d071109d63fc81692c4e4a0211ad46b03f90506409829e824f08d4738840d181a05047059551007e0a5c71f82751dc654b419a8127183109d61ad840d065209d41478c18852f08d47388e0b007e55440a08c0d06b6102c20694ad1dc609d41478c1906563d94780835517910a3e130830105f60a3414b89e3103109d6206840f18120bec60541419c160c8411a8e7102824f147af4141aaa2103414c8c33081e302c13a8ee30642303411a8e710816218c433929912560a3c0848e3f06063b1c9b182cd1e923d7c32f85ff2b3a502c238868105ba0f6c3bb8140860709d47718c0d07523c8c1a68f00851f218c11a8e71007e5544206829913d2103c605835b04c2203c1478bc8853309d47718321181a08d4738835b081e0c0478082991e460d341a78e3f1bd63d940219551128a218c18189df051a273a181c35b04c2103c407829705262f1214ccc0d06060c0411a8e710816103c1d48ec726c60b347a48f5f1c16197c21085ff278a00fca05886310da0f6c14c8c0e84eb09d471f833b1e0109d62068321024e2f2411a8dcf1ce1049e11a8e711b9e103420581271e9e108c11a8e7106b6100401f955102160984207827510c6203c14b8bc4981b30c41ad840b081e30341468bca986310342058c30846b1f9c11a87d70446103c17986c50ea20bc2698c03d03ca032a697c5ff1c565c32671c6170c8132d6205840d06760c5a5dcc76127dd2a26123824b15112e0e455894b11de211c25f87f71ca205a494088951dae534c2fa8059252923360ba840d0fd250a41c88393078e367236ec6670d09159636e8e83119a02bc7188b831bb6012c98383211f420a142f98f570c1601142b98fa31172159449886ff0f423c3cadb8f329707385c07b86dd1d0623347188037015e3d5c5c18ecc919b3d5c70b80411772376c07b88cd170722f44198b8297731b7451b8e82919b3d5c4668e16974b01349474b3184c602a440748cf84c23f223e5c45f15851b763e58ddb119e1b7422f8b309707031ca9d80ab1da257ac7c04b319c2e00fc46786dd1eae2cc45c195f31e1d2e0e0778e170d623e8421795d1117a3e0441995eb2a763b42598c5ab0b62297624a9738940b20cca6148cf9eae385c01f860504f221ac45d88cd885e3e823e5ce17119a3e04af58ed101521f2a466ce1701561f2e7ab87c5807e18143aec957117a20cc96f46df9f3a4ea4b6446dd815e0acc02f8fa30dba0cd47508f568dbb004c70b45658d9e1b3477795ed1f19157e36684d8898f15bc12194aa89531c5438285ee88fb103c35687e8841b0d0c962411d841a04742d485a70a221494696444b8c4e113a0e5c1cf039508661a383ce841b047410685a90b46169c2898d7a841b04742d485a31a6104766f384a9023a0834277949e841b0474254875d1662379c2b287d30f9e1f443e5820d04321f142d385a31abe297453086ed09ca145c69784c7095a157c23e844b0e4217ba2b2c4a9023a1bb436f85650dba202440285110f96169410687c50b4e362c6858d892b0216942d383d507ce0f6c5dc927d19c51b762d185650b4a12a43e887d3023a1b742d38d87095a11144664565823a1b7425487d30f9e131c2398b831c2204742d3870d0aca14442948a05174915962d385a31abe0474382870d0dda1f2c10682190f8a168c28b855f97522cd465c963b1ae1131e2578565253912b646784b489532e0c5988cb51bc632d425484db0abd12a665a8b3108e612a411484ad2952389a254c473196a2cc425487db098e12d2254ccb50b42136c2b08227045612a43f48509096932d665a8b310b46169c2d28d87023a35fc5988dd09b631e2c2f7847d0ac535fe23984e50abd32d659885a30b4e16946bf8d86970713bc08e4b318a2234e45c18db0940b08643e285a7196a33ec5028b309ca707443c783ce9c83189c74c4e27846a08bc2d087e91c4e131e22284c69c4f143c2ab84ae9b03249c9694d058d56112c25a41cb839600c25a9c6a32c91)) (q (ReplayFast.packedGroup 6 0x56a40f743439f5e10941a184050f9228ec1f395932b8e18dc03b8461149910163f6823d1f5e4f5421284270852101453c8581294e15740da82270fb21dc4287969914e910163f6823d1f5e4f5421284290b4a1ddc0dc821b2aca246451687291f510d0e06980d12771085e2c5971a842714942138a430b16124a0ddc63d25010456202811528f628ea08ac115005e009c016801f085206ec4c8815f09ee16644cc41bb822a10a40dd89c302be13dc2cc8a628377092420287f1022a16cc2d18425084e10a40dd8843108e23b448585b70ace13dc0af8343137a134ca53855d0ca626c411387d913725414287849d1ca226ea0ddc405022a0c8421284290376563425b815f09ee159c2cc858504261ca452b4213884a10a4ac689730fe209242db890b12961d2437886ef0e9a23bc20d8213042e534c0c6846729c6295a233c0370c22042c95e8837117e238c48984d70d26566c728421782d2295a109c7f1049216dc485894b0e9a1d2448388f511de24342d182130a8e119c0c8821702d2131a2a3c2490fe216dc48385a3031a34d410b84c7aaba29ca109d4e314e61ddc9eb82131231119e01b86ef121623bc486841b084e042c95e8837107a22fc47188b90abe135c76687771ca2246402c959b1e8e119c40744b784921fc42d9842508520d0c4dd816929a6063403b812b09ee14e414fc5670b6e242c4a594f30e9906ee12487f108520a7c27b85670b6e242c4a581bb19b612dc4d6429f8256057c0c68167135906ee12487f10b460c8420d8429112606ec14f854702ce1cac1b980cd29b206343a48265021217d415a861700ae04ac01b92bd09ee20dc2b3928d1112244c2db8da7098e241c34a95048a8f10a44d6815f09ee12de2cc8a26853f1b4437787488377224c47782490642538c0dd818d02ce151a0ddc2490fe2168c214812b006e13dc2b385b7120e244414f8107027e20dc44481bb096e06fc26385479456144c51244c78e560dcc78087488377106c213842909a616144d8896f135a06ec4b294d8853f23d42b38037084e10a49eb84b709a616144d88343135a54143a683731696536416d86110212014c15a829f027e20fc43944b794e6144c524440593422a1412487f7080a159c2db8911115e12da202c9a1098e2a141248115085213dc095815f13924efc20244c7884a10a40b48167145d10163fb82490b4610942138429172629ec95a94a70aba28e432981b5044e1f643b8840514e2143c25d84b914ee263c54181690e520bbc1698a1a822b0454277971b14cd045608a8a3b28f6269a1a3c7290e5627aa1a1c42508521ca43958fa485a71a6c1694115822a1bb427784271f1e0d0c2458346896f4c1451d43439f1e04ac2f585d90bce17845098a0904921ddca5583d504090456277811502be3e3c1908a09068615a41a990de868f15a452c4343941215a4a1a90f8822b1bb42d98321085213cc1a383d5068612dc7d1910b21a2045426387772b7a1b52263c4c7295609244c844b78fe210942138429294e157411387d90ee2143c26389bb1322270c0b48729049255021a3c7f10b6610942138429068e43ac8748e3721da43bc2b789bd1322529c2ae8249036a089c11487d90ee21f6c28784b71376128c4dc43478b66109ca188fa328160e9c1a3848b136d0d1e2129101084e441c87c842922161fc437685a3048616dc483890912660d1c3d3877714110d1e72583210f3219942fe8ea121660d1c86882650a8e186430e8914a86b3a848595431884e10a4269940ba8160f6c51d540b93624fbe1f38a3aa7b30f9c6c553d5880628ea347c68f0d224ee65358f9714314edeb7184c4a6671ddc3f987a8a64708fca5a5317a9423c52974c22d0fd14b9e39b838aa5bf0e549c548cb89323e74465959c84bf097c01f80ab28b54a9e3f896508873045421688b32532238c407846f0872547244bc7f1112d3676185838b07121f646ce5295848e1fe4a1a5271848e33928aec5fd0d024b2c4ab515ba646021287ac6212d3d42ae1ac835d040928be517958d14ed3e8621284272d01160e2c18fa09f4726f47d189c8a0bf109c2cb848aa0a7109caf24e278b0a3e3a70bce271c2d28ce21384291466134c5244fc9a0a60adc82f4faf884a10a40b381691f5b28b47d4d58d14e91e967f38fef0f4a5b1a7d1cfa315013e964d6958d13753e8e2b58a7a9f43109c21495b2937b26f42b6856f14f126f64e08569137928ee7cd8a3a9f3f057c27b4f9b884e123a7cbc6af084a109c07684b69f271a8c2574f8f838e529a7c6c30b052d3d967b28bfc8e3b1c741b44f87979a2f7c5ee9459178d3e0e21991fe9f030944a634f7b84a2588a7bbc01b003207cc0e94f719ee20cc470b4f719ee242d419390aa9ee30c9419991369edb0f844ac4f6791f64c2445585671296595427b46db8db613127b2cb5128f630027b0c30b07493d7e317873f1d3106560ca81fe9eb70f6ca7f4f57817612227aac62f0e6a3a622abc55709ed33a63518dba99b7059ca694a8ba8f62a2a5e0cbd9179a2d34a3d8bde96ff336c5e08b7f07ce33a25e0c3d917813d4645b8f4f92561a0a7a5d6d32daa45742f9915a9e931c0c38785ee9e87103c07280bb04713cce05e848e9e4710bc020948c9e3b115c2ee84889e1f17341844f038c0217dc91b4f018d9e0c22003c5f7000d) (q (ReplayFast.packedGroup 6 0x9b413389f113da1fcc7798779115a229c4548855113224cc78a898105e253f42b393970f531ea4095832d0dda0d9c4f04983816210241368269051a0b5c4f38e7d1c16280c4c985a7295d2606058897f85aa0bca4a4c9490909157650a826d04d60f2c0e2855d134924de292859e8abb15741f389f08abb02c449b855d12f30a344e64937926e279a2aec26904ce4464136916f04d645a41e581c5079a1dc423383a713e2281c4d2856d0482362c2ae944d007e0cac301933f26ad24de136826904d60f341e587d92c1921ce0b487f10e5257f4a6987a32c7d1e9e133826904d645a415891268f330b5496440b193ba02c44cc87990f4e12ec4bc47998f320bbc4eb84b913b51e9e3cc89d6816327744c586a505de1e9c49b89891306263c1778983016214b413482ef1302263498288ab12961a94133897f0c6e5b343628873074525fe3ff826d04d24a044c380cd1cfa25fa49bc9dd0f32262c13486a504d60bb4117893713331e9c5054995a7be0fd2058c2ef004a00740584937897624dc522499190061b1249bca3d04da09a449b8e7d072229a439b930514de2e0c4c84937947a28a449b89918a5a267249bc9371156211c03f8cda931f201c9ed498b941e27743d38799140212e45054977838e36324bad181246a246615991468f4f27743d3891901c20b343e9940492e727c44b7c9a507b227b24b2c26d04d60874110896507a524664ee87a712320bda4b2c7db059925262bd8488923309a413586a510160bb4110940292133f247db8fb4918b099c1348895a0c641641588fbc90e709b4134826b0fa21f4c1c88851845e0bb241ec3db2e4520ee3b686548f4f1494520479981da1abc16647758ca24c423b9c26d04ce1d260ac836488cf0744233447388e65262399c6a905d9053e00f8257029e53bc08046f384864bfa378c7110b365cca36ac01f2e1d0dce3958167108e224c4a5818d06e61d2409594e08da335c46ad84b91ae91a5628394168aef4a042bb8e508d1f0b8417946538b8a3dba2f5cd4b173615b46a045e7a82e3d7ca1445e18c2e17e415986428b0701142c145d98e6618d22d4c0450216160e56e84328abb1fcca2584128a8f0f945d74541803e1e243c697308a1f401c80586d72071131e31088ce896f090c120823f1579119e136826b0f1e0f4a214c1810e7e572a213c2471c5e2f82212c60108651016129968e803f007c202441b90025a9a202cf9b1485007e295801e868f1cdc1c742d38fe216da14fc03b22b504c63ba87730ba104563958748805f3d6c9e8939c805b16a41694027848e5aaa00fc01f022a417c531401f803e144c0138114803f007c08a905f14ad007e08a801f0a5a009e82f8a42803f0454098802f004e00b400f905f133104c608a81310b06417c52c421382d24a52098c131108e22ac51d87f92ae504c6109811502621c7c0b4842914762f8409584f70b1a165c5304213822a04c438f816904261ca427c8425085216cc3fb8249068e14e47d0840508360634095829f09ed106e03b94d2880b09243fb81690b4e210c42388ed1216538c7289705172615049ea89b9093e21621fcd3bd2e090d1e0988213022a0d1c09583f920be26da1fcc2490fee05a49df8b92868f09243fb871f02d2169c21484f70ace165cb82890b11de39441fc8347084a109c067849f096229521fcc90b1126241c4bb93d507f2207406980d113723e5c4d443f9836a06fc4d894db2c220be41b989ac868f4f54b2843438bea231448e413182620d0c08a4213826204541098343a0be2872109c59b08521c7c7cf41318262084c0178027005a007cb8d8998842704c408a802f004e00b400f8597133104c60b48729022a28ec3fc82472cda04c4a3e88471296063419987488263091c3fc8429082e37ec45588ad0256252c48687490dda13dc2b3859b0b1a4e744e04115942e045409882131475085e0b48be084271fcc2f585d90bce17844f28995141a0d1cabf4131822a04c451d83e513c904c651d81150bd617643918529003e4a2c0178427085204c42698e27063a0fe4109927b042e159c2c0930914c1085e21481a909ed084e5119481135504c62f585d9022a1c8c21481310ace3e8c0a984f682634c2453f8a2314f2085c3799333129255a208ac1150a520454098852d14a504c60988213022a0d0c2968a5086870d0c1278a3a8687045428b83430a5a291a1a1ce27022a1fc40ac84290a5a29242b485b71216252c44a86ed09ee16645214213822a084c29689b484274fbc08a81310a5a084c2b787f1048616dc484893310a2241c47a818506420d0c504877703724c34b5693f3296e4b8c9eb80ab007a042c09e883b105a24ac06384bf25a90d0e0ac842909ee16044ff42138ade090c37694ab0ef21ddc5194131822a14b45264115822a084c5308115042604c482989c0842f109421487290e563eb2109c1310426085c2c589b6842f5c6c4db42138a4a163cb8d8a4284230fb4a524131822a04c4540821714cd04c608a8213133e29fc5308343131604c450c8fa114d6036c34d840482630d0c4c587ed047a3ebc4ba841b084a109c2148f97147629ac1f38ef30b5222ac45688a7108e21544528be1025a04c41778a7d0d1e101410880d91052119c53c84d30b02157451a94a70fb25414113850f0e5229d2233c56d261a) (ReplayFast.packedGroup 6 0x51222f6c01f297d17a600f94408bb7007ca434467803e4d321a1c01f27190bf600f933885f7007c98a4173803e05ca0b8c01f02e105ee00f817a8063007c0184271803e17ba00ec0b105aa0074178407b88b2195a00ec27100f603bc17d89ed003a0d6c16b83d501620b5417989f111f623144d288032a02090420888ab115a229c44988a51102539c7438a03140216bc4d98eab05fa1e0c28487e885fb007c23185ed0bb617a42f18a0700561df4a1f894d14150bee16b83d501620fb41f78467134a285450389f104823bcc2b693d9289a06e445688a710aa229444081ed28223a1c01e875a80f70b5c1ea80b105aa0bcc17889f111f60fd41ff89a508ce09045038411115a24349f38a0b0ffe2e4a00ec27104da0094134801d13ce01ec4bb89b5204a264c4c082fb12f602641a1407b84d209b44f38e7d140602c416a88cf05fa28444c0807b05e10d0e03f8fea80f71f0c4f6872902d20c8413882d707aa02c4136826704d223ec46289a513e21e4c11e81b70ff2564cae38413056e01ec45588ad0e3e445489088ef1d6a1b3c1a18e508f871ca40b482d707aa02c416a85ed0bb617a42f183ed07de119c4d28a15140e0bc44f8823d1de61fb4a3d85492b8e1f0c5008077223909c613880b1051a0b5c1ea826d04d2233c3d489e713b627c417e8389142205945e180772b8d1dd64038774919f17b42ed85e90bc6279c4eb8a12918b0b5c47d83fa85ff18f4ac942fd84da09a41ca92e6857f10747ce804127d50a465228a4f149509ce87082b3215909c6058828d052209b401282670bb609a42f1826b003a25c44f389e112ee409497389b5132627b413882fb013225ecb6688c500fe196422c8ff520023f7c80882bf01520bfc17e8f3704e50bee47d89ba84e302c414689e7136a27b4134826d25ce284481289931cfa280c4b8829104ce09ac50782fb0c7a1fd48d491cd210e45142bb82bf015209c2139c273119d26ee1fa82d692ef0b5c1ea80b105aa26ec1cb82f305e227c40ba8a1111f61fe44bb83f5134a104c2338241115a281c48693e7141615acb8249db84d209b4058828d13ce39f450189d7132605a416b83d5072a27c450882472b8e1ca415a958a93af09b413483932049272644688df0989270e08486cf2ae926d605882d504da09a42f1826b136926ee05882d505e202c416a89bb11f60bca4e0d5010d8926f68898fe91fb926ee00f80b105aa0b5c17985ed04da176c134839b074a0fd41ff873725b20e441198ddc937354044c849b7848e5bca4dac3892c8e089c3ec83d292e725cc24749b19cfa0e8a4d7c041085926b683182b3210d269e11592e892ef09b4134839d12ee269a017c7f3005d26661218998912f090c44b483d8fe620f2465c5fd119526ae1ea8f70860b0c9c18249a98f065a924d3cee905ad26861ca8f8c8533093c544428f8b560a620bcc179051d267e1f791968b4b046c65a40e9803e0b5405880e880b7169402d499d880e55924ccc7f125f9263e01f9534931b0fa4b1847318b4e1cc24c4c40726d5260e11e92fe80eb03ac03a49798ff203324bbc7d9072125ce24a8589091123ee47d941b141523ee4b982d707aa25dc4f8824f11f622b44868a1513da0b4c2338569140d25de4f883a712e60b5c1ea93090ace094c16b8a1507ee15a44bb8a0692e70b5c1ea87a90b2a27c450593090ace12544fd455d8bfa19f2138c27304e20bfc17e88ce85af27ec16b93510ab925be071929c8afb0dcc48542d7934a0b5c2ae857d27ce26022bec97b0afa27c44b782d703721694058823f01a210244b9826d04d2260c4f38e7d140605a44bc498382ce25e629489928afb0b5c2ae857d140d25ce40e88a7082115f6402857c92df25bc1ec89f092df09b4135855d272225bc518495d8ace220a3d3c8fb26360b7a16cc71107490b5e16b826d04d615749c8897285af282c4d2824304da09ac2ae939113da06dc3d3898304da09ac2ae939113da099c89983b1016209a488c82d705b225e44f389f10b4602c4204826d04d21ffc47d88ad114e086c4ae891492f325e4058498394162694121826d04d615749c889ed036e1e9c13487a9130645bc1d889a5016227c447d88ad114e22944408e871402038c4c08eab08c6253450393c313f525362b5894c930702c44c4826d04d239f450189f1139a23ec15988ad13065ad4508498992f2279a3d3c26d04d615749c880b105aa09a44f88a0b139a0bc4179896f0ffe45a420987a7051a229c7fb89e7110239f416e8989136628024c5c5132701261e40594048f5302c416a82f08abb15743d480b105aa269417880b105aa595c179455d8f52157405882d50bda176c2f485e313e228544e689a513da282c3f983db049e23ec45588ad114e211c440898105e2261c7438a011366262c22289f4931727644c4c0250bc6116c22a498781de2204058826d004a099c13485e304d60a344f38e7d130e449c3d382dd05663fdc50091b32ada26ca4c3c26d04d202c414689e71cfa280c50585a30bda099c2ed85e90bc60b64a8287250e520e441c58a0d02ca05d44c1839513260ebc4f08191226609cc4b4495d8e4a594a454c2512e2d1ea62ae81d5135e28544c3826d04ce27c44f68a0b0fe63bcc3bc81b70ade22b445388a910aa2264499895d0f523c524c3ca150aba07544d780b105aa)))) (q (q (ReplayFast.packedGroup 6 0xc844df408594fe0a1c0428e8f1e820cbc5408e5a850f02142a48565050e39bc19a84f11c790a1e0428331066608ce5408e28810b10e42a48565050e021427495ed1df502161438a7d087216a477d85cb1b7e2a14057805f1dce1f8c119828b07220ad4509805514fa29a421c8e33006e0c842fb8ecd117a22d44138815010a190c0c295248b530c8405087dd045a16a41e8828714aa38c401e8ad1015e268c7cc8ed91bd23da4211810b04c602a450993eb1d992b46190930694ab1f7411685a907a20a1c71289a38642182c52a45a995a20a1c53e8a690642089411681fd150a02bc7189477057a0c843cb8e250b524c1c6f445a983ca284c01e80ab1f32042c2118f690bee3b3445988bd0b52203c4198cb713452b465688287950a38c41998e070b5a16bc53e8a6915b6576c5428e3106663cbc3668423015e17d402a82871d8a098c56e891311663c9c2178f3e95bb199c79f4287950a38c41998f27150a38c419995eb1e5602ac01e80af0bea0c849dd8287260e3732143ca85015e284c45985ad0b5e29f45348adb2bb62a1471883331e5e042c2118321101e0984006837705c20a1a56dc4391dc20ccc7194a7d864229fc78f8a7d1dfa0cc41998e6b1c6a4f2c7184a7d94fe3c7c53e8e6b066a2a0471a4a7d950a29fc78f85490aca29f4735833509e238d253ec5ad0b5e10e476d95db1e1a29fc78f8f051e3629f405780550d9a108c1908e01085e22cc7238ec3076e4a2c00c801b2b8529f653f8f1f08723b6c3068f1b0baa02bc02a85ad0b5e576c78686cd084638c478292bf1166391c76183b7258629ee01482d094ab545c5a04439864210e41938325064629544e3ce5b1d1e29ec4e34a559c9e02842a48a7d0ac910e652a832d08722b4653f8f4088732954196843914fe3c7a21cca5502560be42a4856508722b42544c4331166289e4898a471d1510e6adb8a550872182caec4439865a37a401b832d05f209942d785ad0b623da47128a27083a57645ba85d30baa175c00b80190036122427084571f163e647be80ab0cca10e252ac2f90a92159452a8a811c6a2a24568c4ef09952a26b758d4294f73c7c7388e8e94ab3bf471e8a7b14aa39bc7388e3094f729ec71e4a8586420282541c01705592a062a484f10ac929fe2a484ef0ac929f627a8e2894f7152427a856494f30cb49d34a7789e61dba53ac88910cd29ce51b8e8e94e329c4022803b1b6929c672180371ba529be0228aef1161295652a8f4106463bea535c6290cad29a673889c694cf0ddc1d04a6386d60c6a530c0451d05296671682b11b69295e022813f269610b247fc8ff1191295619583311dc1294e6138c290ad230ba528c45f0362293a50ec5ad0b5e132caed8a1d1c91293e2d585af0eda14e2526c5af0b6211642254a4b8c060cac88d4a499e9a57ac7654549ab8a152251dc6cd0d9e28ec73f4a478cca199c73d95eb1cc9291636789f0948716bc2d68eeb2bb63dfa520c5af0b5a3bdcaed8f94947b1bfc2e69342947757b47334a39865a5caa51ac52b0a5a0e8a503ca07174128cea86839c9463138400d928e93cf091c4f34415849e1ca420a47a781b61a6c3d34a2383521db41d245498b5631f45118a330ad234ac51185ad0a9214ac5184a33944616b42a48a310a56348a514ce350eda350a511c5670fba1f546f38c810a9315245e84a1795b215a45684549942e288c62b824f0b5e1fdc2d685b118f231dc63d8b050e5205a476b8aad05de304c2a49304944728a45114a31a9ba35e2517c5ab0b625ce2516cc010ad22fea514c567045a4f8a511cb610b5a15ac2968d22942f16b450b8a231451285e50b84f30ace57a2515ca191ae6359c2b68ba8943328945d78569174d285e2b3822d044a07fc50b85ad143228a62d58c7c944f3bdc1968fb0944b15ac2b78d6c9437286c65c4a2398f615a46414a1d9f320cd473f44cb8996396c714832b1c65132e2658efb06523a3a50dccbb097232ca50cc4b9175615ac6b44a178b5616b42d88d551aae15ac5d14a1589c23d4a509c05700b20352508c5f50bf23a3a506c6cd0d9e3d4caf68ee69417165c388938294130e3c1c883930639155e2a88556940f2de45c24a03962a2b9c1ed8ae8841b0d3c1064a0187b64c2238bc019004202e404c81ab2de908661ac82188e0f1c5c383827093ff1b3c2fd87a10cce1bfc49d9291111217024fdc0e701d617b24fac6051d0927c6300879f102e4d220edc6070ec6076a4f6c335219527ae3c195b493cf05a46fd48099012501a4eac01d13a9231e0b38169118d273600e89cc8c9f16240e389dc80e301c46d746498c9e192413849e58e2220044d449e1930207fa4eec25303fd276e8ab832d2265275e07580309377165c3df48a98b0a071c45449b5aa9611024d2c10b09b10f261e481d2910f221c4a948918ff225e43958890829f1f843e9876e8287050c0a748c7918e43d2315c62b2e511056b508414803f007c7a444a9803e12a2015c01f0055264e00f8db08f17007c3c5446d803e11b20e5c01f039508d600f82349303007ca35497b803e37ba104c01f041125de00f8eb892e3007ca19494d803e336247dc01f2e61064e00f81928d4f007c35348cf803e596a462c01f15b5229600f8df690ab007c75347c3803e53b20e0c01f03811df600f94ee8eb7007c6a645ef803e) (ReplayFast.packedGroup 6 0x2a452441e3810a54f20dcc6cd13e9003600681e31cea00340f18db91be6097c0578a4d1cee01645408e29083a00d46cf80850a92159411b82250b6213bc2718e8f1cfe180451d842502164ed4b6088b3117a22e4598818911c621044988e652bfe136495e96c92bd606e43bb87ed1cf6040405584a301ee2614407425f950238a420e80351b3e02142a48565142617dc274818909de138c2198e8f1cfe22cc45e88b91476042c94c88e3108224c4b6095ff09b21bfc09f8b310e8e06e43bb8e652bd639ec055880f0b9e098423784a3099d08b607b896c83c708b40f18a811c85078e0f18e0f1ec602149e2886b106220fc2ff80390a9215942718f530846042c4798f4d04be56a403c813c91e757ac9a28eca90ff021495e8f9490cb30749848c2883c7374c6d9808503c622f443693c51bc913a604285490aca39d42fb93b51cfe13a4af68e8f01aa399a3f1c2492bed1b7e43288152ab1160e2eb865489973cbcaf68ee0845b0214750400d801a1524271856481ab180453c400d801a3c3453f800d1e3e1b346e280850a9215942d084f11e0a38d453886012642109408588b3117a22e4218928d11c621044988189134a57fc09f86ff03721fb406a84351d3615dc72882b500ae16d47ae88f32a9e03445a540d58a9215940428a7f001a3c7c3668f050c0203546e2822d09e229c421288b912621bfc71a810b117a210409f88b311c6269499087ed037257fc3948431030e062445a88d91e0e11846d185490b4218dc3a68951121a086c2db80f3093e130a116cf1f010a15242b285ab0b5e138c27885391e1a38d43a186cd2d823c1209bc4bb17d1035600685490aca13c49bc400d94d2003453f8a711ec604dc05785f3001a01547188a690b5e16b42d880d51c1e3da4aec8b750ba617542eb80170032006c2448f4d0156199450a85b10b5e115c7a2842302161b342638ea5055a0b54170887f1d9503562a4856509c6160c7b4400d826e02bc2fb8e31010a15242b284ef09c600346d98dfd1c4a387c70a8ecd086222e40c2893125de381c1a5822c801b15242b284e309de04dc7188045083a02bc26588b3117a210406a84632bd61b7c509800d1daa3e540858b30801b04dc057841d0a92159427784e3099622cc36f8a13117224c445e88410bee38c402287e3001a3b3c79781e50a991f8e042810b027e2cc40ea81e51d8a1e5c1a596c90fbb1e4c1ff46df80aa37a46ec8de51b7a16a63668e4689973b340f1c42f1bc9035609b8e31015e15242b284ef09c6078c006810b069617dc022841d00aa02142d785b1027e04f411e81d7099637a46cc8de51bae1b3421786650dbe22cc489879b0f2a098451080d5143d132e1a58ecd008a042c20e8a1311662cc4042813d030a04fc0ea85490aca13bc1168f8b1db202ac40795e704ca3bea116c0850d9a08b4b60400d869615242b284e309de04dc0578e31010a3e646ec8ecd11664a3444495d916ea28cc2e9801706d63d749e7800d2b2e3bb20f1c045010a132c5098ecd116622f4420883303c6079409f800f1a61078e47192990bee011402a80851b4a3cfc7958f411e5e567405586650d9a042c36f92bd0abe57fc0f196c1027a1fb43ca823d03ae098406ac4a301a9132e6e68de91bb23e9c9a58faa845b1d0c1d2413781420d2c19c835314d209bc5268287044a08b40fe8a71010a15242b287dd0faa16ac2d687b90b3e138c24795eb0996160c2128601116622f445c8841126216a409b813f0dee37347038f291d8a016459846f783ca387c9778e148b53021471e8e492ae23952265cf410996271a2c1cf271c86383c7b192e51ea5132e77d8fb11c4a4d4c76c4439abda3af2143c41d083e3d12042ca7d010a0a1c21c96eb015d10e631b8287010a29f43f282370faa089436282f72b6e0402143c5490aca13c453f808507aa29f450e87e308723a3c71482870e861db40578a1100aa042c6cf8a3b1cea3eac45988b9116a238c4988815134a135c37b863f09f61fbc3bb85490b421adc35d93d2850f29fc50e84391c52042c7478a3b0fc6108c26585ad0b62160c2d4845f050e02bc73a8e5f00aa28440228fab04c20184459880f122622fc051865f0cd6122473d45a9887229fc2658a7d064226fc72f87e30c42098421c8e291b7200dc53f8a1d1d1e28ec2118e750c022a222c1ca7f143a10e4714810b1d1e1f8c0428a7d064215242b285ab0b5e14e40c281b114e239d46dc860100b2160c21981d5117a209c04080ef1d3a28ba21cca7f099629f419089a3066a350c5148a510b5210e452a8a27149d295653f89a314fa0cd46a184390c06294453887e30b5210cc459928d1452132c190852d14ce38b452c862129760dac1ce4a27830a578c4df8e2c934729fc2658a7d0872268c3b68a510b52540c53f8a7d06420ac44df8eba934729fc21c8e5b099629f419080af1f5622cc45e88b5104e20544d18de90362289c15995df0019289ea818438934722fc3f1860514fe396c02182b725d51f8e53e83210b5e16c44d187e32742293459d800d015e16a402a84391d9a578c45988b5030a4a3440a8f5d1b260daca9249a394fe28742118e8f147639dc2678a4d167602bc6dc8a11134622cc7668e74934701541308a268fc729fc72283351ef916a653f8de9066a36d221cca7f1ed20cd4721428794fa)) (q (ReplayFast.packedGroup 6 0x346ee4371801a1b8a1b6c00d298d04860068120860700342ed42fd801a519a15fc00d26ed0a56006895a850f00343184239801a4a5a119c00d0ead089600682fc83c700349814117801a045a057c00d0fd1017e006823880b7003437094e480ab012427f4005801e00140634013807e00f4856400d80aa017c119800d00aa016c51b8012810b1714237405f80aa016c1128041010a18145408433117a21b49e28e5480b701542a48ded0ac9015653f8085044a011421688bd10da016c02a800d1f6238949e28a7280b7016c112860100aa003404285ab0b5e1b349da845f06e25b0202dc05f148208943008045086622e449888bd108222cc44480550c6e003403b80850b5616bc2d686cf01aa042429e890506125b0437f84070cd208f43f6805b256226646c3405f8b5e16b402f8287015e098c33395dd044a18040228433117224c4459888900aa18dc0f1841d010a1b3c06a81090a7a5b0437f89130fda0a5495540af80be08943008045086622e449888bd108222cc44480850a9202bc36780d50212241418486ff047a1972057c287044a18040228433116e24ac0068055010a02bcaf58a430cca0afc33e903d0d621d0c22f865a857f0a1c02f8225010a0afc0ea8dfd14ad0afe3c980af0a9215942d585ad0b3e57ac2474287844a18040228433117224c445e88411166238c02a8637001a01dc04286cd257a5b249da95ff2d8208f43cd92b080bf08943008045086622f44368055128a017c21c82bf06061e6c2e78286860708943008045086622e44988055001a021418186fe850f16c400694d7044a1e84265836d2bd6290c465828686db00347328ebd067e4f2215fc261044a18040228433117224c445e8841116622240f180850b421b3c06a81090a7a24141b683090dfe08f4203829303ae514415f95ad113d10e61128601008a10cc45b892b117224c4459888900aa18dc006808508be10e42e4879b0b9e128c36780d5021214f495596c08b9f08943008045086622f442088b311c6015431b800d00ee021436692bd276a57fcb6081dd2561128e04282250c02011421988b9126222dc4958055001a017c22f84390946172633e85738b9a1bfa251c5490aca1e8426584e3001a3b3c77685c91d5910e61128601008a10cc45e886d128a015400680850d62196c3a196c1060728dc51d40af88723b3a02fc2250c02011421988b7125622f441985b1001a01542d580a925a61ac406380ef0f9501560f18225008a02bc2b988b712560c0c23195eb00be0acc02a82250bee003425184371f623c6c2e58e8a894700343cb8ec30b96399202fc30308c6089402280af0ae622dc49585f700be01547d88797086f1aec9694055860657ac1128045015e15cc45b892b03c610dc2518225008a02bc2b988b5102a17dc02a80850c7e5b0435d86cf1481128e11285f70a92159431e84e31d9e4b4c7ca44378606118c1128045015e15cc45c8931117a210445988e30bee003403b808509450c0e1128045015e15cc45c8931117a210445988e30bee003403b80850a921594181843700be3e2c2718f7f0947042c36692bd0abe5b249da95ff047a50440b493fe886f02bc11280450ae60c0c7c488b91262078c00685490aca0acc7858e7b0b96012c7c58b751e564bbc2718f7e8607089402280af0ae622cc94c88bf00aa078c04283030d7618f421b866b0932017c2208fb100125b042e6846e886f003459d8f7886071f943ea86c5044a01140578573116a20542fb8055001a01dc2d585af0c7e10dc18184a30b9e123c6b08ec71add173e2478b36894700342d5848f1a4e35bc04b84bb15a90c0e3f287d50d8a16c418144378fca1f5436285b109320c0e2478d5883c7078c458822483c70c0c21b8303116a20540f18225015e01542fb86410d763a2c057800d00961aec142860b1f6110de0068a3703c629fc7474303801a173c51b85cf03c6128c1818e8b148e078c51d82250c0222cc20e800d0b5e16c422f8bef17e2274421b89128b9f078c45a881509460c0c0578f911d1622e449888bd10820894022800d0a9215940258f1b16ea3cfc27186f710fd128e59d800c8607089430088b5102a078c73b8303015e015448b8640860728dc00641e383c60892143ca371ced097e6ad8ad7097635c211bd53311f108960068b3b1e8a097c7a684991ec629fc7b48a0d050e17ec2e784a3010a08dc2d582250b62383c24783032e721d4473a44a38fca1f542d880af0d8a128a2e7c665093200343f287d50b62117c05786c500aa1aec536885f136a206c004846e84bf003459d828714fe3da450695eb1d963d8c333825f08be02bc02a8e47124e4aea12fcf6314fe3da42fd95eb1d9616ac2d8825f01de2b0c35892d311e6249a12fce0f04be57ac7658f630cce173c53f8f69010a20fc73a88f31052249ca9d9343007a3c9c1ab8e4291e757ac7658f630cce29fc7b485fb04c6383c0068b3b1e8a0a1c506929112263ac4307862105aa5094752483fa78a00fca9945cf801a02142e7845f183d173e05785cf14fe3da42fa8055001a2cec7a28287141a12647a695eb1d963d8c35d8e471b01173e0068077010a15242d585af0b62330465f85cf1e0a06c4589824902d2510cb8245cf810a16c4656852b185913a62ef85d70cad133e310891289471aec699425f8156) (q (ReplayFast.packedGroup 6 0x392602386170566293a214c4290a71391601d8a429c87089c1be8e429aab0cfc6aa417182e605c41d14a43856a290a721c3a304ae348a70fcbb71c3d38f604581c11c6b24cc1fd4a838506234c2e98a829c674eb4a974e31844e344a717c4890aa61252716c0bb03961222714d12d07491b6e36d93489c4f181415895948f0312642628781207538969c2886694db093c672466d8cd6126453640b38cda02ca6b3c3ff07f60cdc6b348c18f5a0fea059c0b3093223043354e1faace05cc65f4e1780ae0ac4b334e158cea1e42707c26b099619dc6fd4e0b92aa0172703d5cb0929380601d94f7010137f6214849491e71fe44794dfb881a09c439d83712c8d131e20f84c69bef1264ace8781098937ce05c80309bdf1cfc0c0838f067239f26f6d261248a43cc06a91dc9bd3113c2288de78ba655226f2c28311a6175400c84849bbb5b3404382870555376e19f834b071937660c0873f06160e426ebc6250e810a96152803095eb280c57a4dd390061ee26e6c54906e20d9a6e2c6e706c1332e66589b69b7f35246669679173536f6aaf80009b732c6c6808e5119f536d639d838c9b671ceca174db187f6597c1ff4daf817254526d5c7251141369624a857b2b7d368e39d83908acb15242b24d9f995a0fea118c223046206ca689c3ff1a260fea6ccc0b905a1365e3fa874c9b271fdc3f68d968f1b180430296bb22c91e261e987890f19363630385490e45362e18583fa936b26d40574d8389e2289a2f4c0dd0bd1360619b834d025132b620580af03c632b26b4c14d00612bbe3c483d28aab1f646b442cb95de0b2a1e0c3c10aaa3dda689c33707a52e3e6898bbf0322211c4859301171d35b609084e09ad319ec39d4d678f1e56aa5bcc02116f1356e00684569aab0f4c1fd4d4d88ee4a726a1ccab1636340412493609a6b174cb234d33801a1152691c7ab0551336e3ec83bb072116ee3d785ba99b31cec0574be38fb20eec1c64b5187f654041fa4af995f22d440998be299834524898832d215932ee65d8460997f0e3c1c883370749134e1fd859f09c6134a249c3bd26c60fec0f984928ebf451c3af90e29977147cb434cb79002132a544c8d30506005c5444cb58ade34d2659c393285d32c612e83a306fa017a656c78904e1323e25d8cf897f7092454345658aca13da50cca1926111e363c6827097e3123c2c495be97df153cadf45bb8f6602ba0fcc1f90b7609725f4d4c52b7d1cee39e873b04e12e9e16885e5063d2e6633a80ae8ebf0ca48e747538ea61d7c0574b798052060a59dc12109ed2c56278848c96270dc49424aef877a017a074c229045e03a4b54931e95cf1d643b580ae95bb16b41b14adb84a207f2568d3a3027d2ae60cb81a300bd106e54287d908352a262e982ae950b1c4c540c8010f7129fe2fe86db12ad29f628a941694f31f643e7876e94e75c1468e4a71adae0e92536cc8f098929a636d8ecc94cf060c02f49c9a41a0cd486b453d939214f252cc11b14212956386836894a336241d14a4f8bee4fd2526c1ab1493066402f4a478bee57347ce4a4380ae185cab04a41833606b402f4a3b9302017a519d35d2a7528be17d87b694531e2c4fa4a15942a2aaa513c3ff2bae0d92510c0bb00bd15860e58560943f047c0c14a15942a31a250ec76d0cb653f429c4a15897631ba26cc5cd0cbe136429d848891e71cac4794a13aa762cc4414482f807a20bc0644a1186e20c6a506d4291c16189432c4a0b8ab627d633a848889ff551427f49db941608924e8d6fb0831271e25d8bee85770a3415d49bfad462ae24dac78b00b526962058541015d268e6178b59183a51ec61449998efa00c427081cb08f202fa4c2c93300bd10566398c7518d6315420a8c6e92db10b41ff495b996232b425c8cae92b315bc2b48b989267073448bc1c9006123e605d848691e70a3495448cd8efa0402458c2212871225e206817500bd21fe129836c90eb26cc313958690bf385c4ed90ae85770aec43a930490b70e4cb4b481ba6fe123a409c0e905d91fa61708e3e8f5701bc035805e80ab172c930805506724774367835121e60424190804b1c4602640778a37050a497492285f12d8201143cb863d086622cc45c88b5111224c446c83090dfe1eac0db88970991015603b8055279249723d5c5cb24c23ce479e93070502491419c90f323ba255402e845b2495015681487ab22aa0acc8c4839b00ce3cec16b837d0fd243cc024805501fa03fc32e47e986ee47741b5909122aa0ca447c886311124f3c433926109ca49523d5d3072051017630080410d9e107c08492bf01aa0cb43cb88b3117208f499081d7111224c49e783090dfe059c3bc87ed0f5625644998b3100ba216a3aec03b0eb905fe2fa817e8fcb03fc02f47d58786017a3e5c32d279d1e5e482934b08491d5e02485da8e2f286425046f781da4cd2371c7f7019a4abc66d46e18172017a36cc2412be1197602f89810bb501c609187c2801b00340384631801a5212315c00d0c55182e00687168633003418c45db801a543a2e7c00d1e85065600681948b9300347c045b1801a204a2d7c00d254506be00681ae8597003416545ad801a376a23ec00d08f916ae00688cc8b4300346c14565801a1b822a4c00d0db113fe00693dc89970034b9b44a3801a36aa237c00d1d2110e6006934e885b) (ReplayFast.packedGroup 6 0x5b342928bd117b245b44dc8bc317be0e242b4856f06822f5c3278b4c9a6b0cfc72f838a846f00fc11b4ac9811203fc07e89cd0126023456489b91c6a0bbc0ce840d00be34d46aa83831b433a9424a4d559cbe50ac6c5838a9a6b16fc19f8e5f1a692b2604b80770a263a3a466c1591d71119eb668bc081130b2c0ce89cd0112119c56482571d7205540a288cc95930bbc62a8bcf182231cc61a8ac91605348eb6680872826348a233c52d0a4a0674177808908c2568c4e68da11372119cb6685e91a120bbca09848f1c7e3552233cbd922da2f7c2b78569169a2f5c12984669b430bbc1658da08337094c75340899d2202243f3819b0122022c07e80ff139a017c76c8e3d03822d444c84e91811201dc62a8c351d5a2c0a044c9cd011a024c74889b91c6a0b2c07e80ff033a0bbc0448d09091e125471f8c418b323552044c097064202242898c40811302240934c41811a024c71a809718823c6e27784949c6b260471a4c4194ce017c2d8811f06c92c3e6318b0f1d5a3102748c2cb05de025c6d0cbd113d7304c62b8c81186e2b24582471babf63a3a165c2cb139a27ac38982091b42165c38d49eb85961b0440389cd0eaa26941fd942b0e370b2c383c65118cd0aee62a8bcf182231bc15d8c34859706740f9c9cd100e1b1434f86a10e0e053a0cece9113d60b2c0f9819d07ea102c3c28f1b0e3618dc21c87251e533154639968d16bd1c6e4e6852910061b146c087098e361c226c0c5671acd06764f58f1b069606a40ce81b104ae27346c08c669e4f317c60a8bd9187a3274448c28d11213c7e62a8c732d2a30d2143c35b050d3c6e29689ea9d2314bc4f5c1f3100656844f5839b05960fd43c283a5099659140f988032b4227ac16583f50f0a1edc2c68f1a95bf01dc74749ebab420b2c0f98803139a0bbca80833715be0e8c20686c51d2250fc4f58f1f0e7e39f421c85bb2b46508478ac9b31e293c7e31b88030a7225342b14e9183e6540440189cd15be0e8c362840d2b420b2c748873f087225346334e9190061b1474885390b1a2872748c8030d8a18dc1d1840d139a25342928563977e158a56fc1f32a02200c3b686c49493165c7b587098e120d0a2b1c7b7015e159c39284fd8fc6562c2508c9c859707cc4e683f305960e941ce840d1d2206a42ca8253282a159c2ce96fe859707cc3b2876d1a12166c6d041e38bba17943a081e283e70b2c2b181f309fa2b7c1ff89cd07f6102c524819d18ce095c6c0d413020212542718d809493095c07e80911c7a29220f9c563139a07cc0d885e883e7158c2948563035206740d8825703e60fdc0e281ff1e37159cb7f41f3939a50541a581f309c63c6a748c25701fa070452445639d22261c2b14f1b820236060278d809e2b122c01089f49c63128477e8b0b02ce30f22b1ce911c620b2c17785630bd6359e62a84a118dd158e1fd8d6703a21e3c2c08e3f0ac538c67488e31139a17a2718cf15074a0cdc1d18e910596559c177848f092a38fc2cc83fb1ace3c6c6848e5f1e1a0f4c718880b044e568cae54f1b85de509c5a78e7d091239044d94f15900e3a44165956705de1db424784951c7e3c342c48d669e1b1b149888dd49e1728acb7f4e918596319a6cfd413092238fc1e942cb859614ac748864d0c8e116429683a3081a1b0c36089cd28262f0c785967d09460dfc6cf4f0b9786504c1d1863705de508465f8d890fb23c2c24a881b0b32344a785cbc3074632fc783c7251e0b2c1462b959319013a9e64196ff18fa15bc5b04e91859614ac1778e5f08c214b4ad183a3178632fa165c45f05951f8e62f8c5b18c61f8c5804e8f960a31e40b48f008597025c4e680ff01fa0234049852b074610341778e5f0596123c24a8e3f1a1238c41be8ea700bd38c665f85991c610b2e1d1840d01fa03fc03b89cd05de3c14a12837d0bba017c1658e9111f23a3c0184f059cbe32fc0b28f01960a26dc62b4efd894226dc5854efba48643c492f80d523b53bde2fa8a429ddb407415a91849dd7003c52b4ee9a2ee0ad48074d4586220c541cd49599a7a5b622f5c5eb12b22e842b58d449dcf0ab40108a289dc3096c0804edba2ea0acc9044ed9813a24cc52049af844e02fc0b94471808211c44d74201a826080276ac30b07953b3e6928ced1a5651ec5ca4d5b84ae14846ad4ecba8262ae2762c3c71d87048c18f4ebd8f1e553275dc40d02e600c402f8123072123e60e588f89d732f0c9c945e984a64c645e194130202128c2f449dda82627726d4c5f71b5218fa756c167136d356ea099319265a356a753c0bb1d2200c2533c2bf14cd32ce1ff83fb061632ca6c0cd810ef91eae15694130f553a96278859909de0d941ff4e9da80a14e274dd17722760acc90b4d43a612350c68149ad935a4162044c0892a7a39a2748c98103920fea747c0bf130207341fd4e8b9a4234a45938ced1d0b05a4ae347a7851a1e9a741cf6517cd39fe71e88969cef39dc73d82b5230a42e48b7943d231539ee921925f23b650f48784e77a05640747e9943d200539d685c80d522dd39be815901d201a0a0419c8fd301aa400a6dec5f3056a185c6de4e6b89de1ee23f3c7d70fce1b12733d195074539168ba8e4523fd3996034845b1c45397e3e895ba9cb70e3c1c88339074939561fd83ff06160f4a727c38f1ec20e42725d56f1f39)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d40ca8bdd179a02245e387f90826229c440820d022a2f240cdce5f285104565e687f9082622ac4a5872b022a55a43768bdf17a259144c841958a5e04d6044801f178e2f340ce86b101de2bdc12384111156229c440820d032a2f743fc89f7026a066a0cac01f179a022457b82470822229c440820d033a0bbc4038bd1032a05940b38347179106565e38247082222ac42389cd032a063409985e916990836177820d178904d63fc8247082222ac4a588ef13ce533c72892812c3e04d437a936c832b01dc07f80fd1d5a26dc5e48165081a0a5c40c805f06e255f200fc089033a007c0ca86c10d860aec1b6844d1d72193c1ff83f5085a1e14312852d1ed61962226c36d04ae0674044819501420aec6e18637003e2734177844d2e423b2c06e80df0bde5084a1487251842315c640969116c111360ca8637003e0bbc448436d85de06540ce8089003e0aec1b6844d0b1250845e180a11b861b04a0984a307fe0fd42168785070a165c6cf4589939a2f0c05086c30d820bbc88f95fb071e189474e88950c9a37ec5eb84950cbe01042cc87dd259d11360ca808901420aec0ce82ef26d2447c358844d0f26158e341892d1176225488f842f17ad113604482bb0b120db600f819d0112065405082bb1b861b0431b82ef06da113431487ab04a60ffc1fa8f070859113631b8bc31e0e0e3a1b6c01f05de27aa15dc1950c6e007c044819d05de03fc07e942706da025c6f1844d112212542cb819d01fe03f41779427012e378c22683ff28e20aea226c8972afa40921b6c19505de509c00f80770d861b0431b819d03c612541b6840d0e0e57eca1f87af0f6a16742b1436d891e117c2264195811206741b68195132a5b340438257139a0bbc69187ab02ea5c842e985dd0bbe1a8439e81431b6a25b44e2499584ae234c5e19454832b0db4044819d139a03f4983809701160244043899513b626440ca887516a1065612b81c10b3a06524edc36d012e319a4cac0910116025c07e89cd10ea0fda1b6c08906da26544e68589100626443ed8a48932b0db400f808905de26545418bc31cbe32fc4f54995833a0db417796cd2b4624662308c668a8326541ff436d81120674177930706da1c1c4c896ed0a811c1e04487068a83200c9888991135a03bc24784951d361ed42c380410a82375450288bc8e0f50ac1ff45419e063e721b6c077003e0674177836d100635544f5436d811203f407f8077003e0bbc1ff83f706da27ac0c08e8e859724648c0401f8112067400f80a10596370c2a0464f83f612522a0c0890a82007a2c4c9cd0bd20ffa2a0c6c1139a162436089cd07ee15042d742cb803e0674044852f0595162610485ae85971914328864b0d82201c4e682ef2e020b2c39b8dfb134a3022165c7070596102c1fb935107e90b2e328970101fa03fc322864b0d8227344ed880707fe0fdc0e289a50e6a299a00fc807033a0b2c043858904ae007c327873714ee5c824c3d5f507fd007e04880fd100e273472f86c50ede1a7c3508a41003e38f22c4c19d05960bbc29585892d9a233614595a3136631546088b0318d21c6e1238e8726361042327c2cb100e0bbc6848ddc8b1314ac0ce80892ace201c6338e5f0d8a4c4424784950ede1a7c24487b50b120ffa165c8070e4e05e60a786c4811305e40ce82cb0112164631b8bdd179a1fe41778bc5082622ac453894b11024a045ea80cd179257ec106c28b2b463a1c4d98bd283372f54afd8bc882f305e438d82cb0112066c0ce8591119a103436186c1139a0bbc74e95fb0e7e083432795a3284210e44d485bb1e2916460bc819d119a022438d86c3280a0b2c044819b0e3605e431b89cd0bd22efc78f41798e360b2c044819b169e06744e682ef01fe03f4a138495091e16440bc95fb1c8226cc4c389a7912e02ec3e14987aace16042444591859602240cd871b092a123c2268091011603f44e6887505761644a3883fa90eb102c76c42bb85de18dc03b82ba889b159c17780ff00ee2d3c36186c10c6e559c2cc8987159250fc2bd83fb0912102c4d9844d10ea3224284809d0782269a564cb0f1c623c9c61986e31601261ea0289869123304c62b8c81112230da38dc19b18cd0c463948c7883c71c6c4f5419b8112067456481e30336191c4e686c10d86193462082ef139a2f0c6fd85e50bd20fec1858be3062136862fe97030d0129b690c8ea1228d066e0f1840d15920224323819d05de066c12b81752e421eac1a083888337022432389cd0d82067417786c30c9a078c6fd840d0c6e0b2c0cd8f070529066e16581e3081a2b240448647033a0bbc53687ab04b6066a536c6371b4214945364da1867e2f0c1c44a6da23e320c62b8c8118fa5bfc3cf8a6c83c739fc04486c3139a078c620c94d2c81078e1658e7f01122b240ce851303c50c46a09881b07a5078e17786470c9a1b0c4e684591366078c9479413091e125400c8e3f145231020f1c9cd0bd20fec0f182710622368273fc2ef059614b44f54dc386b6370c1588e6897af4cac8074ac988be02224c3ce310fc5193eb0b85e907f50226564864f13722734044898718aa31d4637947b0bd22d7a044cac9130e193c4e68089137203fc07e8bd7033a0b2c29c961728560fea6aace8f2bf634d6b7686c497af024473f4ac998ce193e5648089033a0bbc23095a31a6a) (ReplayFast.packedGroup 6 0x83e02a852b179d078e02a81e3012e2f3a0f1c20f00ee01545e682ef15ee0aec5ee81e3284e26dc756875502ca53aa15dc20f00ee01545e687f90dea587c75688a717aa2f24440820d2bf5078e0f1820f836201dc15d8055179a2bdc1238411114e22041068899003e2f741d183a50ff2571cb0f8165041e2f5439f8e7d1c9e0be419e8bcb07661dc43bc8dd317bd0aee02a8bcf00aa2f3457b8247082222ac42380770a62147c5ec8af729a22f520becfe11d42407202ac17d00aa007c17786b1241640348ff803b0bfa4d2445b892b25a64b5415d417d80aa007c1b691ff146e44e4023920b0bfa41f4177942702fa025c07e80ff139a1ac407786db18ce392c24b848f0b6611344d38897024640920f1c01f06a905f603b817d00aa007c17786b101de41f41b69427146e482c0f1913923fe17f424780471c7e468caab92d286db007c02a8355a0fa0bbc077920923fe01042fb8f9d117a20cc063953b01560aee8d18e3f240505f602a817d06aa0aec1b6825701424a3c3a8815511610db61aa817d0c8a192c360880700aa007c4e682ef0d6203bc89c900d056245d49b495a30996383c4d992011dce468c3c0920285770d540be86510d82201c02a801f139a0bbc35880ef0576028494793191786005c00d804d28420d1c3b0875506c626942d642bba27247fc806920b008e1b6c15882ba86ab14bc0be86512ace28dc17794270c8a192c360880700aa007c4e686b101de304489c91ff241645d402386db18ce0a3424b848f186a28a4265417d8a5605f4297801f00aa1ac4077836d06a905f64038055003e0bbc0be8d3502690e5e9049139056e40321aad20923fe40342fb8e44833b01041aa417d900e044c0bc41359db644e202ac13505de05f41cb817d026a104c0ce8055072606a429485170d861b0431b801f082a1f642d5944518e63ca43948c6a882b1034361846f1772374c20a8c1e80ab104c31b819d04ae05f402a813505de4cb4226851d18e631546088c3511e631aa209c17d026a0bbc1cb819d030a015409a801f05de5b1c2ad839d11a60a0c96381752826342472f801b0bae0f44504419d82fa04d4177819d072f0a2cad189b30919067609a817d033a2d3c6f183a3081a0e9402a801f082613f421c839729fa16342bc84ef09e258543c84397874a0e8c20685390a4639f4283833b072d13f6312837b0e7e2ee4b738a1c88270e941d189cd0c122f0c39d8e66833b04d41d28321074605f402a801f06da5b1c1408def06720d4c635819d18aa2c0c39481690ff2104cac989b711563bb431d82b51126462c85c916f0d9e2f920bec1350af617bc0be852d139a0bbc4d9864d0c8e0a2c1ad936906fe10e4773878b129a508400b928f0c6e007c1d2852509fa057c278848b1e1513f6b6c84ef09ca122c6408c571ece31f20bec57b00aa04d40be8bc3282614b4738801f288a028431b83a31cce37bc3928525177e13f42b3869e82fb14b42f78055026a0e8c0be857b003e1624323864d0c9d1c1e7e990b9056242ba37ac7f90825193e1d283a30c6e27345e18d8904e2193c19d84f10dea0e42327d41317860e941d18637003e013c3278367072213bc37ac7250d3f1254782464f939a0dec18684390efa00c433a8677017d17be22c857a8b6305540a280308af7015423082ef003e015409a95a32d8e14240c2855b0506174c6ad455bad8e0a0419c83531df639bc77682b51cea462a284c2ef2b462f0c1d28e5f1ccd015609a801f05de0154361942708be142443481b107460e9429185111d3a2b7a291cb4f1bc614e4b0c84290e7e060444184391c9e1e42284c055026a117c5a78de305de509c07e80ff29ae189c7208eab10d206c4ac3850900be0e8cab397010872393c2ad87910186074a23cc0a9107d015609a82ef0a4626cc0d883a3074a01542bd84790672240c72f80648af70a2c246cc7318aa304463487f91d0e4c6c2094479836204d41d283210a46007c17786b101de15ea02ac13503620e941d18523136603f407f8077003e273417786b101de0234049848d022616fc140833900aa342472f85d30be2175411a8dd3284a38cc6f783911d7605944d784790b66132446c892925a641ac72591ac88f33a3c24a84790ace3bf462f8c0f18b231945ae8c5d0812036c953448d8126023409a81b1074a0c841d1840d0a4626cc07e80ff003e273417786b101de15eca128e430bba017c0e58f570a2601dc00f8e8f162a123427796d88af75ba4750911922a6416c8a685f71f3a010433688bd229e20cc71f953b224d148e09a82ef2b46116c67485230a6f202c362452383620e941d1845b1d2e14e473e8507072f0cf46c084f6826b007c1778135072e14d43b685370a4606c42bd95a32d8e4cbc6f4458986b637241588e6c8af726cc22644a983921f0a09ac76d0269113662a8c11186a31bc3d38c68826b1d0c00f82ef026a1d643b2852b06da5b1c0ce88d305064b1c1cd8bc32826342400d85d72d120e421b6c2ef11990aee5818c550e3630420cec3212d8e0a0419c8e76826b201c295956726221b1434f813518cd06563f98d7c826b123c24a84890ace15ec6b341158d8a1a7c35084a88113089c50f85b106cd007e0ce801f179a04d40ca8bdd0ff2104c45588a71296220410680890c6e03343a68bc90e4a50a2044c19d003e)) (q (ReplayFast.packedGroup 6 0x319462a8b01049218dc328894d18c61ef46e987f71fad06d606d8c5f00fa1b0c360801f139a06d45ae856f07c2310c62a8b010c6e1944326864718c636ac65641b581b6315412980db00fa007c1ea89cd0ca2156c20983a3074a10340c0848c81b701f43618637003e0f544e681c701b62efc10484150ace12840da8ce70dda1e146e9441587aa1ef43df87850dda3394628420987aa08243b08dd281b7071c03e86c3003e0f5406d8637139a1054581824708ca327467286ed27f51196250843d8ace1254633441584121ef42ce8c66838f036c00f836d01b631bc00f87ff038d036e03e86c30c6e007c1ea89cd0ca2036c4a687bd1ba6159c37681b483b31c7c1d241b589422c2c9388c9c81b701f4328801f01b6105428e40db80fa194431b801f03b206d406d942b0879036e03e86470c9a194436186c1003e273406d8c9f07460f6c39f8cad189910f61098247083222b44868c8119ca5c143d18c82836b01f4328801f07aa273423281b483b310f400f407d83b2315403e93e703b2007c1b6965700fb076400f83d5094e01f45df81d90af2007a03ec1d9003e0f5403e84a798de083e29184a080fb076403e801f042631bc0e3c3d50942159c0e3407d83b201f400f89cd094e083c5df85798a3a4c14456890d18ea4c045af44a7900e397c3b787030e1e0d0c362420f8a2a083a0e3c3b329f64a0c11581c6841f007c0ec83d51ace159c637820f00ee0eca21ec3d5161613f425081c50ace53ea0ecc52500fa007c1ea82ef0a56129c6318b01181e317c124858916ba076463285232e0a15ec483843d0af222047438c588af7316c5808c5f0492318c1778c0f2e0a15ec4858c5911de26cc21a8e5083b30bbc607801f2c5e1bcc1f081d9183a242c6218c5b1126585c2bc94d9186516262538b0118be09242958c630fee0bbc607807d003e0f542098c65018631642c485791d0e221448685230b6d1626253807d0a56104c63280c318b20bbc607801f07aa15ec291c5670a4515ee5808c5b02d2317c1248c632e0a1f8c4858907108e22040c882b51d0d104e5808c5f0492318c3fb82ef181e007c1ea89cd0ab610f462c85791d0e221448684130b6d15e6145828d2bf630ca2adcb0118be0924631801f139a316c43980770bd2315a253c52b00fa007c1ea80db0942129c2b384150a47200c4c887db0f79142661d818c882b4c14455894b108e128400f84150a12144c25145098ffe085c0f48b6d16de1e8ca6740db85de327460a8b0b036a1fe4123843d0832321c453869b01b6220416f828b051a57ec61e44a7803e0f544e684658942104e2b3885486ab30a41f18b6880fb01f462a807d06aa149462f435580fa2c041aa8c6307460e942098b5d0a12316c39f818108ca0bbc6078b0118c6007c4c183e1120e310c4408e4f0516568c74384a68a1311940ecc1690492168c1778c0f0812007c4c18cb5121624440ec88ef10ba394406d8435094f26cc62c441380fa2c041aa83a5074610342538c5b082611964dc8c648827318c1298249003e0f544e6887300ee119203ec07d0a22104a27ecb1107b62bfa209c35509fa01f41d2801f05de104c4dc85090a43128428ed61b193d14261d185092c3217aa284c3a303021cfcad18e4f1889104e1aa83a51372094c1aa83a300fa060420683a5003e0f544e6821308ca071e12983d500ee03f402f81c7082612842b38b09040a04ac4f144139616104c64f44fd8a2601f2253c3a3030210341d2801f07aa2734129848d88ca113612980fd011a024c51d407d86aa0e9400f807d089a1234b2b836c89472d941f38c94891b149403e44659786504c08081fd094603740a4815b0061113640589c084271fe43f98ca480fb0d540da807d0a7106d61778c9d182a2c2c64882130ff2091c39484191156229c477894b110239446bd84351d0e26cc643407d86aa0e94226846106aa12842b383a5089a007c1ea888306aa0e940da82ef2b46142421a9305115a235445588ef0942159c00f83d5139a01f4100841508ca123424587a508c6129c60b448d990a39446454465a60a229c44084fd18ee520c609420184a617a40af821108c901f61aa84a10ace0e9400f83d505de1ac407784971d5638fc1009113082a01f424644fd87aa1c5cae98ce0891b3f249db953a836b12842b3801f07aa080444181b48403094c0af8200836b06d420a444d803e0f544e6807704261284107856710aa06d44dc8414842732745858213192106d698288ab108e12843ff89e3036a534a209c3e507ce1fcc1ed8c2916d2278c2098c4c86ab0d54295852718dd105658883e715c9104e09594ca8767504ca7d43558a2a14ac62a85b30a561d941aa8d81003e0f544e682ef0942319c2f487bf188a4acc2f5436d98ea0f9c5af435580ee083c62a42bb87ca0f8c5b7420fa60a22ac4238b0329a231aa0f1cc9f07ca30a20dac16903d22d9202ac52917b1007e00f8055041e16440f1401f80aa2f3c00f8055179a0aec5ee86f51156252c3fc81e30c6e1d34394852117a9007e02a8bcd05762f7437a88a71102083444c88ab12961fe40f18637003e0e8c1d2928117aa1d340c0873f1cfa1f1c72782f906762f2c1d981b5036e511a15dc76d03c701545e7852d00aa2f3c02a8af7041e2f745e68247082222ac47781e308c210d4728851317a9) (q (ReplayFast.packedGroup 6 0xfa45c3454787c6151a5acc58b0929263eb7491ad131e423259dcb3b213207a48254b4997022e4259dc1eb03ca43e2021c04304f92cdeb3589e3165d2c8eb379686963b59ac4db8b2e96330de408f8df300bd105620a82ec962b3c342474b11803e2c3ea1182f09613111c23a827094e7128456f8191108e242c1698a7295ff2f04b748ea11b424552579c4bb18b12b7e54384bb16392186113886095ab1aec3364acd8f5a11ba564c7e10aa929de2e993b289fb00c408fc11f09f9292622d958c947735d467f8b371d0a3582519c26906fa197250ecbcf18e618f46384a09a1c2451419491cc8bb30a9c2ec4a05937212024fbc9b9090d19c6338867504660c023b7c8010edd27ae58e8b2309722c824dcc671173125b64dc896c832b06542508ca919ee2c644c68b8493cf1a9c49049db8ce219d457349c18cce28ca4dccacd15aa12ec6ac46ababaa3a64355896e936732dc1cd49a589960e6a4d1c9951c7d163e2c7969c8087011c021436d86da31524cdc40d19b1206e2ee85d50bca206a32bc5dd0baa195a4cad4c5252525e61b48d8b06c9105633b94b9082a0b424b8caf316922c8a021c03f0086412a4b6cad31aae12f46b7495d8fda587a4a4ccef1a4924a62478bef0929241e7ac87ca8b07177c2c14903a9aa2e6a479c3e719a523a625c8b8891cf1a9c25a48d597da34a431e8d26919b010447348999c4614e439f806491232eac5d184b91751221e5d58cff1ade51ec6bb4885975618f45d6487f86160f3c3ec8e4e90d326dc5c78d1a90cf18f4640451da7121b5402480990a3a266c0324861843e07f242dc807134910de2f9843690ab0c9c4ff423585ae08d23cbc0450f2d20d62ff86dc90330374080454d80821532327c6790c9d162602685888fbb1fd46c947c784864c020edc33d03b51f063738ec48f7b117472047ab803e1ea23d3c33f076e175c2ea967705a10a1e14582868f4b091441a414184c20502016c40900591e06333915c8ef3101c6f5419d8bee06723b8c4071afd1d6e15a87c08eb30b5c42a4751ac6a1d6a0c9c2d703251c6e25995a28e2f2aec6478cfc8e1f2a7c5fe470399f212ec55d46f587461b543d4804b26f605c472d46f3865e0cc487246d580324c92209c41318c5128e2518c5a8d3f31f455684bb18ed1a6e8d1920b0cce368213bc2772275182e05a860a8c9f02f44a4463b9c5e123a244c48f091217be2c084948b57019475d45a390c223a443345959a0615bc5c34591871a58d40b94589868a384c4e242ad80420ab22bdc1e516e115e66af8cfd2c3e2cd22add68b2bdd148e3fb8d1c8a3b58d44b844fd8246017a177c2ef16f901766d090891e2e48e491090e300ba473a253c2d70ef91236279836085df338417744659b7e33c20cacd4b165633c45cd8195195d10561e2836687cb0f6466f43db84a6161410143ad839600c42cf8b3a86ab092458d42ef99aa2e1c1f08d0285bb083c4d140db985e036c60e42bb98a6306a106c20d16150a3627e8b00841f0aecb148c64841b2c04588947b15c908065af8c7518de51ec62a41c78a3a317a0dac04d068a234a0bac2ab1bce0aa20a8c0bb0905050e63e8c57190651ec5b040c38942315a03ecc5f1616587c648405587fe21fc1fb401f803e0f5403e8bcd00aa030c0a88bdf041e0f544e6817502862f1c0e2964a818701f45e6801f07aa2bdc0da8bdf041e01f40da8bdf179a0bbc5e2801f0b2a030c5ec8bd3038e2f1c1eb8bcb260a4d9c2ad88a6838f01f45e681b517be16545ec87ff048e106403e81b517be16545ec8bcd048e015400f83d5115a229c4868881041a08040b48bd52bf60e540e38bdc836b01f45e6801f07aa0f941f383db178e2d345e58253038a533202ac07d036a015403e801f179a06d40a88bdf07aa083c03e801f179a06d40a88bdf07aa0a345e383d717964d945e8428d939a1b54253415184ae0f941f383db178e2d345e58151299506d603e81b5051a4f9c5ef428d80fa2f3400f83e72cae2d320dac07d17922bdc0b38bcd048e007c1ea8bd9260a22b44538881036a0804107cb4d07b22f2c3c283e3041e2f1a100c2ef00fa2f1400f80c317a60b7475a82bd075a59320dac07d17b22f2457b816700fa007c5e68bdf07ce2d341f28bc7260a22ac4238247139a12840c8856700ee080203ec07d0a5206d20f1c2410831050e12b889701fa050c56d41c792ba5c120bac1750daa216a0dac1b500fa14b462a41b5803e27340da86c3038e148c0f1894d0f0a119461483d71899078e1ea87bd0ace12842cd8354838f06d43618637038e01f412b801f07aa2734177848d03c6105406181510daa4a7c2328c15193a30f41468c86882b31bc12784a10ace10520f1c01f03c60db2107c71f1ba506d600f83d50a4615e40da820f06a906d62bc848d0a46007c1ea820f036915e64dc8522851b0a344bc88871d0d156e15e96b88a47007c0f1848d06d9078e03e801f07aa148c0a988a90ab612840f1455b87aa159c5298dcf038a314a291c07d04ae007c1ea89cd0daa05442918c9f07b6532c626452387aa129e250856707651236296807c88272db41f38ca484130f6471041c78a5e01f20dacc2907ae31349b28c6681b70f9c5ac407d81b601f42928c5481b701f49f3807d003e14941b6965700fb01f4361801f07aa273406d8c5f036a) (ReplayFast.packedGroup 6 0x1f65c482f080b7016c1d283a300fa027c07f80fd2e02559c11c871f27ca540429c873f0302017c179834d07e60fbc2dd81d309b613da179c3a3013e03fc9f2853903021cfc1d295010e3e007c17980fd12b20c0cb0782ed0afe0df69b184b28473016c1d283a300fa027c00f82f301fe03f4b7b8239033e0d341be873f030214447148e1f00be203417480af0782125427b8507079353144a4437d87aa14e45ac80771d1508e602d83a5074601f404f801f0cb60bcc07f80fd2dee08e439f81810a22017c40683030a623a5c2bf80af1b9a12cc68286752c0209c2181c5110746060439f83a52e02559c214961917665a740e989591c9d08e602d807d074a14e42c7807707ce05465ac853880b70df40a888010e2208e41ca873700fa027c00f82f301fe03f4b8095672dee26a402d8b330b36155202dc51510021c441ca8737196e16ec02d877f29720c0c27b437d82a2200438882390e6e01f404f801f05e6559cb7b876d0a2a1efc3dc85970fb6398cab186ab0bb10c0e02487571a7a16ac9b3831c82a308e41ca807d013e149c00f82f301fa559c03b87650ed6145418185311d2e0df435584712b6250ac0a84303a98a17ac633423980fa027c07f80fd2e02559c1cd871904722004378830307de26a40e9851514cd0c0e03e9701013e03f407f801f05e608e41cd95010a3a1bc440087192ace5bdc1b383031a7a0bb44d483c91509105640d848884730e6c38c807d013e007c17980fd2ace08e41a6844d251214c420a444d84720f5403e809f0a2a149c00f82f300ee5314226423980fa027c07f80fd2e021454533876b07361c6400f82f32ace08e428f85311d2e105228fc07d013e007c17994c507361c643b580ff01fa5c0428a8a670472149c1008719013e149c07e956702be147c1728414847334f411c87c106cd17ae24489db091d105620a8ae68aff14c47af809f003e0bcc07e9567285a114c2ee8e4f2e29154624a848f0aa227d22aac7db05ca0ba43dc8b7107e90df61cd82ed263a0df402a885f183d14c6b378dba8a3f027c07e801f2ace2e444b989488a3b20049cf85ad047202bc17687350786299a1f3cd2b1a522c9c6768d2112ba34ac67683e7172913d69338ea122c111c604f80690d5611542ab862a889b2ca46658934832b2ca4099890282a317ac0ca407d88b601f40a8801f05e253149568e5f1a120a3c277828d892a1a7a0a8c15100fa0e94179845b298a0bdc0cf80ff011a13d4292828c87033694247428d8dda2efc277871f092a3a0c443966b0e161b420b8cb7d11d22dfa0a8c76500fb2e64289845f00f902261858cad0fb21cec16396590e6501f604482f102a2342472f828f08b65314044869f0a5605446848e5f051e116ca1188030d4a531435883a30642022436a80770912125424785ef2856197c33c856708c601f41768229045e395443f8aff19ce0a3425184a102d205c203ec52b02a2342472f828f08b612542b38089298a50aca1188030fd60e8c28e80772db20f5403e418b95be2c820b8cbbf14e6064468b8b8d1a22210c47a941080fb2efc106807d094229cc0b48c5a82a30bdc044cb990a560e8c044818b07aa024c04680ff01fa007c22d807705e60b54a6280b102e24a4c0a8805f02ca0df417687d30fb65404b7c8d130afe2c720b8c01f05e614ac1d18089066e024c04680ff01fa1254a15859702e10bfe4348971168505460e5815083172e6422d8089003e0bfc17982d5016211340b280fd09620f5400f848f0a4a062a17fc52b0746022419b80fd08b612c41ea8093011a03fc00f807705e60b5405881712a02117c247860d08e21a3c73e82ff00be05941c081730c6a0b2417d899b100a59ac59795c70da10bfe03b851f0e4a149417f447185e60b5405882ed0aaa0a9c17d80af100a5bf217fd66b165e2ffc51d82ff0da105c616a80b1166e0fec71a82c502e2017a1edc9e90c7a21dc4a78d96831701dc58e41438972354a044c093011a03fc07e82d7028602241d2839b0e6e2c6428f805f02e602f4044839b01260b5c07f80fd011a050c1d287371632147c02f817301460594298801f01de116c03b84b107b6075411a812b2856286c238818a8a3f089c1c882e125f250921edc08d028603f407f809305ae02241cd8b190eae217c22d84b1074a14c400f848f1435022607f80fd0286024c04682d7135600c422d80bd0962007c03b808907462c641b3812b091e1494587408985ae26ac01880b900be0e5428f808882870b5c049808d01fe03f400f845b05e653140a182351302045c01880bf17460e6c519942b07b61ccc2404ba3811a024c0a180ff02be08d20a1c143173314ac1d24143803e0bcc07e852b0746050c3df950105da13c4b6c41438a56024c04682d701fa03fc4d58031003e0bcc1d18b990a4a050a5ccc48f092a173c1bc96e6972317749b98732971f0efc1fb4b3785aa02c41fd8e3507a6017c3ed837d05d923a625088e8961f2cdcb35967f0ffa35d22ecc5d904491d6658782f68a8f151c6558b7307ce32f20c5d66b165e091cb78818a805726e40158447140913d6049823509ea1d625c4c01f05e52dc6b1e8b6f86f20ee402f49ab822e047c1b3447193560cc4191907b08e247aa4d5c9ab08e2457c1939134935741841939056931f3a844c7485f9356217a2a3c5471a06)))) (q (q (ReplayFast.packedGroup 6 0x57ec5a78609003e1ea46f182710c4e14e423686c10c6e4a3c00c84ad2c16331c6948b270dc63492256c4950912138c256431d937e33c20c1c007003e1ac418e96cd0305134600f86b10307060c54e431d800e2f3c36186c1000e007c358911f17ae370c44a8b4f0a7217f402095fb086622dc49592d311324e947408a151fbe34147508bb906420c72232d71108c912ae11789ae830712ac0c180f7201e3bbc7f541839f7a41fc01d818320c512ae80b80f7210d060e30b818288ef03dc54c4183a10e293c83f405da41247fc2fb869a800f060c003804d0d461b5403e404d803e1a7a003c4950ace1ac402e8183009a0f5403e82d5000e45b44d585550bd63ac42c7838b90f23e720c1c05d08c201341ea801f11d211140c18c57160a31f46408aad18f20a645c1841083074c444018461088a112424b86b11cbe1f9c1ea801f092a123c23b942b0926159c0fc8e3f26c612ac1ff805f05aa0edc190800722da0e2c4d585eb1352060c20e858f085601042e285cd020622cc36d84d101ee4002003c531210e001c83f4467817a122216ec0bb0c75013602e8d09003e1ea4358875900fa1f4c401804d05da08a411083d10c5e314c15d871b12ee07f2026c07d003e01743ac88031cbe3424171804d05ba12cc9b18679017a50ac0e2927d090e5a3c2c284dd043e5a743ad854285bb007c34f8bf10929001e0039062809b0b5468487e7003e1ac4474804d08ce0a0c2f882dd0d35013612e84610f52119c224844509664d8c33c80bd1b3a1f540328e53009a4f1c27783628fab287c3ea48e98d3e1f8e4e5848e864f0c9c19990ca8e371ac438d86819356155429885eb0cce163c34092cb1f391a664f78c4313e61a623adc4df1c211a6e904900d0eb645d2329c4330ca6293a317d00d23fe482c3c091a2878323a45be88a10781148654b84bb1769105627884ef06d1017611c84590d8618dc00f87a900ba25344e3940f08720f5413bc72500fa1bdc2b1405d8c9a09dc141928f006600645d2823908b218dc29083d50e4e0cfc03e86f700ba0f5431b801f297210e439284150ac71c5c12f82992b15017608e801f0d621a7c24a84890ace138c32f805d201e45dc86c920f234a41fc66b8057083e253a290c5130506007c358807d0dee1a7c24a848f0bde5a6c2b395bf0fc6148434d427788b201f437b895907aa08e432686470c6e007c3d48277129a10e4392856317ba2f34ac98af68ac71e4c358856284ef08e436186c10c6e007c317827713b62f6454c89e989762f4a4edc01f223e199c34f8899092a16646c149cb8bde56fa13bc01f0f521ac42a48d8d04e20c8432f82769393300c25d8c0692b308e432686470d861b0431b801f0f52144c4e3862f0cbe09c41b8854924f60d846148c2d184a2a9457e8f87183a1ffcb9a462f8d6218bc5ee8bcd15ee2f7ca648958938f007c3d4894d2d0926ae80c9181056a48d24d4cda10bd5267e2ff8e2b04f909de317827692e30d84aa1836892bb17f47b7843292b31ac413b494f81ee284a13bca6d1b4209da48bd1ff2a0644e22b1c563223d23a65018af5164a0f6458b469b8d3647fa44cd12522ce0ac47fa43c197020f0243bc6770f2121a6a5c846e90bf01f440dc0e11dc1113e229844e900b202ca1147c79caa4a223bfc6271a651dae25a8a148eaf3ccc01842c985920bb239ad1451d42485a38dc9cb17b2273c5a68bdf17961c6634c87c68e230ad48c0470b96162c1c5864701a8e65042214cc9d08522aca37dc4b501d6508237ad4c118c118be88f8da117ad113eafd844f1bc218bc1c746f18d5e1b5607682ec8d572a744e38bf28d4f0b8403e462b80fe2b4a2f5cee9242d17661708c0a8b97386417093b08017002c53745c380fa0bdc07082ec8b57531417a458f8bee17f491a4581807601147e8457f8c0e19522aad1a91fea0ad48b34531a10e3ef415a90628a3f0f0c0e9451d80fa03849f844db8e02170c37d448b8e364e8223ac609271511ce2c0847288e305846b444298976322a207c47509150f9e1729662863b3f7c80d832b066a400452c8fd08607460c8a442ffa0360bc680a879f20310b064e49138857f047c18e41718d4e12ba032c3cd079e0b1448b405b80b64c1c19c85bf00962dd403b82bf074605c416085251c462edc0328def2b22163c1f342c182e20bc407f82bf0746016c732807d298a103c98383390b7e175c02582810b962dd41338899011a08d416082ff0f7e144c2b3801f00ee28ec181966a85ff03fc046823501fa007c03b851302e6072c02f816516390b0600f807d298a103c2eb82c10f7e56442b382ff19ce1284b3542ff933e1a3cb0742c181fe03f428981731ca60bba0b9c59f1ada13da0b8cb5900b60bc424a8567091e03fc07e801f01de0afc1d18e6500fa531420782d5260e0ce42df85d500964a3c14085cb16ea099c03b8899011a08d4716805f02ca06040b98db7017a503c1e5817105fe0bcc35d924323660b0484742f3a3ba43cc93092451e720bcc84842f1857e016c17b82f10de90afe02d8e6500964a3c3b582bf0a4e10a2226cb271d5a33b2214c07d284653142958948857f1dac02d8e6500fa103c2df85d500964a3c3ac94c501fe14acab38e230c760afa1e0cb4919ba0f8468e430389421ff42bc42f39c16492a178d2ad1cbd016e02d8239881e) (ReplayFast.packedGroup 6 0x49472983cd079e216c35382271b1104960a68457263e12cc9b186f1196204940e9855309ed05362ee82a729d20b4442840898f52022427884e7067605340b0827708b2193445288c10a4a0a3213bc3511cbe3424362860d0dc20d0a044c2771622193432384590a4a14ac29685130f52503c24a85ef091e138c69c8a3505de01f437b82dd01120fea16ed5bf092a159c179830b079621bc16e42f3ab7e0bbc20686370d620c3c1bd82f2861f10e44dc8a290f2200649478dcc85df0d0c18788a484ef2c44326864708b218dc292852b0a5a1ea451a840d05de0f5419b8565129a1edc46782770b7515963d483fb0d820da603e8089995a0dfc04442ef9622144c296852b0a4a191c3268a35081a116431b87a906d21b0403e85650dee1e2c317843905de1c942b146bf909206422b2c59f0d7e13dc2b28a308e33320c5b089f913fa311c38c8c7c898f1dc45b043c1a37602a484e42f38e4a1f641bf873b079a197c1e082f31b42423492391d3235a48ec8c290e7007a17ec36781090152131a4cfcfe7137a199cae7899f1ff9281e200842b1b4222cc3338889236e466c3e590c08af301fc2bc4a03856a46424fac0411f6527ce81a9005203a21547fc4349993e0d2455a43738942340c58d8d010fe209241b94873849a2fea109cc5f0532084a1b9c4a12e0a33142be8b1a8427317c64e821318be10641b988aa907b32046418b05188e315c5568c7918fa2e0c41e440b88162842017cab515522abc0178aa6826f128409b4771986e31ec640877118f11cf65798c5e8947071c25184a118ca2aa44398c6288fb1cf423e4231a84a08c4a8349ef8ade2b6231ac7d10c6903ee12593f901f521ce03f887293d3285c56949179fa643c415b90ae872f0e5c48b49db888e239a4e2c0b711cd25c623095a3000d19ce16089c524f50b26512897081cb039416442eb8ce60baa4ebc0bb1415270e3d4801f141d0eb610e83ac85370cb414d49a784ae269a439c24910e51a3619689c28d171a2c34689128893112446049d3935e07ac0f49046938f22c422b49bf82ba052c01849afa1ae481c0f3907c8403080405749abad262aea1b9cb0b06e630f2379cb5b183915ee5ad857a85d70bacb1044e18a261382160c2c10de6452419990ac93530934547477981a21de24c7d1390372481218bc11f062d25c6b348d7292b34c7c9d082ec8c8b19141d148f9845223e425848058966568c402494f803a274a479d2412a7a4542474c5f726b123063dc84b48817102c18b48b180621ee46a6427595762b5c13a8ace8d031ca4340489580fe3b1a43cc1e703d643c243bcb790b9d21a60f28a5690cb368c1d1485b845208742898172900b12c425780eb2da11f9e114822103f90f9650383e511e60e9c1f08a068fab353c6a584b91a6d1ee607389d68ed732ac5c383dd19a91d6e93b8d268e3b3cdc301827d2a36292a2d6c11f0b591b86273833b0dd51afe59e83668c6b1f4c31a41f783ee07c402f46818fea1afc6cb417d82fa1a04370911922a630648a543c780be0f1c15f471b83ca4282340cea10d02263a370c0f720b51b56ab58e5087cb0f9467b469b8676577a340c0f72119156603f89e2824b04942ac464ba98a4a2437846458726016a276c15326e108c62e985dd0bbe27146d942018cee0f1453d85ac82ef006c01484ed0509001e0bb852f000d05de100800702a605dc003820104a24df40ff41778462159c0bb8007003e1d64405852d2e1108c60038231040118beae9929303a23af22d0cb9b09762e5a100c20100fa200c0bb94228aab504468842258a5a319a100c17700fa201411282008a872b345dc442d808a00ec7e9436985f61ee2118c2510aa905de003852902ed088ea9f868282ef08940bb8c66816b02d43704177800e089411186c1003e1dec0d9937d116208c40bb877f0ed5088e003825104420894360807d1bc60bb41b4822307ea0ffcaf3842d204a145c6eb422386d21b04110807d05da001c12882250d86007c111801f0402374c3c285a0844708841118bb91b1a189ca0784b50d3d0da6360822100fa0bb400381a3044a094411186c3003e0da42a1862f0c124a3c32c801910d118be03e801f0e3a16869b184b3091e5ce22a1cbb908de0efc46043698446068c11083690c124a3c32c80190c4e11bc25a854286d30da45dc86270ed515560a994a3036508962968006839f046c2d04007800e14946338b59000d05e60e7954c822b201c5884007800e08944038179000e0894403801f0f520452268d23324721e8c91843479a6e2b2c25d8d4a86330f1443b4225800e1d543608807003e1ea411c80af00fa0894973834706e2089c10f822f11f619dc17e4225800e192c00f87a90c8a1b044038755047202bc3c5822510b61d8426880a107ee0c6493d82bb14a62192268c4d1000d150e2a8973889a31d54325801f0f521b043228239044a216c4038761015e13441fd86512856319a26ec24d05a51346268928f174a006c56e44d19b8a25c2249c667133d11b64f48bd8889b2a6c5508a8b1545060e02095ce80bb199cae74007800e14e4afd8183003e1ac43f38e5f09a21a0403e875905aa1a94171880300ba0f54236960b089a331a236c495091e17bc24981f90cf202f4adf805f095a3414ac3405d80ba319c100969b2e31060e0c180070a72)) (q (ReplayFast.packedGroup 6 0x10265af851320ce2d942d386890d461abc5b58b57081214945b487fb097e2d84546807101c62b942958b6d169a1ca431e9281114215dc4a88947086a23c448a8ceb29c614fc5b34565803e12ec5464563897e2dac5af85630a5a2b922b1cb5f0ac6144c5b24563803e2da45468b4d02d23b5c5ae451f97064c12202cd47094233ca1fcc9810809063612483f90319056e0ad80ae88bb147c22e87bd003e145432d455b803e5bf228fc45f18ce007c22f865700e2559c26f848889ef25ec54042c38cce0b0a0b6c04102d913d698b8ef289bf531403e435586aa33f41238b3486ab093c1aa44c780e20c84160927b0cde1664a7d44bd865a4fda254cd27158212f468f44a78362016a252c01b0046026a094c22902510aae1bf82aa859f316425c8c60840716743df41f7894a34b20adc677059d052612982030292056c0fb419580e2007c0ca44a384a6504c0fe448398de4c2462a440d990201c400f8c7d18fe2c1462b86d318f10ff635d8a4287bb0de404b805e879f2d6c1e786f2879301c400f870a86330dc418c80ae8787397463243ad83ca42720fbc1fb094e07da1bece7d29d2115a107c20f1a290c5e966842e861b0df432542ef8f1a4ca216ec8eb256d09fe13480730061095e2638c7c841f341c25c8d18838302ec24241238ec2196a05cc0b9023e0f0c5d3409781720f0cae082be80e30b7411c80fd00e2025c520894f0381037e196925e81bb1f443ec8e6b28c9036e20080db24da17ec93540db8be617d493740918bf61a1496592be8117083c06d407184fe048c16b8071045e037406f85ed01fa4e4a038cb2d02460b5c04582ef0a5a09fc28b85e7003e069c294807102260d8c186848f079201f2038cb2d0246022c12b889705de14a413f8415110601c2045c2ef0a5a2cb4048812305ae022c43a827f034e08e4520831714aa3b0c1af4317822616fc1b185d71d850bbe296827f0a2e2cb417785e70122234c09181a70a52007c03e94c512b60b04277849512910bbe596809111a6007c297852d02460b5c0458875034e09fc12b8239062e196c50e90e12412421c504857a842725e41ff41238426048c07e827784722902109c12304ee08e41098157028e2ae44ea877c84ef1dec109c27f1d71048e29483dd02b2145c00f9413012e14bc09183590642099c048808b050a174c2ea8e99075a09fc04b801f030a1254271865b143a485c91b92292dba4382038c01f012e089c2978321045608a413f8071129e2314109412384fe0f7409194128427196c515859f11aa13d2091c091011608ac114822704ae01f416a80b10426231471a8b510e3e1d2413b81230f6616ec1778813070a16b213bc1590a2e1d2413b84f680e3125424784ef01761dcc038874887bb504c1fa807d04260b5405843cf98860f745ae43cd8ad631b21dec32b0e390ee600f865a854b505c17686f12ce90736300881683930fd41de81c9039a0ee41529456875b23e44a4430d861a269a1b9d22f21c2079c8434369803e0ff2187c23900bd0bce30192f485df02e428f42dd84ae0a36146810084ff09fc146c0e100f909fe12b81b1020109de6fa826d2bb6095c26f89630f85084e0e684a883a7211c477941d2c3a39420e5c29910e503a614c80e9048a2af2094c22f02521ee20e3c15307fd00be017852d173105f63dd837b1ca505e62a38d4319722ea46b88cfd0ab62cd20b9c0f7155903a614c8873164100be01785250a5614b428987a9285605cc31b84590c8e193451a86c30d8201f41b486f701d25a741ea825f0ac61ca46a98d5f09762b3a074c5670b36161407280e92d16097a072c40d140a120c240837f01c905ce296852b0c8a118421a8d09005e50ac2928513146a01f4b1c94230fd6200c0be969d07aa05cc0bc417d82fa514c0bcc17917f905f62b38435094221cc2db890b11de36e2074c4b328a61c3c074817995a615e459a4173960a02266408aad18f222545e8402f81121b0c017416195761284569414d98ba3194a088b5c81d31284381406580fe1e92017c52d011214ac322846110061f3c3e8852506421ac401784f106a20d3419d84950e32394c1e683cf145637c41138fef072223cc1b981c6805f14b4044852b0c8a118440187cf0fa21fac29285130d621ea407484950bde123c271802f0c1a019419b83fb0dd62c249d095bf2c7a28d2092cc33094230f2032c6451f9e12542b38bbf06425b5c1b380650616083410984a10b6e30cc2be8c6280cb4d8c4cf817d038e3144250970518ca1a645ae402f81d21254271848f0bde14b4044852b0c8a118440187cf0fa2149428986b10f520ce41a586eb146a01f41b5812504fe00bc1e6806528ea56fa017c2d5092a159c9b18bc1041a128c0178a07248e27cc8468ff1235900be9d7802e824b0a14584801700323c72074c52d011214ac32284610a4a097440187d70f9e1f443d480e906960cdc1fd804f146a01f409283bd05c61a9c162800d1d7504961fd8d132c7a08a40e68073075903a629680890a561914230852504ba200c3eb87d30f9e144c09285d30baa175cb00827f067201f407481731ca605349b1817905a105363d4895905da51d40e58cb0824b14b4044852b0c8a118440187d70fa61f3c2928513024a0d9c51a830b10790496292852b0a5a144c19c8285146a01f400b80190036) (q (ReplayFast.packedGroup 6 0x82a188c35b1cd23c4c6ff8d6b1d810ae691a9089046e451a009c013210e082e41f914480271aec009820b2101004e0098237018e4494419892f086d082e4d690590416411a0e4c48d06bd05ae00f868f02d614ac038808d01fe542407e80930392149415c8495091e0c9c96284f109de0c42193c269023e0e0c510803086230c9c1b18c2d185212fc61242b98a4a14ac04696cf051601dc00f855b17a231fc6408e7906220f6a0e4c52500e2023415480fd1722192c07f81c882d7149403880ff02d6023415485d90c9603f45c881c98ab6123c2898877091105ae295950904d203fc07e808d0126007c03e868f02d60724113838303020ae42a042fd803e0f244db86f485731494a15840c82d701f4153801f0d1e14ac04696cf012611740b587d10f9e1d4415c8525281e0bf411380bb1bb60e34206867b2c02589452442fd803e14ac0b582b901fe5424a07852501fa017c0c0840c85731494406416b8a4a01f4153801f0d1e14ac04680ff2d9e5424134845d02d61c7ca0782b92c020bec517899b015e19ec1c383850b9e11c4b5f42b989d610320b5c52500e201f4153801f0d1e023407f96cf2a120a2c13480fd0126117403b8e3500be0bf40b284ab070e26e405784f704de05ac14285450bae155c3c883ed177e2f0410686bf057113deb00878904e20fec386815f06c9072602f8981039113ae19f92c52735106e8a39059227a44fc35d8df6855701c400f89ea850f1f643e882870555102e3e8837b08150f5e3fc958887431c4c27b841a86af1dac1ab8b7b07ae2dca1abc3d907c6329a179c4ab15920e3a01cc03909d63fea01cc2f3007244ac1ab8351234d0d5e01c912b218a469c1a98339238e467c1d0888d097a250c3678357235e46e430086690f2d0e8645d83a088770ad404143a1a57e46e21abc03922560bcc1a591a685e700e489582f30142470a179c2f322d6015c07782b5181a46e2179d1b9007244ac00f82f3235e0e848e186290c1219543a18357218a10ec1908359067e471ca1e919e887700e4050912a86af0d5c9e543a185e646bc01c912b0742151486243a1a37217dc17991af007600e489580710e4e471c21988b31112469caec834b073610ec1b587cb233d0bce83791b9007244ac8d38281218a079428091c70f2e467c15bc33906ee2a220dcc6bb0d0500e68dc803922d60adc8e181b9234d0ade2758ffb056e540a01cd1a700720a86038805a84f7181caa940399ff60ac402b827b2386469c15091c70ec600e2150c0ef05e500e601c805701de0ac4041881f251a01c400f930f0c1e0a841b583a106424bcc8e2427b856200e402b807101de185c2fc827b01060c8440f8827251a248c7ae864306d61d0c1d091a689d701c402d91a6860f079420441b9803e1bcc8958629261e471c0dc90c5291246e20dcc629003e11747fd930f238e01c4379912b0d36467c0dc91af069a0e6c837836b060d06e600f8629261e471c22e8ffb00e21bcc89586410d36467c36791c500721e848dc81b913e213ac8df43078d9e01c407786410da6218c43588891062001418346f38c12028496f93988c830cd432046d38c0600e413e89450c830cac862869b233d13ae27591c08b9341ec2e491370de647ec36991730566185c2fc87030c82248c436970d23f91c0e37991fb0d7647f237bc0f71c4d1bce36991730dee402c02b85c9226e0ac48f586050de6553a37bc45d283e4742379c0f720f51bae22e82f68dc30b5471f46df88ba507a1c5c38b1d611b4e83d807d05c2468416a85c9226e47ac8fe86af9d625c7c43e420b8bf21b7c10546998e6e1dba14bc395052d027636088c08137026c038809c87f301c41fc468981ee4d14411973c8b9317248e8466f88ba380a1fec0f707f9002e0058e008b930a0433791df0b925bac8fd45c9a3fa41ec2e4900b0be647ac03e895705aa22cc948928d1d6216d48d086a722e519be86a866f0b92402c8fe907b03ca47ac2fe816d12ae002405580a9116647bc8d0928d0fd20284963917323f619de16a82b51b4d19be8f5835121aa0d2c8ef907b03ca47f419085fd21aa3bac0b645db8c12189c22c95c88b934c1c8fe835121aa47ac51b91fb0be6172449688bb277517261a890d500962dd48ef907b03ca28dc8fd8ef9050a10242ea87e710c2176c2e482d11b3219bc30545c98b92016a2edc43723410fe61fc85da8cdf03f43f240cb815221ec416892b26ae032c1f086dc8caf10cc4ab89f48c8b0114317c04120a1179e84186bb1ea23e72193d671064e59cc87245ad88b656bc907423584a6024c046823485330a6420c44f785ae13da2d4c3a52c220e8a2cec3a926bd161600f938f013e001a2bbc453000d147ea9594610db912fe57e851f185612fc25c8aa51842308c2bb863d178d15de071872904921fdc95885770e9a01dc21a895113b233ac48684091726309a28fcafd003e2a9428f8c1c8afb402480187a1201510ee2eb85d30875159602597128ac7108c2d4402f803e00ba29fc07105ed10262048ae50a5a2d7a204cb5f0aca2da4204852b16da14fc5b28563003e39e49aa453f969a15945b487f70812158c00f8b6b0c7a12e429f457b8d9e04245684563951a15942b18b688af3091c39495188acb14945af453f8aee2d8c21a892088132d7c2928b6908122dac351856516c5) (ReplayFast.packedGroup 6 0x1b6a0b86f100da0a92093d1dd0f3e4762090c2f700fa1a94176411f89a24834903879f2415045e5168bfc81ff12bc17584b0818f01c41d240b3a0360cac8004093931e4832046c6010dfd000e038805b0005021e1d690fc80c314943684013807e54ea001c16b08ba000c843908920c641fc35d8e4920b2044c077845d02d6000c009907120fe421c84486bb20c6107430b82650bee422c22d86cf210219b4841805f20d202f471f89a30cf25314244405f8cce4b7496940398d76451200ec6d72459000e009816b01fe03f4046809308ba03bc00e80390006028c05580a7014a01842c78433117a20cc064808700e2024c04680fd01fe004c135803102d652cc06380b3022e075422e805f06be047c499936f011649e208fd363091e0d5c901405f816611742c7816b0026024c135808d006252cc038811d01fe03f403b81270f26017c9b192250bce488a02fc3d51266536c02f811f0242059410d88ad08222c0460e81332979049e1ea80710126023407e80ff002609ac018816b2966031c05981d5023a0fec499812700be100c9fe88a70482059440e412782d611741ff83210e6a02fc5e640c781660754135811d02ee4c1c49994db00be059408f8121018e1ff43f78c64824308f41208b00823f101c2018c32818f086c42e88ad11fa106462b85ef0299021e03880ff01fa117400e826b0072028c01880ab0166048408b80ef0006163c21988bd10660324a5980a5014e003c08e801f010e05dc5869307187e24cca6d823d02ce101c651821b115a3bcc63040878b1e10cc45b892b1166238c07780c7010e45148a3914125761b6c24b84d8810f03bc2c78433117a20cc06488b7125622d440a886d04f23a844ba86831b36171404340c7a44645ec724913e816754e4784408781de2824725962f0c7d01860b580130126117404680fd01fe00741358039014600c4a5980a5014e00440078003023a486490b91770166018489d8e9b0b5901868e5807101fe03f4093812124261b5c08b845d242e185c2f98eff04d6007c0bb8b0d260e044c61f83a71266536ca6583212436059c1b795751946102433186610f3608f499e4039803e03bc0439219242e02cc01c80c7105620cc46c892f098a13247b992bb092e16cc908865f08ce156a01cc12704d600f486c81170eae31fa00ec0ef003a021c90c91cb234a485c059843700c2249c4969291106254a406391ff007a151486c401d823a007c0778003014602ac05380a501523b048d491671d7e00e48d291ab0bee185c219819d0d76234452388b51c961b6c32f86630cc2007440a8243092e38b4018863f00be52cc3fb816502f6334499e401388b6004a059d2190d76485a043c58f291d01867a58061210e418c83f8e4920b10186a478e9b0165004e009816b01fe03f4046809308ba03bc08f80fd01fe08d422e80ef00c245fc90f92352446058c335808711fe4512030c07101fa03fc11a968108ba03bc10592212302489420f816304c20184055866b0932021c20d88c9118622fc57d8bf7007e20cc436801511b6246c4638491018a250409784c30bc2159c0c6420b81fa03fc11a845d01de058c043820a846b09b4a9c80bd09f9082e2f9841b007e5c3499b8ea92439047e1369087210237fc84490630d76047c3368031017a420a0b1c26d01fe03f422e80ef02c608e414281b5023e17c401880a3017a123c1059087210242248318ad52105082e00f80ef046a082c90f92171196488a11ad2192416438c0f284d484171aec63f408784da021c4d6811f0062028c05e89750416106c8a2420b807e031c4148833117e24bc105917f243e19ac911420b85664d1c8bd41e18642078416040b3a42e44eca9391a480271174077801302c602cc8d49087246a482414492370f4217ecb5e8041242d02ce00980fd01fe09b40468093016637fc8349089023e17cc35d803125a6028c493892d252222ec16183a70b12411c9dd907e8167004c0b180fd01fe09b4046809301663b0410590bf068a0fe2105d1a301de07940ce91a4816701c4009816301de03f407f816b04da0234049801f0152082c9108f192416460420f80610166047c912803101760ae40638a13105222fc94692fb09f2299c1b590f5036a08d4871810b03ca48ac37489990a56221215cc0412431082e05485f3086e249c4969291106222ec9ab80c71f3a0e9c01e858921b1058e19f9306817f1aec165401388ba01c4049808d01fa03fc0b5801302c60c841368239023e00c410580bf0a26299a05fc07101fe03f411c809302d6004c190845d011a058c136811f0062082c02f816507aa01dc780816b057203f4049808d01fe004c22e8163012609b404680fd01fe08e408f80311d3e05ac190820b00be05941ea8077017e0c5417e943f07ed02fe190816b04da03f4049808d01fe08e408f8031041602fc23d845d057e09c41dd863508fa01f215cc0ff01fa08e4049816b00260c8422e808d02c609b408f80310416017c0b280770c1a3c6c1ea80711e01082e1369665017655f42eb82f282c70c841368071003e08e408f820b02c6089c499865d16820b020b1c32100e20f445a084c705822f446238163026a0f7c9fd8c8284171f6c2e1401384da05ac07f80fd011a024c22e80ef0622047c01880a30572004c3bd801f01de2f4463f89ad0d76))))) (q (q (q (ReplayFast.packedGroup 6 0x7c31b811107262b6c0178b8515222e7c5bb824b0e560f5a088c35306720d2c30483e30eda007c01786370a724e3cb4d8e7d16ee2e7c5758b9b02221b8a1f1c76d0a7e0f8a1f6cb4b12a603321f1c65b0c124e2c32a858306020ce413383a31b4608bc4ed8e7309110f7e922924b21223ce48ee8f3d1c150f6e2fd8601248908ae73982290c1208ac2ef85e50c7612d4351883a845718241158495091e154c114826711ce37542a882330c76177432c867106a600ba1e8c7a10bf628f2048c0f50b9a02421ccc1e5007a042436783a9267604fa1c0c60102121b3cac1409980060262182c6cf258107360848ee283333fe47ff87971fe5063e0e6842482231b94548400586a60d440c680050672434c36781110732016c7ec874306425b2c87e41518bea0542088c00506a2413c1a9818d022244342fa84a71fb243f40c781990d4e42ec30b82b50cae291c45986b1251a50ec17a419986a2129c08880051fb20d4c886818d0bea43f486380a90eb9063e1a884a70222001487e904f06a6063488685f51fb20d2c879833921a601c47ce88b3031e0dac1d1418f91124a347ae830521761a9c86341518f460f1a088c351000a43f41a8800506a6063430085db0c120ce4088904f06421b7c0c686010cae22cc45f876d0c6e3f64869910304ca1b3c02c822d030a00bc9c586552176189407881bd25f61a4c0a88bc307220e8a0a8cfd901ee180432b88b511b201040a886812641054626494f515c504462ed876d0dbe182432d938f003e413c32b88b3117e3f6488190bb232603dc97d822d158213e40c2815081eb17ec37f93a9085d001607a819906a60d440c680050f4217ec19086ff128622ec21540f583320d4c1a8818d000a1e84190811121f617ec07a411186a2176c0c78353031a00141a58339064204449b18e3f1ca62fa2184c0f7006a209c419808100124b820dcd5b11ca64d8a0ccc35306a2063400287a10bf60ce40cc418f86a60d440c680050f4217ec19c818f033317343678685208a433c496804111764d220c7c35106a6063400287a10bf60c8437f8943127e22ec49586850cca413421790f68223433c4ff90c2821b4a4444486cf0b8103d637f893f125606e2002c35306a206341a58339219a1b3c1328e390bf64124002804b21ce010407a809b00a20084031806900ce43a485c8621119610cc87588b3117e03c4220865f0cce125c8609293070218ec1368a4d013d03d61a8834b000a03d436f90f081eb0d4c1a8818d0bf60d2c8739049008210cc45b892b116a2054002804b00ee38e471b8e3b04ce234435d84370b8a197c33086630d0618fc860879b0e8a24540d88843031e4e940cc8b0c800b0d441a5800521cd03c620f84ce800b0d2c1a89049000a43047e98353031a02a42fd875c800b0d2c1a890491fa60d4c0c685fb000a439c9b190eb01561d72002c34b06a20e9c873834b06a241247e9803506a6063419c90cd0d9e38dc71d832113e210bc45988bd111220cc184800f021a0014088945d01e203d44b043c78dfe4ea476643bb8006026a1d6cfd9201241043cb9034871b25249f08b9485bf1a4416f436f90221534991953a809b0134b7e435b82121b3caf042bf8b4a2c4a012c025057d0aae3ef82aa86af1f8420541cb80d63742074c0e90b66072a1a2c00310310c5622e809e86231174956424f849e16cc5df807113510bf64d0887e85e717cc32942cb8f62150a15fc01708910aae37383c683170aac0c542b995ee01c454c42b38bd203f413692870fb628fa152d0592a0641fa103c7850b360fc4103429f890e2714240428980e20e6a13cc9d3135e42140f290de84db01c402d81f783ee14540fb801f00062524038826d089e37f2136c00300ee007c5768071165224d4b3f8247083222ac4239469199e33246664195832a256a0fbc00300e2007c49a80771652091c0fb941d108e22ac01393051a8d091612383e32de21b6211ac567092228aa105c20b0fee1fe4678420b9a921ffc67a41ab98be327c27a8c4c833b06743fe87f31aed067667f87ef1a050636888819d2212199487f81ab0bfa23440c6910e835718bc87f418d833a442488890ff0bfa06347ed8957117a20cc74a9050833b082c11a819d221e1164af990e4833b444487f85fd046a06ac0ce8fda8357082c22d81aa846b444487f85fd220a08d47ed8957117a20cc45988bf00b2396472b9051045a4d1497092db21920294053823d0fd242f4a4992fa833b1aec12290bd0fd20674864424580ae00ec2fe8ecd056a185c4598ee52a9e0a7c6d6928d0d7209144518f5c84d74c2c4c9420b841608d47ed801f08ee4142105d0e504d6443c88882351fb6007c358820b217a0ac485a9051006a03dc13690c9251e02844be90ff00320c8419c85fd0eba573c9a485c9001e17142e6939484db08d47ed9051222200d435886672b9e43fa135c2351fb60ad485e9111046a3f6c35886a721fe1e048644235894e4392105c18d1fb601f416a82e1219244447f8905083ff019c04d41ab831a443c88886bb18e104662fc86bb023234ba0ccc01f0c160b4402d808f035606644c2419d8cce19146cd418d88ba507c872417b81ee56520bbc0f71ded05ae2c5853882cb10249898c7c82c708a411081fe829b0814204412f8ec23632042d299117e016424c80850881) (ReplayFast.packedGroup 6 0x22cc4448083008a1074253834b06720d4419081071e7a477479c90291bda04243cb86cf097a544c11e8187011a1fb41fc83e1836e53fc42b8f6d12be2cc4029821a820f002c0888353020a100400293bb117224c445e88411166222404184a706960ce4190838123f2402421293bb117224c445e8841116622241c08045257a47cc08184e323ed040e52b81030f4605442ba86c70a761382082c111069604140839243000a04440f2909a820f04141f0810688ef00dc1ad43eb86d64a221f0c00503ca0ce483a83e1010617d419086bb0891041e08283e10106002c08884a7000a0d2c1a1901d020e42321f0c34b248a021e1a88086875b0fac25e4105820a00141a5908d0222490c92284a7203a0d0c041800b020f118435d80f71dee4614ad182d51fe21a9c8d64105800a129c1a183530222036c04183390642041483a81072139041600284a706720d4c1a88321020a0eb41f091e88837016470d43e1821203dc41743d7911212f2082c005094e0d0c1a9811101b6020c19c83210f4204142bd91e684571994055934328c234c2082c005094e020c97284950456138c8174083822200141a5833906a61724041803701b60f5c923926d24de427c0f29555237a1aec07b8a4302090f5e1a9834b000a044404180db277622f41eb8833006e0f84930909302d71aec9a2840d02d50f8619083530696001408883390b92042404180db277622f41eb8869027700dc2e48109027642a21ebc83324be429c0ccc1e525b504ee1f08a5681070d4c2538111207e0d2c815800506720c8482085f3206e4eec45b892b117224c42e4810908f6295a005c4a706a6020c005903706a60d2c041800b1376491c1b683510696129c251800b01060d4c84f80f715550416353919080170d2c041810507ae066409d86bb0016106c3cf85992481002e041800b173a113c00f80f71521106e082808306960f5c19c91d3000a066401b85f500160c842bd43d782761e840028199006e04142fa808300160ce4190822b0af641d2115c7a10d765b9496d419982760414041800b094e00141a5833906a6407480287a10d761a0c4938889097a0e9c1d4940d033104ee09d87930106002c253800506960ce41909245206a47a43d1803702120f5c2cc813f106e222425e83a707c904ee08285f50106002c253800506720c8481a91e9006e15ea082c083022249ac0418111094e041481941078f4215ea082c005006e17ec041800b02220d2c19c832123ce15ec3d092428107002c088800506960ce41a98321008a100411592bf117a22e44208931120a047404191db23f23bc43d086ff09b60f7c36586c90fea1d3435a854a81070ce4002822b00164afc45e8841120a04741908045027e041c082813b257a22e449888b3117e04441a98401094e106c8048ef523e6062404191710d2a47b4a91959b093e216447794e30a061b2437e441b8836001411592bf116e24ac45c893102220d4c20083210f421bfc2e686bb0ab9106e002822b00164afc45e8841120a0c8402292bd117224c4088835308020d2c19c91dd23ae1aec1ef84e3024d08ae0888353080200140058339064207342e4400b8222129c002834b06720d4c1a88321001608aa041cecd117a209c459928d0c2e0ad402b85b51eba23a4a7c87790105103615a8ee487c33b3445b892b116622241f0400b808a036c24a848f07f211dc9dd88b3117a22e445b8889108224c4495847d0016079420685c9215204241f0c6bb0d060f8478788d0881b01141c084250d761e841efc57312b9002e06d93bb117224c44598889083a002c848909320e6035425e86cf2a2608f41d3808d0e8a1d1c9b1840d1c8e41aa005d3bb117a20cc02280f70016498435d9345148605ae8db86a72315002e07b93bb117224c445988e300160614096842507be544c3a1816b09f2141ca8e9254825b03dc0058187025a075c9dd88b9126222f441988b3008a107435d934502ee29a4725841b111209943e5951301b2101c3a392b888fb11ec7df902b2052400c0ee84370d9e03543e584bd011a059c0c8884528a111ee0f28fcb07a23f3223bcfd501b6255c45988bd117222244208833126211dc0f290770702429a23bd25f23b649748478e7b0d9e1f2c25e93450e560234abd945088cb11940f481e52145119684881e724b111263d086cf0dfe3d3c49f422b86a6112484f8449067241d4224844f06a2021c224844f08ca0c8483286a7045511962538fc106a2021c088909b0c2e0ad43d086bb264e3d3c48f444f8696423202fc6bb04ca017a224c3530222036c253800506960ce4190803d03ca40748e99245248e490c07b826502121b3c35d8177230a112491d805f8c2a1a9c8d6841f00bd1126944845306d6125c29e4425a3ba079483c441ba2de1a9c8cd440d836e07bc702908f109e102e308950487f3079c0f48343211a424c8488a4520e50fc61f881e903ce423a1f8c71b24ad0b7608582dc87c71b3c9e04343807a0d0a088c5db02210f5e52b9268872701c45e18864868700dc0228fc082230f8c5ac860904ce0d4c1a5876d005e19643128de306862d3c4dd8111003e12542b383930a7239cc256439383aa18dc1c9820b096e11942db890b1296082c1eb84a1019a33d21ebcccd0942330a115c9ff20d904465ac835106a60d2c11583e30eda)) (q (ReplayFast.packedGroup 6 0x35408280f50f361e4c0f3924103ae07740ea8f25006e042413283530c6e18242ed923b083e016406c88c9111e00543e580a507d903663a180f701b20ee456040d98a4a18dc3a18f250b3e138c017853b247e4e2c2d1918507da127c0de402d86960c84005808307b60ce41a98351005a544c49e881501b239ec2ed876d1a5200bc2929163292a248436840d9800a020c44487cb06d622fc08287950f360c841a5808d07b603d4367826501b24614944923b083e548c30a89130cc21cc206cc2b502fd00b60028083111212f41d387cb06d64a64946834b0642129c04680d507b6041407a81870f2a1e6c0eb81dd1e4a1b3c01b810904ca1cac078924301b248ec9448eed230a015c2da82d5005a567491e95370d1246b206cc8bf083e566c30a80d9122619844ce40f1800a020c44487cb0e560d2c190808d07b6041407a87950f363c8479286cf04ca18dc2ed92ab293a48ec33080f0820b03540468083000a0d2c190924512aa491420e8f391e7a0f6c367803702124afcb6d8ee3116606240c396c1031e22243f683e1097903561a581052121014e20e86cf006e0424132879701aa4afcb60818f031222cc3f6888900a61f2c25e81b707d904160418005011a0c8422780ad823a02b207ac6cf006e27c40568f311bbe138c79640ad8bf61b3c01b818f257e5b043cd8795116602b445a40d7800a023401b80830212129c1a58321278204fc1b58839251220548c28eed19c503362ed9242811b001404184a706960d4c190812d011a40ac6e58dc707b6407406682bd1f7e0116022841d0d9e042407a842f2db63b8c3cd8795116622e411e81d7111224c43e584bd2a26059ca28872b113a227c44d8893043624941ba80a50cc20a6a066c4a70696023480e812d06a640ac00280450642020c36789f1083a0f6c6e38dcb021209947fb8667257e5b6c77188b3117222dc11e92911112244c498892b0f9612f437f951302ce0ec41d7879b019a07bc59892d31d62035c345899c819b1cbc429884f1126245430d8374811b129c1a98005010604b40468127064240dc0848105019a049e19085fb0f42215401e8fb8811b129c1a58351011a03e67e3814c811b04b400280830212129c1a9832101f204b404183210d9e17ec3d0808d12761bfa046c12d0016020c25380050642238c0468fc125ca049c817408d8f421b3c04680f5127e24ac7c28fc32b62041c29d92b71f8904b604184a7000a0d2c1a99041205240d43cb81e51f95049e083822b20590446022818e820b17f477141038b8a18fa01ec03d03ca15ea07cd0370bfa3b8c066c1e51f99020e253800506960ce41a983210206020c80185c901f24012041c083000a00dc081833906a61724005834b23a603340f290748107001419c83530b92040c041834b0642041408885db1dba3b7c01b85fb086622cc45f863723aa016421f95210d2e171c30e96c1031e1e6c3ca949c8223001419c83530b9200dc08185fb086622dc49588b912620c841e841058106176c2d3833906a6172400280370206020c190810502221e840f2903d0e521e840c786cb0bf610cc45c89310c6e0f7c35e86b51bf25272088c1050b4e0ce41a985c9000a00dc08185fb086622e449888b3117e020c31b834b06423b748ea80590222475cb64882509f61e6c3ca949d0c321274220411186720d4c00284a706960c841fc82da820f153cad84105800a00dc08180830c6e0ce41a985c90642041419c83530b92001408185fb064200dc21988bd10824af41a5835123ae138c0a641058bf6298421988bd10824af43d0903d031e1ca4a7185cd11da251c6cb895c82070ce41a985c90016129c002834b06a24774804803723d2180421988bd108241e42128fa723e6138c3df91f7040a1e8c5d740f98f4202447dd40cd8f4217ec83a851f045646740dc91e081070d4c19c834b000a129c00581050f7e0c842e480f9010617248f291e723a61e8c35d8d2b005e35da041c5fb010647d41c091da810701142fd8433117224c406681270105033602280cc81f347e48ee900923ee17d401b87a303d203e48f991e9020634aa082c339020a47a419c83530b9204141a591d3000a138c8f192e520e90416002833906a6129c200856706960c84082810b1dc610942e486cd021610040228ee3031e15f43d091db025a41ca082c33906a61724002804506960c8427191f123e6475c066c7a10d76063c2e6895c81071aec1ef400b86420ce40028111010604141a98401020e0d2c25380cd00160e0402287a1277622e4498808d0b9a257497786bb23ea138c8f843818f4240f402293bb117224c404685cd12ba1fd436486cb120215c435d86b51de2527216dc4e323b1002e1a583390642001425381110016020c08283530802041c066900323b6011423086bb081a45bcad186a705aa466c7f89072832313e4a8540cda77622e449888bd108222cc45a811d0d9e02343ca95130fda22243e5872b01aa059c3cb823d097a06dc1c0841d015a409c0668191076a210c2058e46815b1e5c06a823d111212f40db87cb0d9e04241328045083a03341da86671226014c1f686111339014e02980ad101d0336395840702ce04241328045083a227444f889b1126252c10d892517ca033406c86110d66198416d869c820f04441a98105080200149dd88b91262) (q (ReplayFast.packedGroup 6 0xb9403e40bf84721da419d8233039e1e1411c833b02360d5c15f81cf02fa0c6205ac33b02360d5c09f80b506760e7205ac23906f20f7405a93a505c602fc3618300827f06841d2413d847e090458d8071157504ee2ca8cfc825b006c189859081230ccc3d08090824f0c8c96b411986ce00041b140ffa98a38fc07f410d8d46531437d41078c562ff2082c11928be5c3206ac0d521cd03c62fe838a81ab03547e984a721ad035e35d8e4881ab03c485790f30bfa41244ab88bd10664d1486086a72172035c06a81038076103206bc0f1215e43cc2fe86b112ae22cc94690d700ae035c00290f10cee0bd2078c0f104de01dc48b950281e309bc01d807721e617f49a488b7125603c435886c10d86540c38390d701ea4b4c86040f5847238641708021050e056a078d0f300764d2445992912a0609bc03b80d721e61c1c17a82d505c24304758904881af43cc07890af0bfe035c0018fd3003e03bc82489692172439c87990af0bfe3f4c3ae80a90d1e4302078c0d700063f4c07790f321ce17f44ab88bd106641249a290c10d4e42e402b9667056a035606a90f081b3144c9d040d7a1e6035c35d90f1003e57cc86b40d7803e31c206ac00521ad03361749420817f08e4175815a811b277c5f040838bee3e7201ec45d1d3626b4041803c810f03bc72584c50b66125c13640838bee010422e80ef12ea02fc36d8e4b092e16cc0fb403d88ba26b4001970101de25d402f849509e2451474d80410079017e0018c66807b00f4a4492371d4200f48a28321065e28245a08135074e0edc4e091a8807b09cc85b402d8ffa078a00ac807284500462de8234801700049834005814200060008005002a00440434005802a004401680050bb6498a002c08d00b2107c00a8011000a00dc041810904ca002c1a583390642386c84e83c1015606e49324015802a0004002808d006e020c19086012b09004600a800500be250c45d92bf01060004002801500be24fc495894310620c840168609007a1ac4008808d0bf61e84005834b06720334950819903724252066c19920d9017e1908083000200542fd830480231e842fd86cf0752199c25e810d111624ec43d86f905861d0c00886550c1e1a3201ec001002a17ec0418321089100b604180150d9e0004002808d006e0424132800b06a60c8406d802d007a079402f926b073204fc8dd8837117e0334931841f00b21854acd8e1b1226125c234929324c90336002800103ca023401b83210106042409f8839104200541f1836b2512463c07b80570875017e01e81e5039900f636780370212429484e81511dc610cc08881df11661e7442b83d6805b000400a87a106a6036c0418005064200b401e87a10d9e044484d402d800200543d0835301b6020c3678005064200b402f811110aa41b202fc7a1007900b61a980db005a0c84002801500021e8404181e5075a0e9c51c86cf011a00dc084826500160d2c19c81b90d4e54bc16a805f00ae185c15a8da7139e21c40a085d101465c1a02fc22b231900b6000801506a6036c0418005011a002c1a883210f421b3c01b810904ca15ec1ad86ff078e2cec0c3893b127e3834704888912561f2c25e83ab005a425c08390950842199433f89130d721a2c30986172b4d00b647186cf04ca108c2af951d0a7656c484a86650cfe244c35c868b0c2e1cc200ac01506a649bc00280012152079404181090642295a00ac015000a0234041810900160d4c01685fd06422ab45e8807f086100b60b9909e802b0d4c00a80ef00020014046808300160ce4190802d00be079485380db0275017e1a980050016020c046800101de0054084802d0642036c771402d806e49b484f81e50b3a46f43538a0317a1005600f84a70672099c304876d06024e2c1c9400180020d2c1a9909306a60d2c0009247011a005492f8ecd117a20cc9308005006e05aa00ac34b06a6000493092470bfa023400583392126255c45e88330bb649349a288cb236e06e4928400186420d2c0028083011a041407a80152486176c1a58321000a002c041808d01aa041407a923b005a000401b8109067206e402c841f235a2cc441492da805b0c841a580050106023406a810501ea000401b810904ca48f421080ab005a106c91d402d86960c840028083011a041407a80cd002b0004190834b000a020c04680d507b6041407a86cf006e1aec0bb918500be035c91d400186420d2c002800b0106023406a83db020a03d436780370212099419c80010dfe24ec4a18831002a490c2ed923b083e01649a2880f235a02ac0dc923c802b00041a583db01061b3c1908005002a1bfc49f892b127a20544a188df1062002c04680d5020a03d40c381e703ae1aec06c867d0e8e040a00ac00106960c840028083011a0f6c23b400186420d2c0028083011a035408280f5005a490c00a8037021203dc09e927310720dac410800101020a4c02896c3230900b600a879306960c84002800b0106023406a83db020a03d40f3924103aa1b3c01b802d0b6603dc35d8dbd0992461446b805f111248ec1f587ca805b167c271853b05ba48fa00ac1050f360d2c19080050016020c04680d501ea079c0eb8187005a20a446b80152486036679080f70d764d1426484c5235a4ae424b849b252648f200ac00506960f6c1908083005a24eca89800b011a) (ReplayFast.packedGroup 6 0x8bc10f82270c5209a410c86b128420abc352836b03020e1c1c181770622077430480a1251e00640198e190d86063c3c481cf021a1e2c17d85511452514c00e835909de07f40089206803b020c08c83fb03aa0d9c00e91cf23321e048e5401da7820f8c00e41dd8c5201bc15783830d0e07bc05981dd17720d9460f41dd8d0e02cc037821928420b5431482af06d60e0c70c838703021b0c117821f04d21a9432681cf03de020c751831124ea07e40ee91470bfa44ea10ccea3062208bc10f810105ed07be751806f0c520abc0b9868709e62e941c1836b0166139c0f7420f8a5603d20f7c2ef03de07720fccea1234a48649a0907e83df0d8c79b913a83c314ac9c541dd83ba44ec8a091311c4a10ca0eec27d1d42218c8e58a75242505de22c958681671a1c059806f28420b8419080a1224a41640bb86b1228e199c0c1913a82ef1a1c0598321014218a474481dd062a29ac7ef860702ed0776343806f284202cc19080a120b20b848928629055e0e0c16a8e89227607740b980f10ebd077634380b3064202843148fdf0a5615fc0bb40b38c5201bc1578383070e508434382e90166181c19084f30ec2020c9c58329065e1b0c0c791c90f5a0772059c06f04de18a415783831d121a1c10f824102e602cc2788177003e1b0c74085bd092a0a1c34f41778c5201bc15783830d0e09042788e8902e650840f0865b08b214945e194c502ed078610f852b2a223a020e8c7670eaa07ba0dcc5ab12d9066629284a8831b26cc1d2416fa2fa48c48a196c52029049e3c483fa810f2d4c2574085a5a61e647584083a1b2438c0438fd10bfa255c45e88331166020c35d90e10d62049c856928f0c120064823807b268a436c85f808501fe43744d186790911049e1588fd0810f020c35d90e10d621baa041d047010e3f4404190bf0f02438a06bc0a90f89020e0438fd10106438406b82b12159035e0438fd101ee020c87086090d4e0a0c94790b7000e006402b807b07ce436c07f86210cda43749b18e3f2b7e0b540e8878f027e086432d8655031a066430087eb12ae392c11688b30b6622fc946844326b605bca7a808d041d021e04190e1146e438c856808703c23a82043d0e30bfa020c87080411d263e7475095cf117a22dc190865f0cce21b449590bf0d061e4c22f860708ba027c2528a0d2d06432c09390d71b5e261c6334083a1c6020c45b892b086e42fc04382c10d4e42da043c083116e24ac21b90bf0d4e436435d85f7216e035c856804b208e3e7445c88b5116e24c446c892b010e10dca98828511a642fc0c685d506424e9496890d70f4e36bc86582770d9e06e44b381f921bd0b067e8858108190ac615890bf062e09bc86c803b21c64d2445e886d05822392158c6a7216e0ac4a8190d8862f436401d8077062e1ac400f80070d861b043d490e30c52068432f95ce862f181c86c8761271642dc37b90468583063485690d9008e090417c94df117a22dc419892b106a1e7c1b7904683c343640c690ad0c060b041208317217e0edc9b190dd085e02ac33288b702da24ac0ea86850f26078218bd0d9215a063430182c10cce0c5c19087930a9a20440ea95f886cf40047e8850f278101ee313807a86c7010401d80471f690d7e730941c86b71a9c72a427b88b209ea1abc0f70bfe49fc97a886b0012556a1a9c7ff0fe2148a1a8c4ef005d0bd635b82f4869718849d543398a520e9218fc059142506ce74481b2857f0cdc4d84265803e1ea445841ef815e1e2c0f742578a764ada108c5970b1a5ce2100c78b13d23844067ca9313de2b4a04ec4f309de3a4c22f86df0ec2181c5dc8de30b0a283429482010e4602741908625003e063c06793310d6217bc7bd8718819f0efc03e84950c965ce204ec45f0ec2378c30382010e461b7c2c2852909ca2ee428b8e93141a1a8400f84a509e613bc108809d06be0c7ca7886c3057e09dc067849504ad027602586070ec213bc22f8bb90dbe16142948627003e12943d4809d14b9084622f86df0b0a06b431288a904224cc40c7420188be1b7c27984ef04020814132432780e20cf416c43238b422a4208ec2e52c9d014e08e8052808b04740224319823a5412189c11d10b1086e08e821a860b04743e642f5823a2452175c7b10f5a02ba16ec7cf10063b4a16dcaaf00e22c2a165c3691429068630381a104e10b0e3138bb8857f375c3e080ae8537181c3b08654852b403ca818fde810b02ac0424293801a1142143c459021a117c00342798f92365a139c73d1551099613c8408847308e43df4241998209040c683290b91090619589ec846b17fc11a423987ea1e143db42358bf64522119c13301a904be11c812e845708e4193414984720522104c23916dd02e611c80b8812f08e404b420184720b2a0fbc2390efd07be11c89f6805708e401541e3847226e20efc2390b75077611c8d8c839f08e44da41cd84721d4a0dec23915cd003611c800c837308e431841af847206ba0d0c2390a91066611c846e831f08e421c417f84720dc20bec239052902be11c80ae82ef12544b6417380922edc001938882d708e4401878308dd056e3b287be82a3102410483c28283039c4df413f847216ba08dcb1b00fe2f9a07ac949003e5ce205fc23d2c1102d611c811b06760d5c05a8769027e03d41008233039e02fc1bc8cda827f)))) (q (q (ReplayFast.packedGroup 6 0x1f41728011069e07043d689910a7e06320e0c34f00fa0b941fb8b8f07fe07140e693e3033d06ee22d81ba82d711640b541bb800e036606c84528373144469f41a18a2a11520ccc0eb253905f62908bbc825b149c0be812d0332007c3d58347042209020ccc0f5281e1f520bec52701ea05f40c78291158617a4481417d8a4e03d400f942b064504b6293812d0d6224d4a3d8c6e825b149c28a852f025a05f42b68405003e0c720bec52702fa15bc202852701ea007c2f78ac482fb149c07a85ef1a8104b6b588ef328f622ac5958d471a76211c00f941d158e01fc355406ba98a01aa087c071160a007c292812d082222b448688ab129607540b887ff261251ec5c98567021e081c6b293ed1ab9043e2b38d7927da043a0b8cd6f1abe2ff46b887fd037505b6182914682d7189c286844a82970f541998a80828310bc4ab8fbc827b406480782eb1f7904be20a888281630fbc0c6408981c20152036c2ef00223d2a00ac34d018d003674b851d02a6057c00682f700fa0e945118014801b0bdc0af8b39029605740068e9702a6075400395a305d2001c03992892b460a9c3d4843500da144c29589c7160a022463e406d84fe028c03987a908a622c4b05900f1f7a3f7c302816c801b09540068459025e09ec2dc8758801b0954036800d01622c8c74b829303ee447429b82f6816301b403e82d50162095474b81530a32146c285830f12ee0e9409e406d8386071412a81f1025e1444036412f84f604ba036c07d00da4d8c1f382d10bba55da09ec07d01c203b42bb82f6825f513c17b4129879e4fec15d41238eda4e2a022c32d008903fe03f8bd081bb116407f40b78cf21cca010c0210032026204ec0010749021e03f8bdc80233c6c0088087003e048a043c0110ec2021c157834f01ba196a043c08709de13cc1024087802213bc161808702520274b978ece813b1d84008812901ba02742798b4f09de04bc0e0848501f202dc0d78e80825f04a404e801109e613bc16180f903ba14a4b0541298ec2004432d408780222ee42f18761169e177c27782c30c0e1394043812902e2239c952829e825306644b640878e3e1d840088bb90bc62d3c2ef82c30c0e05ac06e829f010d03760088bb90c520502008c52508b21d8430386ed0c6e004400f80712c5a05f2008c0dd08be04f429284590ec21bb431b81290372117c31b8287000e097c38b801103fa5c74276824f15a504a65828355025201fc08d8ce517b904a656b8ce51575037622f84590ec2181c37684f30a02275406e829b2c5a04bc27281db0a5a14940d0896d025208720d0c63702fb24843688355067104be06e876108b214940dc807103b1037627786c10c8e275436181a101ba0cf428084f308be11643b086070c6e13940978129096904be292801f09e6097c38786ed0e962544486834f003e14b428984e511062c14097807f01f104be5678ad3025e1ca410088a0825f2b6456989e904920b4a06ec6c10d861d84097852d02fa067c06e433999ca59aa175c54d1fe904f60fc87612032181c31b84ef027a196c9c5900f20223fac2fe849505d6320429685250fba10ac5828c7d116609249588e4c85d71d84277860705361894b1682eb09e603e2182d01912d246020a0c09d000d021e043833901e904c6194941d00b21fcc20192811ca215e439485f52ab21854377891b102a22fc4898131123a1a4c18240eb81d605040b14333879e1e14045423387d208ca154c72d0c4214120e7c5290b3d01ae154806b039d0cbe2b484dc8653091c36a946c864b568c08643179fca3a84818431582a23b540454311864219ca17dc41509e229c2159d0591d4241fa0dfcc7f18c20c4464d81bf0fee14fc586824905f6324c9828c711156252c103c1d30c6e4a020dfcca1037e0f5418a8311193631843ff82fb192614fc5868169011a04acb1b41bf862a0c4464d8c610ffe100c17d8c930a7e2c3412481692612105c2b388ad0566325c2b48ca3040e313c0469437037e04ac03b821b13ba03cc55842b398c20bec649853f161a0c4464d831502d2270c1598ab11dae2f6a18ac3111936102418a856f0ad6328c4f28c96862b128463043118a4a31c217dc51318e10b063e787d3027d04a6027812885633bcc47b94108487090c2cb8bd0848710245ef8bd90486159c1698911115e3bcc5e642af8ec22ee453b86250c460baa13dc00310bd037e06f91db0666172206fc32501bd099683e920b23fe15348d1419383262642118c6a304c908a62ff92d2843b174c10e413d8c4e09ea096c23d027902e6014812c812f08a405c40258452025a011c023004906960d2823081cb5be407241498292511210ec5df13b502e610e80b8812f087404b42ad86160e22155ce99282e001a13ecd4515dd045e5fe8c01022e15bc708840884ef02f439c42418e122642117c0f512421d6a116c3631e6e3f8c01a905c843f248413642198d4a1a8435182ad1d6d07f607a801f0c6e1944672825e83f3001c80786b1203207e47fa866703063ef20fcc7e91be2404c80888cb1f7907bea1096d10d8907763ad8f932e7102b619680ac839f568c31684b4831f09b456141818556063a0bbc17700e25cea04cc099013505de025937b00ce0eea059c0710f5227ec39c406f849e12dc5c6401d806a17cc1fe401183de3a8c059806f0d0e) (q (ReplayFast.packedGroup 6 0xaa044c05500b314ac53e4055803e015402c81e10006118402cc059010201ac16540598102016402a800317860b5c3a789e705960b5c02a8003178601643a789e70102007c04486290caa09c4160875503c6022e247804c8113000c23040818006217a034c6bb037d0166001807d1036015403e94c5003e000c091846105950156001885f00aa01f4a6282ca80ab175c2ea85d3000601c416b8461002219240e58ee1270e12d402682fb0929014688b817b2275002602a800300121a9c9cc928902ea192c230881b0595002602a800900020a22004c05f04a601a41fa80a10006504c02a8051003e03bca3b807d0506234c2a282d50bae006c0418eaf063602549ef8009057a06fc29886bb00b101a602f825b04a6000ca09805500a2007c1ea950107de01f418685c326c6123c2048c672cd614ac289810e80bf000c146405580e20154000800516ea027400b850100d10156001872700aa000c08082531dc22f0c028801f00be02841fa869901020e241c783b70fc2170a040c05107ea1e140508003282601c400f86a715060ba42a283d301060e140df840903be503c1b9886715f1017e0018bc300a2376c9c18567281e315c2508c7c80ab0884146405180aa01443048003003e0f5403e828d103601ec12994c507f6017c24784d32cd6500450c8c7c80bf007c001860900f653149478019002e03845e1805f016e122424240558002000c03e8bc3011101460018071003e2f0ca09828d0e4e01f4110825304b601541fd83a700a21a9c1748db10fb229e45f1928908c2381c11740518006151404183430e4e036c00f80ef0102025400481bf0a62022c4e08050812b000c83f900f22ee007490b40818006486491a918120320ad4040408b81b614c42f588cd23521aec8d54079987a12e461c405180f2000c03e82d501de3abc3938f030a623e7445a88d90a8a020c2c08bc306420cfc1c480590d76131424b8051050a1754045879307de25749b185cd0cca0444913408b80060a34129807d1036007c1fd8887058a1222028c00300fa0a34129881b003e006402883fb058e122444340599e063c4491b80452399014600c8017000601f41f7936305a20c3424785dd1316319a004c0790006163c0408141116a205400490171fd61aec67140098006163c0408141116a205400f80ef0076599caca800900a201648bf917920c6135435d93271c9629fc179860f0b66125ca3d84570a2624d2040c00301de4064aca918080f3000c0388001013a0a04469828328ee01f414680170ba6206c129807900d20354295808103425312040c01f032901a6001828d04a601c41cd873707fe200411c81df2cde32ec096405f8c120284133801f0c524e6423a80cd027e1d3c4d0878b1c2900f6ad4866528c5000e150805f092a13bc038845d0006020424796ef00d202640248e65007a3d5400f876f285614541b69417179e04d451385c281031174040803d011601c407e80032dee020401e87150e0a239c136408b829e087a040c527007b017c24a858b000601c400f802100fa00f42df8e650baa53142448948807b000c105807700e2007c5e78b0318aa2874637803d04920a2c4e840798296022a005c4a70015015e00584a72411002e02b91b30016454c921902701ae423a02bc00b2486066cb638057012a4a6a02bc00b22a6409c358925d0bfe490c4ab88bd116a22dc419886d11b224ac4728683211e03dc18480c9131a132201bc6a72d8d002e90482810016140492f400ba486035402b800b006e494a02bd48922a500de271812b07e20532005c057006e409c005920880af17ec92e403780ae00dc04a8185241200045cc960a806f490c01b810b08464afc459928d2412000492e80570312061c847808100fe01e40568b3123b646cc15b92c70506461c46982d50bae006c531829c8103482492e8001257e22cc471950b117224c445e883310824a3404a8f35010224142a680c523b646cc00480a70156029415b8989249e0c4c8c38e3f11de0b5415482a2810304ac099887907e220942c5872911422ada02bc10b2486482495f88b3117a209c420803708461bb4b6d813901be0adc8c3826100ae203c04080c1211d02560c99243007601dc04a80ef24ba4d2445e883302ee454c70b9187024237c448c419baa06454a0bbd243211e00ec9a488bd106617f40388f35268a46cc90480010a020a044698283258e497c06a80190baa0b9402282d103360e9204ad24300e203bc04a9187091e05dc813803b1c4e454c92e9349116622f44448833241200048479345236602f49b183e70a020a041d3925f01aa0e9425e819ba3b60f140de4095a4ba02540c9d02702ef0a849044095a48617f44ab88bd106601dc04a8df1024346cc9a2908e812b490c813803b269222f441988b3251a22fc077924900b2599c04a902700e2461cb63866b2412493c000839b211e0dac9a2834b0dc246ca04ad027248600ec9a488bd1066423c24793450fd246ca047d42b038631f462b9305115a243463381c318fa007c556824d024209440a987a9011e02544f085672e0a32043ba804c824350ac0e0811388b6070c26f804c81370fcc0c940978b1e4eea031c1c1034e06b40bb804b003e044c2df9307013613fc2ea80630336007c09080971b5e04620e1c5250a52070600f809e831b) (ReplayFast.packedGroup 6 0x33dc01688ab12961ff45fa863d250206e200ac03b000620242c993f102c600541d9403580a2149c6398c55004e00d4b5588ab1296229c201808900a214443f78c6d18d61ddc39482f5250100d603882472d5e265c01a40898bde009e028807119da1ff404486bb160a149c0138d291156252c28892811a4102260288ced0a4e34a40388b05004e22ac4a58247011209e449c40898a4e007c46a407ba8f2014602882ca80570004015405198de000c4ec807d18ce102462a9409079a1282023c2b118d900ee023803b00f6116426f928f0032020400f804d091214ac18040478116027c204801f0076024c1808081037e01ec22c8089002218dc24a84df079202543fa8047051618a42e592ab024a503c2788051011a084c119404780f600ec22c84df0116123c4e58046811700ec03d84590102022c026409f803e00ec0498301000601ec040809f13b2013204fc253000627641a28972812b322c25c8c9c812714ac03dc07b07aa024a03dc09300f6000c28e836c81270224040848280f700ec00f865b000613a400887930f7e2a043c2809500f6182418884e3012631140ea825304064cb41c64093812647fa04ac03b002258cc040892105950236040801f037e323425c8c9e8113159c0408089092a0132044c03b087a116426f403b807602240018253020200ec040801f01c650ac5ff403b8076017e129805e80770254050808d00761aec388403b812a000cb6685eb0142023401d809f246a4d2445c88b7126224ac298830701062ce41ae832107a248da050c01f037d027e0048003002645d402b92790205025607780952432163c35391ab119a422204ac01f037e03bc35d92170d4e163c8d488cd210d023600190170d764062045d66f1241011e023800301de3ef484490592d66418a042d13b066a486a031c08100c3007c5ff966b00e22cbc123819d083222ac4a588870a56144c03081710c7a4a040a14051803e03bc32a85f10c12018c15988cd00a24862031d1251d424692028c0a9119a20fc89d4047800603bc036804700a222644668bd680a3000c14a82a506ae0142023c00301de05b201bd6cd00220c0c80d4017802e0096001809e802f28dc0d880630a52063c00185650b55004e00b802500263f8400880a1174a046200bd029203a015c2f98017004a400c0098fe11b8e4034280828120563efc06a842d00ba011200bc037002e004c7f08ba5006f015c35d9028804b004c7f081b500263f8400b805720521aec01b901d085a4d2445b892b086e3fdc35380251fda0a0c46992c70c2e17542eb801900360b8c6d482d106361d0c806837906f606bc727403780263f84000900c802f004480e902b01aa4afc4599299006e004c7f08fbf2052407481592bf1166238c3048285002e011c03e82d501e23fdc4ca9029203a40ac95f88b311c6004c7f08609050a005c0238fbf00fa0b540788ff709be24a4adf82572045011e31384592a3e11540c89022806f40a480e80131fc218248108fbf1196567480f849702d5004e01b901d002240ac009900306563a82009c037203a40a480680112056522406a8fbf0c0a011c45988bd116e4a44419892b016a3fdc00980ef0109011e80e9029085e3efa01bc04704de00dc7df9029020a015a023c0571fee407402390290d76017203cc41d176100f601785388073085407989b6806b000c2f4401d848e51b4455894b11de211c457941d00fe04c2005c00b0056022c0018bc328260524204801f037e03bc19082d7012a07ac0b7808d014600d40529117228e007401c86bd00220d8411a914905f21e8401e96bd227e449432793630cf256fc94982cb079230c415686490b0e01e4235841281473f7c750900e811b00ac04580031786504c0a48409064203bc005809503ca020c16b808d06da054403a83a7014e3f7c80c883f014611c2053c01f037e000c0778035014a451c01c89c101ba4492052cea1014a460488f967a814b5b148bb40959f7a416483196c521110236005802b01160234001911d265a025411d8bc3282605242048071014e0294a078b04814f503c62b40a5803e06fc3fd83d9004e22ac4568847121a085c0528c671d662e4c63640a5aa0239e462582ad0a110256a808921086a03bc63782db18be0e8473c8c9d06523242046c12b2e15022e015800b00062f0ca0981492dbe0226001885f048612545e840558a4a0132015c05500561db403883a280ab00ac00580031786504c0a480550102102400f81bf000601c40448fe715ee090c5e6816708ca109a044c409003e06fc00180710d761af402b80890746022c484824302b64f32045c167081208f418381eb017e0234423964318bd0226001807101de0ae416d890903d612845804055805601c4b708c348057000c146825b00e22f0c005941305fa0524015811d26c625bc045402b8812007c0df8003051a096c1108bc300fa170c37894572a02013417c81ab0bde12e41678c9918922804646400b80062f0ca098149003e03bc02a928900560e541bb8df1079606fc04484590642002c18a940f2d6d002e00586bb236a455484880a9046d022632d8c45143a002a015c08900062f0c02a92890e9e504c0a4801f03920c2c1c2802b188a196c1cb402b882a000cad1881b0c66504c00f82d708b2144c0979601092a0364245880d04d6))) (q (ReplayFast.packedGroup 6 0x485490d84e32426042c97786cd1f06135c03080770096507489d80851ee901866848e5f0d4626440068461000e4a241ad83ff0426089c6ed40298d461b143f58e8d13221dd405f86b1160a00742b3802700c2030409d8029011e3652030c8ab115a243402b8d631abe35945fc898300fe102404782fe80af211c0e980872839009e013801f0012074ca3e401d80ae35c452f8cfd14b6357c6b9801d0189015e25085b71a0233ec029c1d3121500c6204813b03ce03ea014cb051a02046c7648cfa8037006c7468d090d462644006802304620264018809f12e2001c39c82e10c9602ec23f802903aa001409e4029800e014c515893706b60c54115925b23b2490492c80f9015a035200dce5f0d462644011801b005202044b8800705c2192c3a880b90576234c1fb8396801b1dec3ba807b00c2202c05086a30046025403a800d10061fac09586b100b213cc278802f160a05e42a3907d241647fc08f813b016e015c020855905e5028603d880b00ea003440187cf0d62039c39c958f017a11fcb5b8a2b126e46c492c86671b42490203ac061001a01ec40587cf0eea1a8c0ea8075003200a407380a10e721114ac780bd02be13cc01e812904c901d63518023016901860ab86a3004601840a3823080c301ec40186a3004601d40a98061039d01d6351802300f6202c4018153081202cc00680a300e902ce164806180c211fc05940a382a605642a340758352481a006c07b10061f3c3518023001a054c1ff83fb028a030c0aa8341018e027c13b83d2801b1a8c01180df0132037c351802300f6200c03a80a30f9e016423080070d4e00343e340df80f61a8c0118019100602540ae83fe814701ec3ba86a300460d34051839f069a200c1ff81f503f60fdc35180b501c2037c05e820905b9028e1a6807b1006071a03dc6a300b21b12039c011005d01660088059005e19bc003828b00b20a1c32880730c6e149405f812b09e2144c24a8b0500f6022c04680a30ff201fc4e84005960a03fc002405980b239c4337822d00e600441778a2306420d3419d84f109ce057c24a80890812004c18b96b703d60e9c7dd8fb526ea3f1202cc0e30cde001c278852700b2125408680f481c719bc003862900e6004435886590c1213c424a8089045a406480d900f01c64052039c66f0352065c0d180070c5203ac402810d064a0a1c07682ab00e64a242e7873f258a030c0c040eb89e214b4294849501e903a6401942303dd0056125801481c71e7c11140e1939a03aa06fc9cd0331000e001842881bb000c0be40d780060d22037c00300dd033e4e681d0819b000c13940c98006041a063c9cd126503160018160818727342d840c180060a6205fc00301d102de00180ce816b27344df40b1800627a2055c9cd0ac1029e4e681a4814b000c4d540a3800609d2050c9cd1181027e4e687b8812b2734238409380061132046c00304bd022e001870e8113000cb0540818006212a03dc0030e2d01d64e68e3480e3000c25b406d939a23ea031c003153d01864e685ec80bf000c17b405380060972018c9cd006101460018a988087000c557403b80062aa201ac9cd04e100b60018ae08057000c569402780062b5a00fc003159d00560018a94801f000c543400b80062afa004c00315750016556800380be00ec00a876d000600ac06340038016005401d876d000a007caf98459002218dc004807107fe0e8c1b580028017005401d801f2be6116426f800901021f8c03040038642009c01d800b069a0cdc0368003001e3a84830905520ae014c821400fa0ba427c8259075120e010a001c321004e000c00583d500760d3419b806d045a03bc007802d0086218c4358889106254ec8ce90c30f9646f2016c0ef216244a489a91590212107c18f400f81de3e74a4788cd1d4222cc00791231da244ba013c00300da03bc013802d119a3a847ee402d800603bc7f1903508f23fe2013c0031f823a847da4005800a00ea00ac015007601c43b2819f0056566200ac003178600ec016800100160cdc0138297146a0052013c035000600ec016800100161a9c13483370012504c013860d0c66049a01ac03b00e200b4000800b01020afc29c8027007601c4001802d0002002c1d18bc3066e0e443ec94e914a200d403a8051091e00ec01680010c1a000c005800928264dfc68940518012018a01ac03b005a0004306800300160cdc5e194e907221f841be896f26fe00b401d800900062f0c000800b066e0e443ec94131a2500b601d8071006a0e92004c035001200ac063803a805700ac01d40098076000c00486a700fa00b41fa807100f60afc1a7833726c612cc02883d52826020400f859701ea59ac087889080f700b401d8b5100fa0fd41a7833700124d8c35384b300a21ebc0de405180062f0c040803b00e24e0c24883912dc203d2004c03b00fa00b41fa80e116a201c4176803507460dfc0ef803b00fa0384176807107460a9c004834f059a020400a805108b21254a62804c80a3000ca09808100a21254306826b18fa0594061405181b2009a01ac52b002900b60019413007601c43c2802d00fa0a342d48965150202c417286ad0d5209f413880092ac600ea016c7850006504c01d832726de0f4c3da818c804f000c2308015803e31c402880270b160144013801527d200d403d8d511742) (q (ReplayFast.packedGroup 6 0x8458a87eb000603740058403094210645a2802d1b0a363c0b480648007001c000849506a2002427880830a26004403b8003012e22d446c85ef00422c543f586b1002e005426440178002001c24a8567091e118c002800f00120034250970500c2014c0c540158002001c00485ef092a0d44289801100422c543f580770a56159c2478463000a003c00b946d002a22ac5a380571b21005e0078b2100c200eca0e40158d620004003849506a2002427880830a26004403b8003012e22d446c84c101a617bc0108b150fd614ac2478463000a51b407d88ab115a005457880571775005620181d70562086c59f81691b0d004e0008007092a159c2478463000a00342f78093139204dc6028b5505622faa008c009000e003401440098002001c0068525281e0044017800508be005c0fc4007800212542cc85ef281e0004247846318ea10240238c54800b50ac000c00500fa000429484b300990016002880b002900160028409160a004c00380010012006404480c9001a1284031856700fe3424a0c80b101360b6497640198026001c00c83a5100e006a00ccc7d00260014204809b000e00741ca805b00122c141a984a113c6159c633812b003203e200ec0070026007200dd311041d00160028807002b004c5884005802a125c00980048033067c017401583aa00540068c76802b2fb468f80070746004c74685390e7e1a8c1d2809d094e00044028991004e3764012401398ce01cc003cc670a26089458280070386023c00780770012004c015835f003d004e1128b05000e070c047800f00ee0024633800d00264c1425d88ab25ee354a009c225160a004c00381c3011e003c2048c67001a022c03b80090806355c6af8169048a019465c946d03e60232009cc6708be001e633852518ce001c112801b0c6e00540098b050012003404580c9011a01fc98287ff1156252c2899281003d005600686512c090006000800d18cd0006633800100e60012000c001000b342472f804d051e01f2000c001002a001a000c0150c520864002800100321934328890f00b200441b2804d10161464057817f070a1d0200cc0f50c52016401882590045001663380150032004c026853300090066949803300fa1a944b5867500321f4401a8529009900d64d283a48067086403e8033074a0e6c403873701ca132c0f1878700da3422019c033073a14d4026403380fa0b9c1bf801913ae06ba00cc28f0099000600c80011bc900660198a370c12001c10c801900aa4e3a019c015000e03642308015000e086429b80f48063022400940198c524a3c3048019019d009ead08e29007900961f296c6803b04541d1401b801a06ec23040178812006c06b80cd28f6010c03f852d0419002e68a94b1001500560e1804c8007004c0018017002a007474d8bce803b397c04781c3004a019c0ff80e9009241fc04182cb060e009c65991fe802b005408980178062486200ad219002e3a6c83f8495002a1a9c8d24015a27600fc90b86bb0452124c493832125224d5c75883a705aa005404184ef0109005e90b92192276041483f40038026486400e91a50096005c51b828511a654c490b85f124361aec01981c3001a07cc969801b000601344938639092a158c27192128067486451b803180d2485a00ec0170b7e017c0e1800d009a1754233848e8027403c80c801d0062151401a8012806300cc7de80390bfa3f7c018803705e238741de8ea1116e4004198892b00264a841db9363202500e6278801c806f3f7c01b9502806b17f40a088bd10da3ef402080351fbe0a5401892f1006d00d62fe8141116e24ac00e835d203622e449884cd07a1007601a8083003a406c7de8727002651dc18384ef2155007601a8083201e370401c80131f7a00cc15e801d20020cfc3d382828073020c80780911f7900d67ef8083201e00c4a819489006d00ce8078fbd1fea199c0208033203600445329016806700cc7fa900f1f7a2134054866704c601042fe842f0306204409e8f23116622dc11f81b7252224ac06581ed1d621b7442780d10d221fbca5a888106321b3c16f861f00f100ce7de8ff50cce403c95f818311661ac4948897f1d6100c68078fbd00621ac43478ff512fe1aba018cfbd201e0104353805d1fe900266768525001233b467e8c8f001a0292014d607000d009e944806a804706cc003401d8bf6011200dc46d00a100560538172801f01c4127801500dd0036296800d00e60a1a006ce8d0eea144c007803d06a20e940cf805b013a1394386872108c2111c01a840f1d1a02fc35186c50fd634244c8800d0eea008c3588205009e2c1420480ab05920072007c5131d1a02fc35186c50fd634244c8800d0eea1ac400784e509de020c24a8b05003a009c08b807f0036023c204813b006207a401c401b88c225c40038fbd2032403c16a8df101e23fd2007c513005250ac3518d0908e63a3405f86c50fd62644ae2801b006601dc247846300760184a0e8b1f15d22c940078b210e020cba030cd0f1a1a2e2c68587010b6d00ee421884711ea242c2db8d170aaa2e32019c6a313223a34014942b0eea118421a8bc1041a00ec6318c5b112a317a00dc6a30d8a1fac74680bf083222ac423800d0106006c2898029285600cc06d84970d62128426088d711c2237446c88e3108224c445a842b2432) (ReplayFast.packedGroup 1 0xbe0004a0780070a4a001c2968001000e003429585ef002612542b38005001e00241a885130022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37334 : (runProg 6 (evenMask 217) (s37334,get4 s37334 0) p37334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h36 h38 h40 h70 h84 h86 h88 h96 h98 h104 h106 h108 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3291 127),(R Z6806 u28 28),(R u1 Z3 1)⟩,⟨Z720,(R (R Z4282 u22 22) u86 86),(R Z7634 u28 28),Z720⟩,⟨Z1553,(R (R Z5284 u38 38) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2549 49),(R (R Z6056 u28 28) u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3536,(R (R Z6973 u28 28) u70 70),(R Z163 u36 36)⟩,⟨(R (R Z911 u84 84) u86 86),Z4720,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1918,(R (R (R Z5388 u22 22) u38 38) u86 86),Z1918,Z1918⟩,⟨(R (R Z2776 u22 22) u38 38),Z6219,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3746,Z7141,(R (R Z401 u70 70) u104 104)⟩,⟨Z1247,(R (R (R Z4941 u22 22) u86 86) u96 96),Z1247,Z1247⟩,⟨(R Z2211 u44 44),(R (R Z5723 u38 38) u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2991 u42 42),(R (R Z6454 u28 28) u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4006 u96 96),(R (R Z7341 u28 28) u118 118),(R u79 Z557 79)⟩,⟨Z1377,Z5136,Z1377,Z1377⟩,⟨(R u106 Z2379 106),Z5827,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3152 127),Z6616,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3352,Z6831,(R u65 Z24 65)⟩,⟨(R u79 Z744 79),Z4397,(R (R Z7658 u28 28) u118 118),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5331 u22 22) u38 38) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6098 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3596,(R Z7031 u70 70),(R Z193 u84 84)⟩,⟨Z941,(R Z4780 u84 84),Z941,Z941⟩,⟨Z1989,(R (R Z5415 u22 22) u86 86),Z1989,Z1989⟩,⟨(R u127 Z2837 127),(R Z6254 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,Z7187,(R u65 Z447 65)⟩,⟨Z1288,(R Z5008 u96 96),Z1288,Z1288⟩,⟨(R u108 Z2277 108),(R (R Z5755 u36 36) u38 38),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u106 Z3011 106),(R Z6493 u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z603,Z4120,Z7422,Z603⟩,⟨(R Z1444 u84 84),(R Z5156 u36 36),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2401,Z5890,Z2401,Z2401⟩,⟨Z3195,(R Z6696 u118 118),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3420,(R Z6883 u118 118),(R u1 Z42 1)⟩,⟨(R u15 Z761 15),(R (R Z4554 u36 36) u38 38),(R Z7693 u98 98),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R (R Z5350 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6131 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z249,Z3644,Z7071,Z249⟩,⟨(R Z1046 u22 22),(R (R Z4859 u36 36) u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z5562,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u88 Z2892 88),(R Z6302 u28 28),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z485 u42 42),Z3847,(R Z7232 u28 28),(R Z485 u42 42)⟩,⟨Z1320,Z5050,Z1320,Z1320⟩,⟨Z2302,(R Z5779 u36 36),Z2302,Z2302⟩,⟨Z3068,Z6532,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),Z4176,Z7464,(R u79 Z645 79)⟩,⟨Z1483,Z5191,Z1483,Z1483⟩,⟨(R u49 Z2510 49),(R Z5981 u28 28),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3229 u118 118),(R (R Z6721 u70 70) u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,(R Z6916 u70 70),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4608 u38 38),(R Z7732 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R (R Z5370 u22 22) u86 86) u96 96),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u49 Z2701 49),Z6174,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3696,(R Z7115 u28 28),(R u79 Z334 79)⟩,⟨(R u88 Z1156 88),Z4899,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,(R Z5679 u38 38),Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6408,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3879,Z7287,(R u106 Z505 106)⟩,⟨Z1336,(R (R (R Z5079 u22 22) u38 38) u86 86),Z1336,Z1336⟩,⟨Z2344,(R Z5804 u38 38),Z2344,Z2344⟩,⟨(R u108 Z3111 108),(R (R Z6563 u98 98) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z684,(R (R Z4258 u22 22) u86 86),(R Z7589 u98 98),Z684⟩,⟨Z1510,(R Z5222 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6020,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z6753,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3296 127),(R Z6816 u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z726 15),(R (R Z4296 u22 22) u86 86),(R Z7640 u28 28),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5313 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2571 113),(R (R Z6061 u70 70) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3553,(R (R (R Z6980 u28 28) u70 70) u118 118),(R Z167 u36 36)⟩,⟨(R Z915 u86 86),Z4747,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1923,(R (R Z5394 u22 22) u86 86),Z1923,Z1923⟩,⟨Z2806,(R Z6227 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),Z3759,Z7151,(R u1 Z414 1)⟩,⟨Z1260,(R (R Z4947 u22 22) u86 86),Z1260,Z1260⟩,⟨(R u108 Z2223 108),(R Z5731 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u106 Z2997 106),(R Z6462 u28 28),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z576,Z4034,(R Z7351 u118 118),Z576⟩,⟨Z1388,(R Z5140 u96 96),Z1388,Z1388⟩,⟨Z2383,Z5855,Z2383,Z2383⟩,⟨(R u127 Z3163 127),(R Z6624 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,(R Z6837 u118 118),(R u65 Z28 65)⟩,⟨(R u79 Z748 79),Z4438,(R Z7675 u28 28),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5336 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6104,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,(R (R Z7036 u70 70) u118 118),(R u1 Z200 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2015,(R (R Z5532 u36 36) u96 96),Z2015,Z2015⟩,⟨(R u127 Z2847 127),Z6262,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,Z3811,(R Z7192 u98 98),Z455⟩,⟨Z1296,(R Z5013 u36 36),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5759 u36 36) u38 38),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3024 63),Z6500,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4132,(R Z7431 u28 28),(R u108 Z607 108)⟩,⟨Z1452,(R Z5161 u38 38),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5922,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,Z6707,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3436,(R Z6890 u70 70),(R u65 Z63 65)⟩,⟨(R u15 Z765 15),(R Z4572 u36 36),Z7702,(R u15 Z765 15)⟩,⟨Z1798,(R (R Z5355 u22 22) u86 86),Z1798,Z1798⟩,⟨Z2681,Z6148,Z2681,Z2681⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3651,Z7081,(R (R Z271 u22 22) u38 38)⟩,⟨Z1065,(R Z4865 u36 36),Z1065,Z1065⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5609 u36 36),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u49 Z2914 49),(R Z6311 u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z491,Z3859,(R Z7237 u28 28),Z491⟩,⟨Z1324,Z5055,Z1324,Z1324⟩,⟨Z2314,(R Z5784 u36 36),Z2314,Z2314⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6538 u98 98),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4188,(R Z7567 u28 28),(R u79 Z656 79)⟩,⟨Z1493,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1493,Z1493⟩,⟨(R u49 Z2516 49),Z5986,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3241 63),(R Z6728 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,(R (R Z6934 u28 28) u70 70),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4626,(R (R Z7764 u98 98) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1887,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1887,Z1887⟩,⟨(R u49 Z2712 49),(R Z6186 u28 28),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3704,Z7119,(R u79 Z343 79)⟩,⟨(R u88 Z1162 88),(R Z4910 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2168 106),Z5706,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2958 113),Z6416,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3883,Z7296,(R u15 Z519 15)⟩,⟨Z1340,(R (R Z5084 u22 22) u86 86),Z1340,Z1340⟩,⟨Z2351,(R Z5808 u38 38),Z2351,Z2351⟩,⟨Z3115,(R Z6568 u98 98),Z3115,Z3115⟩⟩,⟨⟨Z690,(R (R Z4263 u22 22) u86 86),(R (R Z7595 u98 98) u118 118),Z690⟩,⟨Z1519,(R (R Z5260 u84 84) u96 96),Z1519,Z1519⟩,⟨(R u113 Z2536 113),Z6028,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),Z6764,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3318,(R Z6820 u28 28),(R u1 Z14 1)⟩,⟨(R u15 Z732 15),(R (R Z4306 u22 22) u86 86),(R (R Z7644 u28 28) u98 98),(R u15 Z732 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R (R Z5317 u22 22) u36 36) u86 86),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2595 49),(R Z6068 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z178,Z3572,(R (R Z6990 u70 70) u118 118),Z178⟩,⟨Z924,(R Z4758 u36 36),Z924,Z924⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z5404 u22 22) u86 86),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2815 63),Z6234,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3764,(R Z7172 u118 118),(R u1 Z423 1)⟩,⟨Z1268,(R (R Z4951 u22 22) u86 86),Z1268,Z1268⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5743 u96 96),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u106 Z3003 106),(R Z6481 u28 28),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4052,(R Z7361 u98 98),(R (R Z590 u28 28) u44 44)⟩,⟨Z1393,(R Z5146 u96 96),Z1393,Z1393⟩,⟨Z2388,Z5859,Z2388,Z2388⟩,⟨Z3175,Z6664,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R Z6844 u98 98),(R u65 Z34 65)⟩,⟨(R u79 Z752 79),(R Z4470 u96 96),(R (R Z7683 u28 28) u118 118),(R u79 Z752 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5340 u22 22) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2635 113),Z6112,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3620,(R Z7043 u98 98),(R u1 Z212 1)⟩,⟨Z973,(R (R Z4796 u22 22) u86 86),Z973,Z973⟩,⟨(R Z2025 u104 104),(R Z5548 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,Z6280,Z2859,Z2859⟩⟩,⟨⟨Z470,Z3820,(R Z7215 u28 28),Z470⟩,⟨Z1306,(R Z5023 u38 38),Z1306,Z1306⟩,⟨(R u108 Z2285 108),(R Z5764 u36 36),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3037 63),Z6519,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4144,Z7440,(R u108 Z611 108)⟩,⟨Z1465,Z5166,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5947 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3216,(R Z6712 u118 118),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z88,Z3452,(R Z6900 u70 70),Z88⟩,⟨(R u79 Z785 79),(R Z4584 u36 36),Z7711,(R u79 Z785 79)⟩,⟨Z1813,(R (R Z5361 u22 22) u86 86),Z1813,Z1813⟩,⟨Z2690,(R Z6162 u118 118),Z2690,Z2690⟩⟩,⟨⟨(R u15 Z308 15),Z3666,Z7103,(R u15 Z308 15)⟩,⟨(R Z1074 u86 86),(R Z4871 u38 38),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2102,Z5640,Z2102,Z2102⟩,⟨(R u49 Z2926 49),Z6336,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z497,Z3863,Z7244,Z497⟩,⟨Z1328,(R (R Z5064 u38 38) u84 84),Z1328,Z1328⟩,⟨Z2329,(R Z5788 u36 36),Z2329,Z2329⟩,⟨Z3099,(R Z6547 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4213 u36 36) u84 84),(R Z7577 u28 28),(R u79 Z660 79)⟩,⟨Z1497,(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),Z1497,Z1497⟩,⟨(R u49 Z2524 49),(R Z5991 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),(R Z6736 u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,(R (R Z6959 u28 28) u70 70),(R u65 Z129 65)⟩,⟨Z878,Z4648,(R Z7852 u118 118),Z878⟩,⟨(R Z1896 u38 38),(R (R (R Z5379 u22 22) u36 36) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6194 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z354,Z3722,Z7125,Z354⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4917,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5713 u36 36) u96 96),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2976,Z6437,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z3911 u22 22) u86 86),(R Z7330 u118 118),(R u79 Z539 79)⟩,⟨(R Z1363 u28 28),(R Z5104 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5812 u38 38),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3124,Z6587,Z3124,Z3124⟩⟩,⟨⟨Z704,(R (R (R Z4270 u22 22) u86 86) u96 96),Z7620,Z704⟩,⟨Z1536,(R (R Z5271 u36 36) u84 84),Z1536,Z1536⟩,⟨Z2541,(R Z6035 u70 70),Z2541,Z2541⟩,⟨(R u63 Z3267 63),(R Z6777 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R (R Z6827 u28 28) u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z737 15),Z4356,(R (R (R Z7650 u28 28) u98 98) u118 118),(R u15 Z737 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5327 u22 22) u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2606 49),(R Z6092 u70 70),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3589,(R (R Z6997 u70 70) u98 98),(R Z188 u84 84)⟩,⟨Z935,(R (R (R Z4768 u22 22) u84 84) u86 86),Z935,Z935⟩,⟨(R u40 Z1978 40),(R (R Z5411 u22 22) u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2824 63),(R Z6246 u28 28),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3774,Z7177,(R u65 Z437 65)⟩,⟨Z1283,(R (R Z5002 u36 36) u96 96),Z1283,Z1283⟩,⟨(R u108 Z2273 108),(R Z5750 u96 96),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u106 Z3007 106),(R (R Z6486 u28 28) u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z599,(R Z4086 u38 38),(R Z7411 u28 28),Z599⟩,⟨Z1436,(R Z5152 u36 36),Z1436,Z1436⟩,⟨(R u106 Z2392 106),Z5874,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3186,Z6672,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,Z6873,(R u1 Z38 1)⟩,⟨(R u79 Z757 79),Z4512,(R (R Z7687 u28 28) u118 118),(R u79 Z757 79)⟩,⟨Z1783,(R (R Z5344 u22 22) u86 86),Z1783,Z1783⟩,⟨Z2656,Z6126,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z237 65),Z3637,Z7057,(R u65 Z237 65)⟩,⟨(R (R Z991 u24 24) u28 28),(R (R Z4849 u36 36) u96 96),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u40 Z2038 40),(R Z5555 u38 38),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2870,Z6290,Z2870,Z2870⟩⟩,⟨⟨(R Z481 u42 42),Z3832,(R Z7227 u28 28),(R Z481 u42 42)⟩,⟨Z1316,Z5030,Z1316,Z1316⟩,⟨(R u108 Z2293 108),(R Z5774 u36 36),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3056 127),(R Z6525 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4160,(R Z7445 u98 98),(R u15 Z622 15)⟩,⟨Z1479,Z5178,Z1479,Z1479⟩,⟨(R u108 Z2492 108),Z5964,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R Z3225 u118 118),(R Z6716 u70 70),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R (R Z6905 u28 28) u70 70),(R u1 Z92 1)⟩,⟨(R u79 Z791 79),(R Z4604 u38 38),(R Z7728 u118 118),(R u79 Z791 79)⟩,⟨(R u108 Z1852 108),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2697 u84 84),Z6167,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u15 Z318 15),Z3690,(R (R Z7108 u28 28) u98 98),(R u15 Z318 15)⟩,⟨Z1142,(R Z4875 u38 38),Z1142,Z1142⟩,⟨(R Z2108 u42 42),(R Z5659 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2940 113),Z6348,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3873,(R Z7248 u98 98),(R u106 Z501 106)⟩,⟨Z1332,(R (R Z5074 u22 22) u86 86),Z1332,Z1332⟩,⟨Z2339,(R Z5793 u38 38),Z2339,Z2339⟩,⟨(R u108 Z3107 108),(R Z6558 u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z677,(R Z4231 u84 84),Z7584,Z677⟩,⟨Z1503,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2528 113),Z6008,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R Z6746 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z146,Z3517,(R (R Z6969 u70 70) u118 118),Z146⟩,⟨(R Z887 u22 22),Z4696,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1906,(R (R (R Z5384 u22 22) u38 38) u86 86),Z1906,Z1906⟩,⟨(R u113 Z2745 113),Z6203,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u40 Z368 40),Z3737,(R Z7133 u98 98),(R u40 Z368 40)⟩,⟨Z1235,(R (R Z4928 u38 38) u84 84),Z1235,Z1235⟩,⟨Z2189,(R (R Z5717 u38 38) u96 96),Z2189,Z2189⟩,⟨Z2987,Z6446,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z550 79),(R Z3982 u84 84),(R Z7334 u28 28),(R u79 Z550 79)⟩,⟨Z1370,(R Z5128 u36 36),Z1370,Z1370⟩,⟨(R u106 Z2375 106),(R Z5816 u38 38),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3128 63),(R Z6596 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z713,(R (R (R Z4277 u22 22) u38 38) u86 86),(R Z7630 u118 118),Z713⟩,⟨(R Z1549 u96 96),(R (R Z5279 u38 38) u84 84),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2545 49),(R Z6049 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3271 63),(R Z6783 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3292 127),Z6807,(R u1 Z4 1)⟩,⟨(R Z721 u70 70),(R (R Z4290 u22 22) u86 86),(R Z7635 u28 28),(R Z721 u70 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5291 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6058 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3538,(R (R Z6974 u28 28) u70 70),(R Z164 u36 36)⟩,⟨(R (R Z912 u84 84) u86 86),Z4728,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1919,(R (R (R Z5389 u22 22) u38 38) u86 86),Z1919,Z1919⟩,⟨(R (R Z2777 u22 22) u38 38),Z6220,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z406,Z3747,(R Z7143 u118 118),Z406⟩,⟨Z1248,(R (R (R Z4942 u22 22) u36 36) u86 86),Z1248,Z1248⟩,⟨(R Z2212 u44 44),(R (R Z5724 u38 38) u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2992,(R (R Z6455 u28 28) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z562,(R Z4010 u36 36),(R Z7342 u28 28),Z562⟩,⟨Z1381,Z5137,Z1381,Z1381⟩,⟨(R u106 Z2380 106),Z5828,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3153 127),Z6619,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3353,Z6833,(R u65 Z25 65)⟩,⟨(R u79 Z745 79),Z4408,(R Z7664 u28 28),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5332 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6099 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z194,Z3598,(R (R Z7032 u70 70) u118 118),Z194⟩,⟨Z943,(R Z4783 u84 84),Z943,Z943⟩,⟨Z1990,(R (R Z5416 u22 22) u86 86),Z1990,Z1990⟩,⟨(R u127 Z2840 127),(R Z6255 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3800,Z7189,(R u65 Z449 65)⟩,⟨Z1293,(R Z5009 u96 96),Z1293,Z1293⟩,⟨(R u108 Z2278 108),(R (R Z5756 u36 36) u38 38),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3013,(R Z6494 u98 98),Z3013,Z3013⟩⟩,⟨⟨(R u108 Z604 108),(R Z4121 u84 84),(R Z7423 u28 28),(R u108 Z604 108)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5157 u38 38),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5906 u28 28),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3196,Z6700,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,(R Z6884 u70 70),(R u1 Z43 1)⟩,⟨(R u15 Z762 15),(R (R Z4556 u36 36) u38 38),(R Z7694 u98 98),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R (R (R Z5352 u22 22) u86 86) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2671 u36 36),(R Z6132 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z268 u22 22),Z3645,(R Z7072 u98 98),(R Z268 u22 22)⟩,⟨(R Z1048 u22 22),(R Z4860 u36 36),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5598 u36 36) u96 96),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u88 Z2903 88),(R Z6304 u28 28),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z486,Z3848,(R Z7234 u28 28),Z486⟩,⟨Z1321,Z5051,Z1321,Z1321⟩,⟨Z2303,(R Z5781 u36 36),Z2303,Z2303⟩,⟨Z3071,(R Z6535 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),Z4184,Z7465,(R u79 Z646 79)⟩,⟨Z1490,Z5192,Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R Z5982 u28 28),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),(R Z6723 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R (R Z6920 u28 28) u70 70),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4616 u38 38),(R (R Z7739 u98 98) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2705 49),Z6175,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3697,(R (R Z7116 u28 28) u118 118),(R u79 Z335 79)⟩,⟨(R u88 Z1158 88),Z4901,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5693,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2953 113),(R Z6410 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z506,Z3880,(R Z7290 u118 118),Z506⟩,⟨Z1337,(R (R Z5080 u22 22) u86 86),Z1337,Z1337⟩,⟨Z2345,(R Z5805 u38 38),Z2345,Z2345⟩,⟨Z3112,(R (R Z6564 u98 98) u118 118),Z3112,Z3112⟩⟩,⟨⟨Z686,(R (R Z4259 u22 22) u86 86),(R Z7591 u98 98),Z686⟩,⟨Z1512,(R (R Z5226 u38 38) u84 84),Z1512,Z1512⟩,⟨(R u113 Z2533 113),(R Z6023 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R Z6754 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3298 127),Z6817,(R u1 Z9 1)⟩,⟨(R u15 Z727 15),(R (R Z4298 u22 22) u86 86),(R (R Z7641 u28 28) u118 118),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5314 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2576 113),(R (R Z6062 u70 70) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z172,Z3557,(R (R Z6981 u28 28) u70 70),Z172⟩,⟨Z917,(R Z4751 u84 84),Z917,Z917⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R Z5395 u22 22) u86 86),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u63 Z2808 63),(R Z6228 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3760,Z7159,(R u1 Z415 1)⟩,⟨Z1262,(R (R Z4948 u22 22) u86 86),Z1262,Z1262⟩,⟨(R u108 Z2224 108),(R Z5738 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2998,(R Z6464 u28 28),Z2998,Z2998⟩⟩,⟨⟨(R Z586 u28 28),Z4036,Z7352,(R Z586 u28 28)⟩,⟨Z1389,(R Z5142 u96 96),Z1389,Z1389⟩,⟨(R u106 Z2385 106),Z5856,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3164 127),Z6628,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z6838,(R u65 Z29 65)⟩,⟨(R u79 Z749 79),Z4448,(R (R Z7676 u28 28) u118 118),(R u79 Z749 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5337 u22 22) u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2632 113),Z6106,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3616,Z7040,(R u1 Z201 1)⟩,⟨(R Z965 u84 84),(R (R (R Z4789 u22 22) u36 36) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2016,(R (R Z5533 u38 38) u96 96),Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6264,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,Z3813,Z7194,Z459⟩,⟨Z1297,(R Z5017 u36 36),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5760 u36 36) u38 38),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3025 63),Z6504,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z608,Z4136,(R (R Z7432 u28 28) u118 118),Z608⟩,⟨Z1454,(R Z5162 u38 38),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5930,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3201,Z6708,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,(R (R Z6891 u70 70) u98 98),(R u65 Z64 65)⟩,⟨(R u15 Z766 15),(R Z4574 u36 36),(R Z7703 u118 118),(R u15 Z766 15)⟩,⟨Z1808,(R (R Z5357 u22 22) u86 86),Z1808,Z1808⟩,⟨Z2684,Z6153,Z2684,Z2684⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3661,(R Z7095 u28 28),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1070 u86 86),(R Z4867 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,(R Z5611 u36 36),Z2083,Z2083⟩,⟨(R u49 Z2917 49),(R Z6312 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u106 Z492 106),Z3860,(R Z7238 u98 98),(R u106 Z492 106)⟩,⟨Z1325,Z5056,Z1325,Z1325⟩,⟨Z2318,(R Z5785 u36 36),Z2318,Z2318⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6539 u98 98),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4189 u22 22) u84 84) u86 86),(R (R Z7568 u28 28) u98 98),(R u79 Z657 79)⟩,⟨Z1494,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1494,Z1494⟩,⟨(R u49 Z2517 49),Z5987,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3242 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R Z6935 u70 70),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4636,(R (R Z7766 u98 98) u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),(R (R (R Z5376 u22 22) u36 36) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2717 49),(R Z6188 u28 28),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3706,Z7120,(R u79 Z344 79)⟩,⟨Z1171,(R Z4911 u36 36),Z1171,Z1171⟩,⟨(R u106 Z2169 106),Z5707,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2961,Z6420,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z524 15),Z3885,Z7299,(R u15 Z524 15)⟩,⟨Z1341,(R (R Z5085 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2352,(R Z5809 u38 38),Z2352,Z2352⟩,⟨(R u108 Z3116 108),Z6572,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z691,(R (R Z4264 u22 22) u86 86),(R Z7596 u98 98),Z691⟩,⟨(R Z1525 u22 22),(R (R Z5264 u84 84) u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2537 113),(R Z6030 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,(R Z6767 u28 28),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3319,(R Z6821 u28 28),(R u1 Z15 1)⟩,⟨(R u15 Z733 15),(R (R Z4308 u22 22) u86 86),(R (R Z7646 u28 28) u98 98),(R u15 Z733 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R (R Z5318 u22 22) u38 38) u86 86),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2596 49),(R Z6078 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z180,Z3575,(R Z6991 u70 70),Z180⟩,⟨Z925,(R Z4759 u38 38),Z925,Z925⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R Z5405 u22 22) u86 86),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u63 Z2820 63),Z6236,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3765,Z7173,(R u1 Z424 1)⟩,⟨Z1273,Z4971,Z1273,Z1273⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5747 u96 96),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3004,(R Z6482 u28 28),Z3004,Z3004⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4058 u22 22) u86 86),(R Z7368 u118 118),(R (R Z591 u28 28) u44 44)⟩,⟨Z1423,(R Z5147 u96 96),Z1423,Z1423⟩,⟨Z2389,Z5864,Z2389,Z2389⟩,⟨Z3177,(R Z6667 u118 118),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z35,Z3380,(R Z6845 u98 98),Z35⟩,⟨(R u79 Z753 79),(R Z4476 u36 36),(R Z7684 u28 28),(R u79 Z753 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5341 u22 22) u86 86) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2636 113),Z6120,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3632,Z7049,(R u1 Z213 1)⟩,⟨Z974,(R (R Z4797 u22 22) u86 86),Z974,Z974⟩,⟨(R Z2027 u104 104),(R Z5551 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2860,Z6284,Z2860,Z2860⟩⟩,⟨⟨Z471,Z3823,Z7216,Z471⟩,⟨Z1307,(R Z5024 u38 38),Z1307,Z1307⟩,⟨(R u108 Z2286 108),(R Z5765 u36 36),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3049 127),Z6520,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z612,(R Z4146 u96 96),Z7441,Z612⟩,⟨Z1470,Z5168,Z1470,Z1470⟩,⟨Z2454,(R Z5956 u70 70),Z2454,Z2454⟩,⟨Z3219,(R Z6713 u70 70),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,(R Z6901 u70 70),(R u1 Z89 1)⟩,⟨(R u79 Z786 79),(R Z4588 u36 36),Z7720,(R u79 Z786 79)⟩,⟨Z1814,(R (R Z5362 u22 22) u86 86),Z1814,Z1814⟩,⟨Z2694,(R Z6163 u118 118),Z2694,Z2694⟩⟩,⟨⟨(R u15 Z309 15),Z3668,(R Z7105 u118 118),(R u15 Z309 15)⟩,⟨Z1075,(R Z4872 u38 38),Z1075,Z1075⟩,⟨(R Z2104 u42 42),(R (R Z5653 u36 36) u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2929 49),Z6340,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u106 Z498 106),Z3864,Z7245,(R u106 Z498 106)⟩,⟨Z1329,(R Z5065 u84 84),Z1329,Z1329⟩,⟨Z2330,(R Z5790 u38 38),Z2330,Z2330⟩,⟨Z3101,(R Z6548 u98 98),Z3101,Z3101⟩⟩,⟨⟨Z669,(R (R Z4214 u36 36) u84 84),(R Z7578 u98 98),Z669⟩,⟨Z1499,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2525 113),(R Z5992 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z6737,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R Z6960 u70 70),(R u65 Z130 65)⟩,⟨Z879,Z4676,Z879,Z879⟩,⟨Z1899,(R (R (R Z5380 u22 22) u36 36) u86 86),Z1899,Z1899⟩,⟨(R u113 Z2739 113),(R Z6195 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u40 Z360 40),Z3724,(R Z7126 u118 118),(R u40 Z360 40)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4918,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5714 u36 36) u96 96),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z2978,Z6440,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z543 79),(R Z3938 u38 38),Z7331,(R u79 Z543 79)⟩,⟨(R Z1364 u28 28),(R Z5106 u38 38),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5813 u38 38),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3125 63),Z6588,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z707,(R (R (R Z4271 u22 22) u86 86) u96 96),(R Z7621 u118 118),Z707⟩,⟨Z1545,(R (R Z5273 u36 36) u84 84),Z1545,Z1545⟩,⟨(R u49 Z2542 49),(R Z6036 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),Z6780,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,(R Z6828 u28 28),(R u65 Z21 65)⟩,⟨(R u15 Z741 15),Z4368,(R (R Z7651 u28 28) u98 98),(R u15 Z741 15)⟩,⟨Z1659,(R (R Z5328 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2607 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3591,(R (R Z6998 u70 70) u98 98),(R Z190 u84 84)⟩,⟨Z937,(R (R Z4773 u84 84) u96 96),Z937,Z937⟩,⟨(R u40 Z1981 40),(R (R Z5412 u22 22) u86 86),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z2826 63),(R Z6248 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R Z7178 u98 98),(R u65 Z440 65)⟩,⟨Z1285,(R (R Z5003 u38 38) u96 96),Z1285,Z1285⟩,⟨(R u108 Z2274 108),(R Z5751 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u106 Z3008 106),(R (R Z6488 u28 28) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4088 u38 38),Z7412,(R u108 Z600 108)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5153 u36 36),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u106 Z2393 106),(R Z5879 u70 70),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3188,Z6691,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3415,Z6878,(R u1 Z39 1)⟩,⟨Z758,(R (R Z4520 u38 38) u96 96),(R Z7688 u98 98),Z758⟩,⟨Z1785,(R (R Z5346 u22 22) u86 86),Z1785,Z1785⟩,⟨Z2662,Z6127,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z238 65),Z3639,(R Z7066 u118 118),(R u65 Z238 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z4850 u38 38) u96 96),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u40 Z2039 40),(R Z5556 u38 38),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2871 40),Z6292,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z482 u42 42),Z3842,(R (R Z7228 u28 28) u98 98),(R Z482 u42 42)⟩,⟨Z1317,Z5043,Z1317,Z1317⟩,⟨Z2295,(R Z5775 u36 36),Z2295,Z2295⟩,⟨(R u127 Z3057 127),(R Z6526 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4168,(R (R Z7451 u98 98) u118 118),(R u15 Z632 15)⟩,⟨Z1480,Z5179,Z1480,Z1480⟩,⟨(R u108 Z2493 108),Z5968,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3226,(R Z6718 u70 70),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R Z6906 u70 70),(R u1 Z100 1)⟩,⟨(R u79 Z793 79),(R Z4605 u38 38),Z7729,(R u79 Z793 79)⟩,⟨(R u108 Z1853 108),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2698 u84 84),Z6168,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3691,(R Z7109 u28 28),(R u15 Z320 15)⟩,⟨Z1148,Z4877,Z1148,Z1148⟩,⟨(R u106 Z2110 106),(R Z5660 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2943 113),(R Z6404 u28 28),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z502,Z3874,(R Z7254 u98 98),Z502⟩,⟨Z1333,(R (R Z5076 u22 22) u86 86),Z1333,Z1333⟩,⟨Z2341,(R Z5794 u38 38),Z2341,Z2341⟩,⟨Z3108,(R Z6559 u98 98),Z3108,Z3108⟩⟩,⟨⟨Z678,(R Z4242 u84 84),Z7585,Z678⟩,⟨Z1504,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z6016,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),Z6747,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z149,Z3521,(R Z6970 u70 70),Z149⟩,⟨Z888,Z4708,Z888,Z888⟩,⟨Z1907,(R (R (R Z5385 u22 22) u38 38) u86 86),Z1907,Z1907⟩,⟨(R Z2750 u118 118),Z6204,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z374 u24 24),Z3739,(R Z7134 u98 98),(R Z374 u24 24)⟩,⟨Z1236,(R Z4929 u84 84),Z1236,Z1236⟩,⟨Z2203,(R (R Z5719 u38 38) u96 96),Z2203,Z2203⟩,⟨(R Z2988 u42 42),Z6448,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z3986 u22 22) u86 86),(R Z7335 u28 28),(R u79 Z551 79)⟩,⟨Z1371,(R Z5129 u38 38),Z1371,Z1371⟩,⟨Z2376,Z5824,Z2376,Z2376⟩,⟨(R u63 Z3138 63),Z6599,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z716,(R (R (R Z4278 u22 22) u38 38) u86 86),Z7631,Z716⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5280 u38 38) u84 84),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2546 49),(R Z6050 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),Z6785,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3293 127),(R Z6808 u98 98),(R u1 Z5 1)⟩,⟨(R Z722 u70 70),(R (R Z4292 u22 22) u86 86),(R Z7637 u28 28),(R Z722 u70 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5303 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6059 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3542,(R (R Z6978 u28 28) u70 70),(R Z165 u36 36)⟩,⟨(R (R Z913 u84 84) u86 86),Z4732,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1920,(R (R Z5391 u22 22) u86 86),Z1920,Z1920⟩,⟨(R (R Z2778 u22 22) u38 38),Z6224,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z408 1),Z3756,Z7144,(R u1 Z408 1)⟩,⟨Z1257,(R (R (R Z4943 u22 22) u38 38) u86 86),Z1257,Z1257⟩,⟨(R Z2214 u44 44),(R Z5726 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z2994 106),(R (R Z6456 u28 28) u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z565,Z4017,(R Z7343 u98 98),Z565⟩,⟨Z1382,(R (R Z5138 u36 36) u96 96),Z1382,Z1382⟩,⟨(R u106 Z2381 106),Z5833,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3154 127),Z6620,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,Z6835,(R u65 Z26 65)⟩,⟨(R u79 Z746 79),(R Z4432 u36 36),(R (R Z7665 u28 28) u118 118),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5334 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6100 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,(R (R Z7034 u70 70) u118 118),(R u1 Z195 1)⟩,⟨Z960,(R (R Z4785 u22 22) u86 86),Z960,Z960⟩,⟨Z1993,(R (R Z5417 u22 22) u86 86),Z1993,Z1993⟩,⟨(R u127 Z2841 127),(R Z6256 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3803,(R Z7190 u28 28),(R u65 Z450 65)⟩,⟨Z1294,(R Z5011 u96 96),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5757 u36 36) u38 38),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3018,(R Z6495 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z605,(R (R Z4126 u22 22) u86 86),(R (R Z7424 u28 28) u98 98),Z605⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5159 u38 38),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5910,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3197,(R Z6703 u118 118),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,(R Z6888 u70 70),(R u1 Z44 1)⟩,⟨(R u15 Z763 15),(R Z4558 u36 36),(R (R Z7695 u98 98) u118 118),(R u15 Z763 15)⟩,⟨Z1796,(R (R (R Z5353 u22 22) u36 36) u86 86),Z1796,Z1796⟩,⟨Z2678,Z6136,Z2678,Z2678⟩⟩,⟨⟨(R Z269 u38 38),Z3647,Z7074,(R Z269 u38 38)⟩,⟨Z1063,(R Z4863 u36 36),Z1063,Z1063⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5599 u38 38) u96 96),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6308,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z488,Z3854,(R Z7235 u28 28),Z488⟩,⟨Z1322,Z5052,Z1322,Z1322⟩,⟨Z2304,(R Z5782 u36 36),Z2304,Z2304⟩,⟨Z3073,(R Z6536 u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z647 79),Z4185,(R Z7466 u118 118),(R u79 Z647 79)⟩,⟨Z1491,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1491,Z1491⟩,⟨(R u49 Z2514 49),(R Z5984 u28 28),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3235 63),(R Z6725 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R (R Z6922 u70 70) u98 98),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4617 u38 38),(R (R Z7746 u98 98) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z6176,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3701,(R Z7117 u28 28),(R u79 Z340 79)⟩,⟨(R u88 Z1159 88),(R (R Z4905 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5701,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2955 113),(R Z6411 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,Z3881,(R Z7292 u118 118),Z512⟩,⟨Z1338,(R (R Z5082 u22 22) u86 86),Z1338,Z1338⟩,⟨Z2347,(R Z5806 u38 38),Z2347,Z2347⟩,⟨(R u108 Z3113 108),(R Z6566 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z688,(R (R Z4260 u22 22) u86 86),(R Z7593 u98 98),Z688⟩,⟨Z1513,(R Z5230 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2534 113),(R Z6024 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),Z6760,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3316 u96 96),(R Z6818 u28 28),(R u1 Z10 1)⟩,⟨(R u15 Z730 15),(R (R Z4300 u22 22) u86 86),(R Z7642 u28 28),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5315 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z6063 u70 70) u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩⟩,⟨⟨Z174,Z3560,(R (R Z6982 u70 70) u98 98),Z174⟩,⟨Z922,(R (R Z4752 u22 22) u86 86),Z922,Z922⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R Z5396 u22 22) u86 86),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u63 Z2811 63),Z6231,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3762,(R Z7170 u118 118),(R u1 Z420 1)⟩,⟨Z1264,(R (R Z4949 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2235,(R Z5739 u96 96),Z2235,Z2235⟩,⟨(R u106 Z3001 106),(R Z6472 u28 28),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4042,(R Z7354 u98 98),(R (R Z588 u28 28) u44 44)⟩,⟨Z1390,(R Z5144 u96 96),Z1390,Z1390⟩,⟨(R u106 Z2386 106),Z5857,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3165 127),Z6660,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,(R Z6840 u98 98),(R u65 Z30 65)⟩,⟨(R u79 Z750 79),Z4456,(R Z7677 u28 28),(R u79 Z750 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5338 u22 22) u86 86),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2633 113),Z6108,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3618,(R Z7041 u28 28),(R u1 Z206 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4790 u22 22) u38 38) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2019,(R Z5543 u36 36),Z2019,Z2019⟩,⟨(R u127 Z2850 127),Z6272,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z460,Z3816,Z7199,Z460⟩,⟨Z1298,(R Z5018 u36 36),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5762 u36 36),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3035 63),Z6511,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4140,(R Z7434 u98 98),(R u108 Z609 108)⟩,⟨Z1455,(R Z5163 u38 38),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5938,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3210,(R Z6710 u118 118),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,(R Z6893 u70 70),(R u65 Z69 65)⟩,⟨(R u15 Z767 15),(R Z4576 u36 36),Z7704,(R u15 Z767 15)⟩,⟨Z1809,(R (R Z5359 u22 22) u86 86),Z1809,Z1809⟩,⟨Z2685,Z6156,Z2685,Z2685⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3663,Z7096,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1071 u86 86),(R Z4868 u38 38),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2095,(R Z5613 u36 36),Z2095,Z2095⟩,⟨(R u49 Z2920 49),Z6316,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z495 106),Z3861,Z7239,(R u106 Z495 106)⟩,⟨Z1326,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1326,Z1326⟩,⟨Z2319,(R Z5786 u36 36),Z2319,Z2319⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6540 u98 98),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z7575 u28 28),(R u79 Z658 79)⟩,⟨Z1495,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1495,Z1495⟩,⟨(R u49 Z2518 49),Z5988,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R Z6730 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R (R Z6936 u70 70) u98 98),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4637,(R Z7767 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),(R (R (R Z5377 u22 22) u36 36) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),Z6190,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3716,Z7122,(R u79 Z346 79)⟩,⟨Z1181,(R Z4912 u38 38),Z1181,Z1181⟩,⟨(R u106 Z2172 106),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2965,Z6428,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z525 15),Z3886,Z7304,(R u15 Z525 15)⟩,⟨Z1355,(R (R Z5086 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2358,(R Z5810 u38 38),Z2358,Z2358⟩,⟨(R u108 Z3117 108),Z6579,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z694,(R (R Z4266 u22 22) u86 86),(R Z7603 u118 118),Z694⟩,⟨Z1532,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1532,Z1532⟩,⟨(R u113 Z2538 113),(R Z6032 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),Z6768,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,(R Z6825 u28 28),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),(R (R Z4310 u22 22) u86 86),(R (R Z7648 u28 28) u98 98),(R u15 Z735 15)⟩,⟨(R Z1629 u28 28),(R (R Z5323 u22 22) u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2597 49),(R Z6080 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z182,Z3578,(R (R Z6993 u70 70) u98 98),Z182⟩,⟨Z926,Z4764,Z926,Z926⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R Z5407 u22 22) u86 86),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u63 Z2821 63),Z6242,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3767,Z7175,(R u1 Z426 1)⟩,⟨Z1274,(R Z4991 u96 96),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5748 u96 96),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u106 Z3005 106),(R Z6484 u28 28),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z593,(R (R Z4060 u22 22) u86 86),Z7392,Z593⟩,⟨Z1424,(R (R Z5148 u36 36) u38 38),Z1424,Z1424⟩,⟨Z2390,Z5865,Z2390,Z2390⟩,⟨Z3182,(R Z6668 u118 118),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3397,(R (R Z6846 u98 98) u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z754 79),Z4500,(R (R Z7685 u28 28) u118 118),(R u79 Z754 79)⟩,⟨Z1765,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1765,Z1765⟩,⟨Z2645,(R Z6124 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3633,Z7052,(R u65 Z232 65)⟩,⟨Z980,(R (R Z4798 u22 22) u86 86),Z980,Z980⟩,⟨(R Z2028 u104 104),(R Z5553 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u40 Z2862 40),(R Z6286 u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z473,Z3828,(R Z7217 u98 98),Z473⟩,⟨Z1308,(R Z5025 u38 38),Z1308,Z1308⟩,⟨(R u108 Z2287 108),(R Z5766 u36 36),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3050 127),Z6521,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,(R Z4152 u36 36),(R Z7442 u118 118),Z618⟩,⟨Z1471,Z5170,Z1471,Z1471⟩,⟨(R u40 Z2469 40),Z5960,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3222,(R Z6714 u70 70),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,(R Z6902 u70 70),(R u1 Z90 1)⟩,⟨(R u79 Z788 79),(R Z4592 u38 38),(R Z7721 u118 118),(R u79 Z788 79)⟩,⟨Z1815,(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),Z1815,Z1815⟩,⟨(R Z2695 u84 84),(R Z6164 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z315 15),Z3686,Z7106,(R u15 Z315 15)⟩,⟨Z1129,(R Z4873 u38 38),Z1129,Z1129⟩,⟨(R Z2105 u42 42),(R (R Z5654 u38 38) u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2930 49),(R Z6344 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z499,Z3866,(R Z7246 u118 118),Z499⟩,⟨Z1330,(R Z5069 u84 84),Z1330,Z1330⟩,⟨Z2331,(R Z5791 u38 38),Z2331,Z2331⟩,⟨(R u108 Z3105 108),(R Z6555 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z671,(R (R Z4218 u38 38) u84 84),Z7579,Z671⟩,⟨Z1500,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2526 113),Z5996,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),Z6744,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z139,Z3510,(R (R Z6961 u70 70) u98 98),Z139⟩,⟨(R Z885 u22 22),Z4680,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1900,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1900,Z1900⟩,⟨(R u113 Z2743 113),(R Z6196 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z364,Z3733,Z7127,Z364⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4920,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2181 106),(R (R Z5715 u36 36) u96 96),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2980,(R Z6441 u118 118),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z544 79),Z3958,(R Z7332 u28 28),(R u79 Z544 79)⟩,⟨(R Z1366 u28 28),Z5114,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5814 u38 38),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3126 63),Z6592,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z709,(R (R (R Z4274 u22 22) u36 36) u86 86),Z7627,Z709⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5276 u36 36) u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2543 49),(R Z6038 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),(R Z6781 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R Z6829 u98 98),(R u65 Z22 65)⟩,⟨(R u79 Z742 79),(R Z4388 u38 38),(R Z7652 u28 28),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5329 u22 22) u86 86) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3593,(R (R (R Z6999 u70 70) u98 98) u118 118),(R Z191 u84 84)⟩,⟨Z938,(R (R Z4774 u36 36) u84 84),Z938,Z938⟩,⟨(R u40 Z1983 40),(R (R Z5413 u22 22) u86 86),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2829,Z6250,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z441 65),Z3794,Z7184,(R u65 Z441 65)⟩,⟨Z1286,(R Z5004 u96 96),Z1286,Z1286⟩,⟨(R u108 Z2275 108),(R Z5752 u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3009,(R Z6491 u28 28),Z3009,Z3009⟩⟩,⟨⟨(R u108 Z601 108),Z4090,(R Z7413 u98 98),(R u108 Z601 108)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5154 u36 36),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2394,Z5882,Z2394,Z2394⟩,⟨Z3190,Z6692,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,(R Z6881 u118 118),(R u1 Z40 1)⟩,⟨(R u15 Z759 15),(R Z4522 u96 96),(R Z7689 u98 98),(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),(R (R Z5348 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2665,Z6128,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),Z3641,Z7067,(R u65 Z239 65)⟩,⟨Z1023,(R Z4855 u96 96),Z1023,Z1023⟩,⟨(R u40 Z2040 40),(R Z5558 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u40 Z2873 40),Z6300,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R Z483 u42 42),Z3843,(R Z7229 u28 28),(R Z483 u42 42)⟩,⟨Z1318,Z5044,Z1318,Z1318⟩,⟨Z2300,(R Z5776 u36 36),Z2300,Z2300⟩,⟨(R u127 Z3062 127),(R Z6527 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4172,(R Z7452 u98 98),(R u15 Z633 15)⟩,⟨Z1481,Z5188,Z1481,Z1481⟩,⟨(R Z2504 u104 104),Z5972,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R Z3227 u118 118),(R (R Z6719 u28 28) u70 70),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3463,(R (R Z6907 u70 70) u98 98),(R u1 Z101 1)⟩,⟨(R Z810 u96 96),(R Z4606 u38 38),(R Z7730 u118 118),(R Z810 u96 96)⟩,⟨Z1854,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1854,Z1854⟩,⟨(R Z2699 u84 84),Z6170,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z328 79),Z3692,(R Z7110 u28 28),(R u79 Z328 79)⟩,⟨(R Z1153 u24 24),Z4890,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2115 106),(R Z5661 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2946 113),Z6405,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3875,(R (R Z7255 u98 98) u118 118),(R u106 Z503 106)⟩,⟨Z1334,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1334,Z1334⟩,⟨Z2342,(R Z5802 u38 38),Z2342,Z2342⟩,⟨(R u108 Z3109 108),(R Z6560 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z682,(R (R Z4254 u22 22) u86 86),(R Z7586 u118 118),Z682⟩,⟨Z1506,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2530 113),Z6018,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),Z6749,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z155,Z3524,(R (R Z6971 u28 28) u70 70),Z155⟩,⟨(R Z889 u22 22),Z4712,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1911,(R (R (R Z5386 u22 22) u38 38) u86 86),Z1911,Z1911⟩,⟨(R Z2774 u38 38),Z6211,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u88 Z385 88),Z3741,(R (R Z7135 u98 98) u118 118),(R u88 Z385 88)⟩,⟨Z1241,(R (R Z4938 u22 22) u86 86),Z1241,Z1241⟩,⟨Z2204,(R (R Z5721 u38 38) u96 96),Z2204,Z2204⟩,⟨(R Z2989 u42 42),(R Z6452 u28 28),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z3987 u22 22) u86 86),(R Z7339 u28 28),(R u79 Z555 79)⟩,⟨Z1375,Z5134,Z1375,Z1375⟩,⟨Z2377,Z5825,Z2377,Z2377⟩,⟨(R u63 Z3140 63),Z6600,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z718 u70 70),(R (R (R Z4279 u22 22) u38 38) u86 86),(R Z7632 u118 118),(R Z718 u70 70)⟩,⟨(R Z1551 u86 86),(R (R Z5281 u38 38) u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2547 49),(R Z6052 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),Z6790,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3295 127),Z6812,(R u1 Z6 1)⟩,⟨(R Z723 u70 70),(R (R Z4294 u22 22) u86 86),(R Z7639 u28 28),(R Z723 u70 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5309 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6060 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3543,(R (R Z6979 u28 28) u70 70),(R Z166 u36 36)⟩,⟨(R Z914 u84 84),(R Z4740 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1922,(R (R Z5393 u22 22) u86 86),Z1922,Z1922⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6226 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3758,Z7148,(R u1 Z411 1)⟩,⟨Z1259,(R (R Z4944 u22 22) u86 86),Z1259,Z1259⟩,⟨(R u108 Z2217 108),(R Z5730 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2995,(R Z6460 u28 28),Z2995,Z2995⟩⟩,⟨⟨Z567,Z4026,Z7350,Z567⟩,⟨Z1387,(R (R Z5139 u38 38) u96 96),Z1387,Z1387⟩,⟨Z2382,Z5853,Z2382,Z2382⟩,⟨(R u127 Z3162 127),(R Z6623 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,Z6836,(R u65 Z27 65)⟩,⟨(R u79 Z747 79),(R Z4436 u38 38),(R Z7666 u28 28),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5335 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6103,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3614,(R Z7035 u70 70),(R u1 Z199 1)⟩,⟨Z961,(R (R Z4787 u22 22) u86 86),Z961,Z961⟩,⟨Z2003,(R Z5523 u38 38),Z2003,Z2003⟩,⟨(R u127 Z2846 127),Z6260,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3810,Z7191,(R u65 Z452 65)⟩,⟨Z1295,(R (R Z5012 u36 36) u38 38),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5758 u36 36) u38 38),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3023 63),(R Z6496 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4128 u22 22) u86 86),(R Z7426 u28 28),(R u108 Z606 108)⟩,⟨Z1447,(R Z5160 u38 38),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5918,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3198,(R Z6704 u118 118),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,(R (R Z6889 u28 28) u70 70),(R u1 Z45 1)⟩,⟨(R u15 Z764 15),(R Z4568 u36 36),(R Z7696 u98 98),(R u15 Z764 15)⟩,⟨Z1797,(R (R (R Z5354 u22 22) u38 38) u86 86),Z1797,Z1797⟩,⟨Z2679,Z6140,Z2679,Z2679⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3649,(R Z7080 u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨Z1064,(R Z4864 u36 36),Z1064,Z1064⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z5608 u36 36) u38 38),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z2912,(R Z6310 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z489 106),Z3858,(R (R Z7236 u28 28) u118 118),(R u106 Z489 106)⟩,⟨Z1323,Z5053,Z1323,Z1323⟩,⟨Z2313,(R Z5783 u36 36),Z2313,Z2313⟩,⟨Z3082,(R Z6537 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z648 79),Z4186,Z7467,(R u79 Z648 79)⟩,⟨Z1492,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1492,Z1492⟩,⟨(R u49 Z2515 49),Z5985,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3237 63),(R Z6727 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R Z6929 u70 70),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4620 u38 38),(R Z7763 u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1886,(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),Z1886,Z1886⟩,⟨(R u49 Z2707 49),Z6184,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3703,(R Z7118 u98 98),(R u79 Z341 79)⟩,⟨(R u88 Z1161 88),Z4909,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5704,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2956 113),(R Z6412 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3882,(R Z7295 u28 28),(R u15 Z518 15)⟩,⟨Z1339,(R (R Z5083 u22 22) u86 86),Z1339,Z1339⟩,⟨Z2348,(R Z5807 u38 38),Z2348,Z2348⟩,⟨(R u108 Z3114 108),(R Z6567 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z689,(R (R Z4262 u22 22) u86 86),(R Z7594 u98 98),Z689⟩,⟨Z1516,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6027,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),(R Z6762 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,(R (R Z6819 u28 28) u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z731 15),(R (R Z4302 u22 22) u86 86),(R (R Z7643 u28 28) u98 98),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R (R Z6064 u70 70) u98 98),Z2594,Z2594⟩⟩,⟨⟨Z176,Z3561,(R Z6989 u70 70),Z176⟩,⟨Z923,(R Z4757 u96 96),Z923,Z923⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R Z5403 u22 22) u86 86),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u63 Z2814 63),Z6232,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3763,Z7171,(R u1 Z421 1)⟩,⟨Z1265,(R (R Z4950 u22 22) u86 86),Z1265,Z1265⟩,⟨Z2241,(R Z5742 u96 96),Z2241,Z2241⟩,⟨Z3002,(R Z6480 u28 28),Z3002,Z3002⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4048,(R (R Z7360 u98 98) u118 118),(R (R Z589 u28 28) u44 44)⟩,⟨Z1392,(R Z5145 u96 96),Z1392,Z1392⟩,⟨(R u106 Z2387 106),Z5858,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3166 127),Z6663,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,(R Z6842 u98 98),(R u65 Z32 65)⟩,⟨(R u79 Z751 79),Z4468,(R Z7682 u28 28),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5339 u22 22) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),Z6110,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3619,Z7042,(R u1 Z207 1)⟩,⟨(R Z967 u84 84),(R (R Z4795 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2024 u104 104),(R Z5547 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),Z6278,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z465,Z3817,Z7201,Z465⟩,⟨Z1305,(R Z5021 u38 38),Z1305,Z1305⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5763 u36 36),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3036 63),Z6512,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4142,Z7436,(R u108 Z610 108)⟩,⟨Z1464,(R Z5164 u38 38),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5942,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3213,(R Z6711 u118 118),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3451,(R (R Z6899 u70 70) u118 118),(R (R Z87 u70 70) u98 98)⟩,⟨(R u15 Z768 15),(R Z4578 u36 36),Z7709,(R u15 Z768 15)⟩,⟨Z1812,(R (R Z5360 u22 22) u86 86),Z1812,Z1812⟩,⟨Z2687,Z6160,Z2687,Z2687⟩⟩,⟨⟨Z300,Z3665,(R Z7097 u98 98),Z300⟩,⟨(R Z1072 u86 86),(R Z4870 u38 38),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2096,(R Z5614 u36 36),Z2096,Z2096⟩,⟨(R u49 Z2921 49),Z6328,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z496,Z3862,Z7240,Z496⟩,⟨Z1327,(R (R Z5063 u36 36) u84 84),Z1327,Z1327⟩,⟨Z2326,(R Z5787 u36 36),Z2326,Z2326⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6546 u98 98),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4191 u22 22) u84 84) u86 86),(R (R Z7576 u28 28) u118 118),(R u79 Z659 79)⟩,⟨Z1496,(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),Z1496,Z1496⟩,⟨(R u49 Z2520 49),(R Z5990 u98 98),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3248 127),Z6731,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R Z6938 u70 70),(R u65 Z128 65)⟩,⟨Z864,Z4642,(R (R Z7768 u98 98) u118 118),Z864⟩,⟨(R Z1894 u38 38),(R (R (R Z5378 u22 22) u36 36) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2724,Z6192,Z2724,Z2724⟩⟩,⟨⟨Z353,Z3719,Z7124,Z353⟩,⟨(R u88 Z1218 88),Z4916,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5709 u36 36) u96 96),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2966,Z6436,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z531 15),Z3902,Z7321,(R u15 Z531 15)⟩,⟨Z1356,(R (R Z5087 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2364,(R Z5811 u38 38),Z2364,Z2364⟩,⟨Z3119,Z6580,Z3119,Z3119⟩⟩,⟨⟨Z695,(R (R (R Z4269 u22 22) u86 86) u96 96),Z7611,Z695⟩,⟨Z1533,(R (R Z5269 u36 36) u84 84),Z1533,Z1533⟩,⟨(R u113 Z2540 113),(R Z6034 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),Z6775,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3324,(R Z6826 u28 28),(R u65 Z19 65)⟩,⟨(R u15 Z736 15),(R (R Z4312 u22 22) u86 86),(R (R Z7649 u28 28) u98 98),(R u15 Z736 15)⟩,⟨(R Z1630 u24 24),(R (R Z5326 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),(R Z6088 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z185,Z3579,(R (R Z6995 u70 70) u98 98),Z185⟩,⟨Z934,Z4766,Z934,Z934⟩,⟨Z1977,(R (R Z5409 u22 22) u86 86),Z1977,Z1977⟩,⟨(R u63 Z2823 63),Z6244,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R Z7176 u28 28),(R u65 Z434 65)⟩,⟨Z1282,Z5001,Z1282,Z1282⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5749 u96 96),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3006,(R (R Z6485 u28 28) u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u108 Z595 108),(R Z4082 u36 36),(R Z7395 u118 118),(R u108 Z595 108)⟩,⟨Z1430,(R Z5149 u36 36),Z1430,Z1430⟩,⟨(R u106 Z2391 106),Z5870,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3184,Z6671,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R Z6847 u98 98),(R u1 Z37 1)⟩,⟨(R u79 Z755 79),Z4510,(R Z7686 u28 28),(R u79 Z755 79)⟩,⟨Z1782,(R (R (R Z5343 u22 22) u38 38) u86 86),Z1782,Z1782⟩,⟨Z2647,Z6125,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R Z7056 u28 28),(R u65 Z233 65)⟩,⟨Z986,Z4822,Z986,Z986⟩,⟨Z2029,(R Z5554 u38 38),Z2029,Z2029⟩,⟨(R u40 Z2865 40),(R Z6288 u118 118),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z476,Z3830,Z7226,Z476⟩,⟨Z1315,(R Z5026 u38 38),Z1315,Z1315⟩,⟨(R u108 Z2288 108),(R Z5767 u36 36),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3051 127),Z6524,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4156 u38 38),Z7443,(R u15 Z621 15)⟩,⟨Z1478,Z5171,Z1478,Z1478⟩,⟨(R Z2477 u44 44),Z5963,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3224 u118 118),(R Z6715 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R Z6904 u70 70),(R u1 Z91 1)⟩,⟨(R u79 Z789 79),(R Z4600 u38 38),Z7727,(R u79 Z789 79)⟩,⟨Z1817,(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96),Z1817,Z1817⟩,⟨(R Z2696 u84 84),Z6165,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u15 Z317 15),Z3689,(R Z7107 u28 28),(R u15 Z317 15)⟩,⟨Z1141,(R Z4874 u38 38),Z1141,Z1141⟩,⟨(R Z2107 u42 42),(R Z5655 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2932 49),Z6346,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z500 106),Z3868,Z7247,(R u106 Z500 106)⟩,⟨Z1331,(R (R Z5073 u22 22) u86 86),Z1331,Z1331⟩,⟨Z2338,(R Z5792 u38 38),Z2338,Z2338⟩,⟨Z3106,(R Z6556 u98 98),Z3106,Z3106⟩⟩,⟨⟨Z676,(R Z4222 u84 84),Z7582,Z676⟩,⟨Z1501,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1501,Z1501⟩,⟨(R u113 Z2527 113),Z6000,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),Z6745,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z141,Z3512,(R Z6968 u70 70),Z141⟩,⟨(R Z886 u22 22),Z4692,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1901,(R (R (R Z5382 u22 22) u38 38) u86 86),Z1901,Z1901⟩,⟨(R u113 Z2744 113),Z6200,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3735,(R Z7129 u98 98),(R u40 Z366 40)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z4921 u22 22) u84 84) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z5716 u36 36) u96 96),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z2986 u42 42),(R Z6444 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z545 79),Z3980,(R (R Z7333 u28 28) u98 98),(R u79 Z545 79)⟩,⟨Z1369,(R Z5117 u36 36),Z1369,Z1369⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5815 u38 38),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3127 63),(R Z6595 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z710,(R (R (R Z4276 u22 22) u36 36) u86 86),(R Z7628 u118 118),Z710⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5277 u38 38) u84 84),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2544 49),(R Z6040 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),Z6782,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z6830,(R u65 Z23 65)⟩,⟨(R u79 Z743 79),Z4389,(R Z7657 u28 28),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5330 u22 22) u36 36) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3595,(R (R Z7000 u70 70) u98 98),(R Z192 u84 84)⟩,⟨Z940,(R (R Z4775 u38 38) u84 84),Z940,Z940⟩,⟨(R u40 Z1984 40),(R (R Z5414 u22 22) u86 86),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z2834 127),Z6252,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R Z7186 u118 118),(R u65 Z446 65)⟩,⟨Z1287,(R Z5007 u96 96),Z1287,Z1287⟩,⟨(R u108 Z2276 108),(R (R Z5753 u36 36) u38 38),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u106 Z3010 106),(R Z6492 u28 28),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z602,Z4108,Z7415,Z602⟩,⟨(R Z1443 u96 96),(R Z5155 u36 36),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2398,Z5886,Z2398,Z2398⟩,⟨Z3194,(R Z6695 u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,Z6882,(R u1 Z41 1)⟩,⟨(R u15 Z760 15),(R Z4550 u96 96),(R Z7691 u98 98),(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),(R (R Z5349 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6130 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z244 u70 70),Z3642,(R Z7070 u28 28),(R Z244 u70 70)⟩,⟨Z1038,(R Z4857 u96 96),Z1038,Z1038⟩,⟨(R u40 Z2050 40),Z5560,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z2881 u24 24),(R Z6301 u28 28),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z484 u42 42),Z3845,(R Z7230 u28 28),(R Z484 u42 42)⟩,⟨Z1319,Z5047,Z1319,Z1319⟩,⟨Z2301,(R Z5778 u36 36),Z2301,Z2301⟩,⟨(R u127 Z3063 127),(R Z6528 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4173,Z7462,(R u15 Z634 15)⟩,⟨Z1482,Z5189,Z1482,Z1482⟩,⟨(R u49 Z2509 49),Z5980,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3228 u118 118),(R Z6720 u70 70),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3465,(R Z6914 u70 70),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4607 u38 38),Z7731,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z1864 108),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2700,Z6172,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z331 79),Z3694,(R Z7114 u28 28),(R u79 Z331 79)⟩,⟨(R Z1154 u24 24),Z4891,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2116 106),(R Z5671 u36 36),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2947 113),Z6407,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3878,(R Z7256 u98 98),(R u106 Z504 106)⟩,⟨Z1335,(R (R (R Z5078 u22 22) u36 36) u86 86),Z1335,Z1335⟩,⟨Z2343,(R Z5803 u38 38),Z2343,Z2343⟩,⟨Z3110,(R (R Z6562 u98 98) u118 118),Z3110,Z3110⟩⟩,⟨⟨Z683,(R (R Z4255 u22 22) u86 86),Z7587,Z683⟩,⟨Z1507,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2531 113),Z6019,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),(R Z6752 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z158,Z3525,(R (R (R Z6972 u28 28) u70 70) u98 98),Z158⟩,⟨Z910,Z4716,Z910,Z910⟩,⟨Z1912,(R (R (R Z5387 u22 22) u38 38) u86 86),Z1912,Z1912⟩,⟨(R Z2775 u22 22),Z6212,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u88 Z396 88),Z3745,(R Z7136 u98 98),(R u88 Z396 88)⟩,⟨Z1242,(R (R Z4940 u22 22) u86 86),Z1242,Z1242⟩,⟨(R Z2210 u44 44),(R (R Z5722 u38 38) u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2990 u42 42),(R (R Z6453 u28 28) u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z3998,(R Z7340 u28 28),(R u79 Z556 79)⟩,⟨Z1376,Z5135,Z1376,Z1376⟩,⟨Z2378,Z5826,Z2378,Z2378⟩,⟨(R u127 Z3151 127),Z6608,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z4280 u22 22) u38 38) u86 86),(R (R Z7633 u28 28) u98 98),(R Z719 u70 70)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5282 u38 38) u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2548 49),(R (R Z6054 u28 28) u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3274 63),Z6792,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37334 ok37334)
