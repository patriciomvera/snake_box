import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s17460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 122605479125012) (lf 57349) (lf 57349)) (node (lf 1974447) (lf 93465736462348) (lf 1974447) (lf 1974447)) (lf 942183) (lf 3342667)) (node (node (lf 13624369291) (lf 1004410478975811604) (lf 13624369291) (lf 13624369291)) (node (lf 9076653868811560468630) (lf 6789203541226405904404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1126030764498567338) (lf 10940022812)) (node (node (lf 5838659603) (lf 1004406083345154104) (lf 5838659603) (lf 5838659603)) (node (lf 15369609413) (lf 1044936275599491108) (lf 15369609413) (lf 15369609413)) (lf 13872528070710259515448) (lf 138548935098396)) (node (node (lf 8191210140627507527822) (lf 666607517815701512) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16107798672) (lf 7231970454783723536440) (lf 16107798672) (lf 16107798672)) (lf 3293443) (lf 138550948364346))) (node (node (node (lf 7158066364012550996100) (lf 1004413776705437704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 101162317971468) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8929278100447367282850) (lf 3391835)) (node (node (lf 13892722831) (lf 122607492284452) (lf 13892722831) (lf 13892722831)) (node (lf 138001394393259) (lf 846758101054357524) (lf 138001394393259) (lf 138001394393259)) (lf 16040714415) (lf 981896874993221667)) (node (node (lf 1515681) (lf 1004418178778546244) (lf 1515681) (lf 1515681)) (node (lf 57729259970569) (lf 108858899480612) (lf 57729259970569) (lf 57729259970569)) (lf 70926889558109) (lf 85769960816668)) (node (node (lf 1368103) (lf 765686710691774472) (lf 1368103) (lf 1368103)) (node (lf 2007237) (lf 1044938474623041596) (lf 2007237) (lf 2007237)) (lf 3293461) (lf 131955220676686))) (node (node (node (lf 2617319431) (lf 122607492284428) (lf 2617319431) (lf 2617319431)) (node (lf 64325524332597) (lf 945866977925742604) (lf 64325524332597) (lf 64325524332597)) (lf 7449944167) (lf 3178857)) (node (node (lf 1187977) (lf 14966030372) (lf 1187977) (lf 1187977)) (node (lf 4094074909) (lf 801731996492808228) (lf 4094074909) (lf 4094074909)) (lf 16443662547) (lf 9664659472)) (node (node (lf 8043618171440365453450) (lf 111063493083210) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8634058123378647646346) (lf 134148204101668) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 974959) (lf 1080959575597514798)) (node (node (lf 3959808043) (lf 882786895388639244) (lf 3959808043) (lf 3959808043)) (node (lf 1126021967331868826) (lf 1044943972449714246) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260711) (lf 112156629106760))) (node (node (node (lf 1188959098322862084) (lf 127550328659980) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 846777897163571348) (lf 765693303332306964) (lf 846777897163571348) (lf 846777897163571348)) (lf 66528037642313) (lf 3252619)) (node (node (lf 1220629) (lf 122606687322150) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 1044928579017981988) (lf 1564855) (lf 1564855)) (lf 16443662517) (lf 8043591149838238384156)) (node (node (lf 221199) (lf 134148204101727) (lf 221199) (lf 221199)) (node (lf 1695823) (lf 93465736871978) (lf 1695823) (lf 1695823)) (lf 9445859000902036996286) (lf 8855364995867386429492)) (node (node (lf 7315365925) (lf 6174310412) (lf 7315365925) (lf 7315365925)) (lf 794719) (lf 3350935) (lf 981896875395989580)))) (node (node (node (node (lf 286739) (lf 122609103093823) (lf 286739) (lf 286739)) (node (lf 32439284441139) (lf 882803388063301644) (lf 32439284441139) (lf 32439284441139)) (lf 942115) (lf 3457359)) (node (node (lf 42333143965709) (lf 105013293318164) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639157) (lf 8560090972305744085012) (lf 12416639157) (lf 12416639157)) (lf 7584194637) (lf 1080962877555081268)) (node (node (lf 1499287) (lf 122607895281720) (lf 1499287) (lf 1499287)) (node (lf 47834058006599) (lf 909830483788398628) (lf 47834058006599) (lf 47834058006599)) (lf 8389615675) (lf 85769960620060)) (node (node (lf 6509830161) (lf 801715503818375176) (lf 6509830161) (lf 6509830161)) (node (lf 12470404365078690807826) (lf 9002857885863061717048) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3178761) (lf 14630469704))) (node (node (node (lf 4630585349) (lf 1099000913752653832) (lf 4630585349) (lf 4630585349)) (node (lf 33538930286643) (lf 103360267517964) (lf 33538930286643) (lf 33538930286643)) (lf 7047258181) (lf 3375457)) (node (node (lf 13892706439) (lf 122608163455012) (lf 13892706439) (lf 13892706439)) (node (lf 7010609527555859234970) (lf 882786898073387028) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1657395039200723052) (lf 85771570872336)) (node (node (lf 3959660571) (lf 107759388057668) (lf 3959660571) (lf 3959660571)) (node (lf 99739700883462732043010058) (lf 1044946171204288548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 114852675792889672658288700) (lf 98967723868206)) (node (node (lf 15503581351) (lf 846751503984590856) (lf 15503581351) (lf 15503581351)) (node (lf 134154513055892) (lf 1098981670956924988) (lf 134154513055892) (lf 134154513055892)) (lf 3359007) (lf 16107044950))) (node (node (node (lf 4765048839) (lf 107758515421196) (lf 4765048839) (lf 4765048839)) (node (lf 33538661720085) (lf 1098989367538040844) (lf 33538661720085) (lf 33538661720085)) (lf 6912794663) (lf 3178861)) (node (node (lf 5570207763) (lf 7248535588) (lf 5570207763) (lf 5570207763)) (node (lf 139100906021045) (lf 91265639432228) (lf 139100906021045) (lf 139100906021045)) (lf 16846315731) (lf 918813495263854608)) (node (node (lf 51129237020685) (lf 115461539594322) (lf 51129237020685) (lf 51129237020685)) (node (lf 59928551710789) (lf 945847188461338662) (lf 59928551710789) (lf 59928551710789)) (lf 2105583) (lf 12080185396)) (node (node (lf 837765199679471754) (lf 1044916484389896204) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53332555816989) (lf 1044946171472969802) (lf 53332555816989) (lf 53332555816989)) (lf 3359023) (lf 119852807929928))) (node (node (node (lf 1188989885118226436) (lf 7248535564) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1499191) (lf 882786895388770324) (lf 1499191) (lf 1499191)) (lf 131957033582820) (lf 3219847)) (node (node (lf 10182836931262867980292) (lf 1004403883382341674) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 614467) (lf 846774590507466788) (lf 614467) (lf 614467)) (lf 1135041812513980596) (lf 819740898920677404)) (node (node (lf 1319063) (lf 765686706262343688) (lf 1319063) (lf 1319063)) (node (lf 13893198023) (lf 6936804531906789441586) (lf 13893198023) (lf 13893198023)) (lf 8658034801) (lf 112162400469046)) (node (node (lf 1433647) (lf 765703198936973324) (lf 1433647) (lf 1433647)) (lf 1827035) (lf 3227973) (lf 112158239883340)))) (node (node (node (node (lf 1204357) (lf 105012487553032) (lf 1204357) (lf 1204357)) (node (lf 92487031319405306755432466) (lf 1098976173398310924) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1990885) (lf 3227987)) (node (node (lf 1171471) (lf 81371108990996) (lf 1171471) (lf 1171471)) (node (lf 33539064487979) (lf 828743701471100948) (lf 33539064487979) (lf 33539064487979)) (lf 7584210991) (lf 13691543628)) (node (node (lf 1237141) (lf 1099000916973879352) (lf 1237141) (lf 1237141)) (node (lf 126457663250626) (lf 103361341259812) (lf 126457663250626) (lf 126457663250626)) (lf 16980598971) (lf 918820092333621276)) (node (node (lf 303139) (lf 909801896485879816) (lf 303139) (lf 303139)) (node (lf 14698569875) (lf 945857082992246840) (lf 14698569875) (lf 14698569875)) (lf 3326217) (lf 16912449608))) (node (node (node (lf 2483200005) (lf 12818087948) (lf 2483200005) (lf 2483200005)) (node (lf 33538661834789) (lf 891820483057057804) (lf 33538661834789) (lf 33538661834789)) (lf 7315693605) (lf 3490145)) (node (node (lf 9346855575561) (lf 108864469516324) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227823600260169882) (lf 909808495837659156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1974505) (lf 100065222246416)) (node (node (lf 10537361547) (lf 1004418178912763974) (lf 10537361547) (lf 10537361547)) (node (lf 129206509478091) (lf 1044950569250865188) (lf 129206509478091) (lf 129206509478091)) (lf 140754468946164) (lf 11677532206)) (node (node (lf 1368201) (lf 74774039199752) (lf 1368201) (lf 1368201)) (node (lf 1794139) (lf 9002920942854914785348) (lf 1794139) (lf 1794139)) (lf 3178789) (lf 14630715482))) (node (node (node (lf 11208351879) (lf 111063492804620) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447603) (lf 1098993765584617484) (lf 103916265447603) (lf 103916265447603)) (lf 15638257831) (lf 3457393)) (node (node (lf 5570453523) (lf 134155384815652) (lf 5570453523) (lf 5570453523)) (node (lf 138551150198964) (lf 801734195516096548) (lf 138551150198964) (lf 138551150198964)) (lf 68727597867123) (lf 1134986279256850448)) (node (node (lf 85837127663781805736280076) (lf 12818677852) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59928551710733) (lf 9002812842170206535722) (lf 59928551710733) (lf 59928551710733)) (lf 2056431) (lf 119858847760436)) (node (node (lf 8633913991695749628042) (lf 93461307228172) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725987057741) (lf 1044950569519480914) (lf 68725987057741) (lf 68725987057741)) (lf 3162419) (lf 131948912312392))) (node (node (node (lf 1138699) (lf 134155384815628) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 81370034765844) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449960523) (lf 3383707)) (node (node (lf 10537312403) (lf 1004403883919212594) (lf 10537312403) (lf 10537312403)) (node (lf 1663171) (lf 97862709297188) (lf 1663171) (lf 1663171)) (lf 7986667575) (lf 10469572636)) (node (node (lf 1269911) (lf 945830694041518088) (lf 1269911) (lf 1269911)) (node (lf 13893165199) (lf 9002857882564526833714) (lf 13893165199) (lf 13893165199)) (lf 17249042672) (lf 12214796342)) (node (node (lf 11745452199) (lf 1044926379994693644) (lf 11745452199) (lf 11745452199)) (lf 1585320401457348640) (lf 3162439) (lf 1080977167783559246)))) (node (node (node (node (lf 1335431) (lf 1004403881100640264) (lf 1335431) (lf 1335431)) (node (lf 102816619585683) (lf 909828284765110284) (lf 102816619585683) (lf 102816619585683)) (lf 1892515) (lf 3424599)) (node (node (lf 5301739535) (lf 122606686879780) (lf 5301739535) (lf 5301739535)) (node (lf 103916399648939) (lf 7453331363877431509012) (lf 103916399648939) (lf 103916399648939)) (lf 16175194343) (lf 14631067738)) (node (node (lf 1319061) (lf 105015977803836) (lf 1319061) (lf 1319061)) (node (lf 1035941177349128326) (lf 1044942872669356068) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846119099) (lf 85769960734748)) (node (node (lf 1368227) (lf 1098953083654012936) (lf 1368227) (lf 1368227)) (node (lf 1728661) (lf 1044936275868319800) (lf 1728661) (lf 1728661)) (lf 3440913) (lf 131955086458956))) (node (node (node (lf 107762072748165) (lf 122606686879756) (lf 107762072748165) (lf 107762072748165)) (node (lf 64324987412517) (lf 107759387836428) (lf 64324987412517) (lf 64324987412517)) (lf 16443580645) (lf 3228003)) (node (node (lf 1224996691971784712) (lf 115461539381284) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723570860085) (lf 1044916484659019796) (lf 68723570860085) (lf 68723570860085)) (lf 7852679219) (lf 113259361976336)) (node (node (lf 14698111123) (lf 945866978798223434) (lf 14698111123) (lf 14698111123)) (node (lf 120410416439435) (lf 7248511012) (lf 120410416439435) (lf 120410416439435)) (lf 140754468896956) (lf 11677728814)) (node (node (lf 1908921) (lf 765693303332175884) (lf 1908921) (lf 1908921)) (node (lf 104576584825608357357895706) (lf 9003056050843736145988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309861) (lf 16912449632))) (node (node (node (lf 13356032135) (lf 122609640030220) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460787) (lf 127550597431308) (lf 134702859460787) (lf 134702859460787)) (lf 16577781927) (lf 3195253)) (node (node (lf 12013756563) (lf 1004410480183771174) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 891806189405683748) (lf 516155) (lf 516155)) (lf 13724918087124272316468) (lf 95667980976156)) (node (node (lf 103364831715482) (lf 127556167499880) (lf 103364831715482) (lf 103364831715482)) (node (lf 59929625468941) (lf 8560172049193664806954) (lf 59929625468941) (lf 59929625468941)) (lf 2023647) (lf 138550545711156)) (node (node (lf 4093992973) (lf 107756703219724) (lf 4093992973) (lf 4093992973)) (node (lf 12839492374438441861196) (lf 1099005860212736104) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3359035) (lf 1135039055815114824))) (node (node (node (lf 5033385995) (lf 1004400583371014164) (lf 5033385995) (lf 5033385995)) (node (lf 135801968418983) (lf 747678909252026388) (lf 135801968418983) (lf 135801968418983)) (lf 16040943787) (lf 734172510832263184)) (node (node (lf 1220741) (lf 105015306584114) (lf 1220741) (lf 1220741)) (node (lf 11953832472922519257092) (lf 846777889042399268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 66528440393833) (lf 119857237147676)) (node (node (lf 1237135) (lf 1098953083653816328) (lf 1237135) (lf 1237135)) (node (lf 16107815116) (lf 97863783383090) (lf 16107815116) (lf 16107815116)) (lf 3219847) (lf 12482838586)) (node (node (lf 16040452263) (lf 846770192460890124) (lf 16040452263) (lf 16040452263)) (lf 843877) (lf 3195211) (lf 119854821277786))))) (node (node (node (node (node (lf 155653) (lf 122606687084582) (lf 155653) (lf 155653)) (node (lf 1974417) (lf 1098971775351734284) (lf 1974417) (lf 1974417)) (lf 843811) (lf 3391821)) (node (node (lf 13624500363) (lf 1004411578487455764) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 6936777493816350752788) (lf 1515577) (lf 1515577)) (lf 7315742797) (lf 89620667432988)) (node (node (lf 5838921751) (lf 1004410481391730744) (lf 5838921751) (lf 5838921751)) (node (lf 13758931077) (lf 101162317971492) (lf 13758931077) (lf 13758931077)) (lf 13872528070710259417144) (lf 918820090991411228)) (node (node (lf 1318945) (lf 666607518889443336) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 7305757431078695960632) (lf 1728595) (lf 1728595)) (lf 3318163) (lf 13690830920))) (node (node (node (lf 872488965) (lf 1004418174752014344) (lf 872488965) (lf 872488965)) (node (lf 8929061900174174208146) (lf 1098979471933243404) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1876069) (lf 3244381)) (node (node (lf 11745222795) (lf 105015708942372) (lf 11745222795) (lf 11745222795)) (node (lf 138001394393243) (lf 9002857866071852417044) (lf 138001394393243) (lf 138001394393243)) (lf 8855513644349823500462) (lf 1080976071694614604)) (node (node (lf 1515657) (lf 122608700588100) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 1098987168514752548) (lf 1663051) (lf 1663051)) (lf 68727329366109) (lf 1134992876326617116)) (node (node (lf 10847144907794593103878) (lf 9002812823478508863496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613973) (lf 103361341521980) (lf 1613973) (lf 1613973)) (lf 3326229) (lf 13825409102))) (node (node (node (lf 4764803079) (lf 105015708942348) (lf 4764803079) (lf 4764803079)) (node (lf 31339638464533) (lf 111056849027084) (lf 31339638464533) (lf 31339638464533)) (lf 7986815079) (lf 3211625)) (node (node (lf 1319057) (lf 127556167467044) (lf 1319057) (lf 1319057)) (node (lf 8389107765) (lf 828753594659684388) (lf 8389107765) (lf 8389107765)) (lf 16443662515) (lf 138548129792016)) (node (node (lf 1286173) (lf 122609103372362) (lf 1286173) (lf 1286173)) (node (lf 8634058124478159274122) (lf 765703203366191142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 115457138689183988937637950) (lf 100067638165556)) (node (node (lf 3154468875) (lf 909808493555515404) (lf 3154468875) (lf 3154468875)) (node (lf 1126021967331803290) (lf 945866978596896842) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3309863) (lf 1080976068271767624))) (node (node (node (lf 9740205138888510980100) (lf 127556167467020) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1098981675520925874) (lf 801722100888141844) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 13282196226605860044900) (lf 3424633)) (node (node (lf 1243008891726479364) (lf 105014501408806) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564847) (lf 93465736462372) (lf 1564847) (lf 1564847)) (lf 16980549861) (lf 810733701276532764)) (node (node (lf 188431) (lf 134155384815724) (lf 188431) (lf 188431)) (node (lf 43435743043599) (lf 1098971775352143914) (lf 43435743043599) (lf 43435743043599)) (lf 2105473) (lf 1080962874132316212)) (node (node (lf 7315169293) (lf 127550328438796) (lf 7315169293) (lf 7315169293)) (lf 778331) (lf 3547567) (lf 981896877006602316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105012487356424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32439284424723) (lf 945853783786012684) (lf 32439284424723) (lf 32439284424723)) (lf 106994141370981130044981282) (lf 3490127)) (node (node (lf 5167521805) (lf 81370236551188) (lf 5167521805) (lf 5167521805)) (node (lf 1515703) (lf 801722104780570644) (lf 1515703) (lf 1515703)) (lf 8389501005) (lf 12483584058)) (node (node (lf 12282159251) (lf 105015709368376) (lf 12282159251) (lf 12282159251)) (node (lf 47834057990151) (lf 945859281344233508) (lf 47834057990151) (lf 47834057990151)) (lf 8255266907) (lf 1134992876326420508)) (node (node (lf 1319069) (lf 846751500763168776) (lf 1319069) (lf 1319069)) (node (lf 12470512451469747699730) (lf 7453367412465659838520) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3211529) (lf 786504))) (node (node (node (lf 1409392645) (lf 105013292728332) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579237) (lf 1044938474622779404) (lf 31339638579237) (lf 31339638579237)) (lf 7047258149) (lf 3408225)) (node (node (lf 13892968591) (lf 107764957872164) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150620029098) (lf 9002893894868871446548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1657395039200723048) (lf 702640711539064848)) (node (node (lf 6107144219) (lf 122608700719172) (lf 6107144219) (lf 6107144219)) (node (lf 99740291179273090748661770) (lf 111057922768932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 114852675792889672121417788) (lf 8855247898978539700270)) (node (node (lf 12282290311) (lf 882780301003620360) (lf 12282290311) (lf 12282290311)) (node (lf 12618104422856248672326) (lf 891820485607211076) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3440927) (lf 983126))) (node (node (node (lf 9597689991) (lf 122608700391436) (lf 9597689991) (lf 9597689991)) (node (lf 64325524299813) (lf 115454895603724) (lf 64325524299813) (lf 64325524299813)) (lf 16040927463) (lf 3244397)) (node (node (lf 5570224147) (lf 14966161444) (lf 5570224147) (lf 5570224147)) (node (lf 139100906021021) (lf 1044926379994693668) (lf 139100906021021) (lf 139100906021021)) (lf 16846315699) (lf 9298077826646756917264)) (node (node (lf 51131384569877) (lf 115455969452114) (lf 51131384569877) (lf 51131384569877)) (node (lf 42336231399437) (lf 91266713616422) (lf 42336231399437) (lf 42336231399437)) (lf 2105567) (lf 112162266251316)) (node (node (lf 1053944579064422562) (lf 81371108376588) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 68725718605901) (lf 1098989367538319434) (lf 68725718605901) (lf 68725718605901)) (lf 3408175) (lf 119853210615880))) (node (node (node (lf 1122439) (lf 14966161420) (lf 1122439) (lf 1122439)) (node (lf 31339772796967) (lf 891794094777729044) (lf 31339772796967) (lf 31339772796967)) (lf 1925227) (lf 3391869)) (node (node (lf 1243022086335799300) (lf 1004410480452206634) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 680003) (lf 882803388063301668) (lf 680003) (lf 680003)) (lf 2023543) (lf 8855256896282189807644)) (node (node (lf 1319055) (lf 846751500762972168) (lf 1319055) (lf 1319055)) (node (lf 16040714443) (lf 9002839868166017318962) (lf 16040714443) (lf 16040714443)) (lf 8658034785) (lf 119858981978166)) (node (node (lf 11142112669538808283150) (lf 846767993437601804) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1827023) (lf 3260741) (lf 1135019264605683788)))) (node (node (node (node (lf 1335429) (lf 122604673597448) (lf 1335429) (lf 1335429)) (node (lf 102816619602099) (lf 846777889042399244) (lf 102816619602099) (lf 102816619602099)) (lf 1876131) (lf 3277139)) (node (node (lf 1140973579) (lf 122605479493652) (lf 1140973579) (lf 1140973579)) (node (lf 94902964506261946789871642) (lf 828743702544842772) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 7449960527) (lf 13691805772)) (node (node (lf 1237129) (lf 1004410481660166204) (lf 1237129) (lf 1237129)) (node (lf 113263053914246) (lf 1098981670956531748) (lf 113263053914246) (lf 113263053914246)) (lf 16846315739) (lf 918820093944234012)) (node (node (lf 319523) (lf 74772964999176) (lf 319523) (lf 319523)) (node (lf 1089990970752647314) (lf 945857084065988664) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3178765) (lf 13690912844))) (node (node (node (lf 4630683653) (lf 6375637004) (lf 4630683653) (lf 4630683653)) (node (lf 33538661834773) (lf 909834881834975244) (lf 33538661834773) (lf 33538661834773)) (lf 7852564549) (lf 3514795)) (node (node (lf 18143082815497) (lf 122608834625572) (lf 18143082815497) (lf 18143082815497)) (node (lf 1548349) (lf 945837292856688660) (lf 1548349) (lf 1548349)) (lf 2105585) (lf 102264245534736)) (node (node (lf 12550643867) (lf 122608834805830) (lf 12550643867) (lf 12550643867)) (node (lf 113813212455051) (lf 115455969345572) (lf 113813212455051) (lf 113813212455051)) (lf 1153060609606975676) (lf 112161863598126)) (node (node (lf 1908903) (lf 1044909887589253128) (lf 1908903) (lf 1908903)) (node (lf 51133398278219) (lf 1044942872669552708) (lf 51133398278219) (lf 51133398278219)) (lf 3195173) (lf 138553095848026))) (node (node (node (lf 13355835527) (lf 122609103093772) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740181) (lf 127550328897548) (lf 101716973740181) (lf 101716973740181)) (lf 16040911047) (lf 3482023)) (node (node (lf 12013707411) (lf 1004396186532397094) (lf 12013707411) (lf 12013707411)) (node (lf 1135011022429913244) (lf 828755793682972708) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 68727597867061) (lf 1080943083460100112)) (node (node (lf 846764701413228692) (lf 7248535644) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 59929625468997) (lf 828755797172748330) (lf 59929625468997) (lf 59929625468997)) (lf 2056415) (lf 12080382004)) (node (node (lf 4093992997) (lf 97859890610188) (lf 4093992997) (lf 4093992997)) (node (lf 53332555702301) (lf 1098993765584830546) (lf 53332555702301) (lf 53332555702301)) (lf 3326259) (lf 8053850184))) (node (node (node (lf 2885787659) (lf 105013292859412) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730988573316399126) (lf 1044916484390027284) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8255266891) (lf 3408255)) (node (node (lf 12147990677) (lf 1004410480989077554) (lf 12147990677) (lf 12147990677)) (node (lf 1728707) (lf 1044932977064558628) (lf 1728707) (lf 1728707)) (lf 16577880247) (lf 112160655638556)) (node (node (lf 1269903) (lf 74772964802568) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 882803390747803698) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3162371) (lf 138550679928886)) (node (node (lf 11745452175) (lf 91266713174028) (lf 11745452175) (lf 11745452175)) (lf 12987084341976450695200) (lf 3293511) (lf 119853210615894)))) (node (node (node (node (lf 1204363) (lf 882810539452432392) (lf 1204363) (lf 1204363)) (node (lf 133603213631667) (lf 945857082320945164) (lf 133603213631667) (lf 133603213631667)) (lf 1990891) (lf 3473751)) (node (node (lf 5301985295) (lf 105014769303588) (lf 5301985295) (lf 5301985295)) (node (lf 103916399648923) (lf 7748479269057321205780) (lf 103916399648923) (lf 103916399648923)) (lf 16175194319) (lf 1335392)) (node (node (lf 1220745) (lf 1098983325056270396) (lf 1220745) (lf 1220745)) (node (lf 57729259987013) (lf 107759387836452) (lf 57729259987013) (lf 57729259987013)) (lf 9298289549712696230074) (lf 981870487116922908)) (node (node (lf 1400995) (lf 7231889363602151653384) (lf 1400995) (lf 1400995)) (node (lf 16443400389) (lf 1098979471933669432) (lf 16443400389) (lf 16443400389)) (lf 3457297) (lf 13691191372))) (node (node (node (lf 1105927) (lf 105014769303564) (lf 1105927) (lf 1105927)) (node (lf 64324987412501) (lf 1098986069003108364) (lf 64324987412501) (lf 64324987412501)) (lf 15638241477) (lf 3260771)) (node (node (lf 1224996691971768328) (lf 122609640030244) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 4094124061) (lf 9003056024455457079316) (lf 4094124061) (lf 4094124061)) (lf 7718199347) (lf 9664380944)) (node (node (lf 12550627467) (lf 1004418179181199434) (lf 12550627467) (lf 12550627467)) (node (lf 8634058124478226456770) (lf 134148203970596) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1056891) (lf 131953073193006)) (node (node (lf 1908873) (lf 801722100888010764) (lf 1908873) (lf 1908873)) (node (lf 138003407790235) (lf 1098986069003436100) (lf 138003407790235) (lf 138003407790235)) (lf 3326245) (lf 16107110512))) (node (node (node (lf 7305658333200028598407) (lf 12818546700) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 1099005860212703244) (lf 134702322573461) (lf 134702322573461)) (lf 15503777959) (lf 3277173)) (node (node (lf 14161240211) (lf 1004411579695415334) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 909820588183601188) (lf 516151) (lf 516151)) (lf 13724936101522781798452) (lf 7527055294175667142684)) (node (node (lf 103364630364308) (lf 127558314983528) (lf 103364630364308) (lf 103364630364308)) (node (lf 12249124504285601103884) (lf 882798992701292586) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 2023615) (lf 918833285130944564)) (node (node (lf 7315365931) (lf 108856349065228) (lf 7315365931) (lf 7315365931)) (lf 12839366271999406604316) (lf 3391803) (lf 8043708269816829296716))) (node (node (node (lf 11476787339) (lf 1004403881905946644) (lf 11476787339) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 6567806583544469602324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16846250187) (lf 10939924496)) (node (node (lf 1482901) (lf 105015306715186) (lf 1482901) (lf 1482901)) (node (lf 97926681079912863791333380) (lf 909828284765110308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 70926621122665) (lf 10469769244)) (node (node (lf 1564823) (lf 666607514057605128) (lf 1564823) (lf 1564823)) (node (lf 13826097296) (lf 1044932977333436466) (lf 13826097296) (lf 13826097296)) (lf 3227907) (lf 112162668904506)) (node (node (lf 16040452239) (lf 882798990016725004) (lf 16040452239) (lf 16040452239)) (lf 942181) (lf 3244363) (lf 1135026961187078234))))) (node (node (node (node (node (lf 155655) (lf 122608700391487) (lf 155655) (lf 155655)) (node (lf 16107552912) (lf 828760191729549324) (lf 16107552912) (lf 16107552912)) (lf 942187) (lf 3359055)) (node (node (lf 909820593553129611) (lf 1004413777510744084) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 66524279136309) (lf 7231925398996240449556) (lf 66524279136309) (lf 66524279136309)) (lf 68727060930637) (lf 11678277678)) (node (node (lf 1237139) (lf 1004411580903374904) (lf 1237139) (lf 1237139)) (node (lf 1026932878448541828) (lf 1098979471933243428) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2056315) (lf 981870486714122268)) (node (node (lf 2214830097) (lf 9002677715489687502856) (lf 2214830097) (lf 2214830097)) (node (lf 50033618214931) (lf 846777891189915704) (lf 50033618214931) (lf 50033618214931)) (lf 3326211) (lf 13825065032))) (node (node (node (lf 1409359877) (lf 122604674056200) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273685835922) (lf 882808885621522444) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7315726437) (lf 3277149)) (node (node (lf 13892706443) (lf 122607894986788) (lf 13892706443) (lf 13892706443)) (node (lf 102816351084699) (lf 7453367392674450538516) (lf 102816351084699) (lf 102816351084699)) (lf 1974385) (lf 113260637192270)) (node (node (lf 828750302433935496) (lf 1044942878508122180) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 58829979639883) (lf 945866977925742628) (lf 58829979639883) (lf 58829979639883)) (lf 68727329366077) (lf 1080949680529866780)) (node (node (lf 10847144912192639614982) (lf 6936804508817045258248) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 2007189) (lf 1098981670956793916) (lf 2007189) (lf 2007189)) (lf 3391773) (lf 138552290541646))) (node (node (node (lf 4764852231) (lf 122607894986764) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864357) (lf 1044946171204288524) (lf 64325255864357) (lf 64325255864357)) (lf 7047274567) (lf 3260777)) (node (node (lf 1204243) (lf 127558314950692) (lf 1204243) (lf 1204243)) (node (lf 8389107741) (lf 846767993437601828) (lf 8389107741) (lf 8389107741)) (lf 16577880275) (lf 918813493921644560)) (node (node (lf 51129505521677) (lf 1099000918181838922) (lf 51129505521677) (lf 51129505521677)) (node (lf 1679437) (lf 801732000385220646) (lf 1679437) (lf 1679437)) (lf 2105595) (lf 8855256909476329340980)) (node (node (lf 102816082649227) (lf 945837291111350284) (lf 102816082649227) (lf 102816082649227)) (node (lf 53332555817037) (lf 1044946171204436042) (lf 53332555817037) (lf 53332555817037)) (lf 3326247) (lf 1135019264605519944))) (node (node (node (lf 1188989884648439812) (lf 127558314950668) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1098979476296319124) (lf 828743699055018004) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 13282160193960349040712) (lf 3449251)) (node (node (lf 1243022086335799314) (lf 122606687453222) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 565315) (lf 1098971775351734308) (lf 565315) (lf 565315)) (lf 16980549813) (lf 6863008536317934354460)) (node (node (lf 86441664369572614215221262) (lf 666607512983797768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339945998) (lf 1044928579286925354) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8658067577) (lf 981883681256456244)) (node (node (lf 7315365901) (lf 7248052236) (lf 7315365901) (lf 7315365901)) (lf 778327) (lf 3178821) (lf 9298140910026889052236)))) (node (node (node (node (lf 1106053) (lf 122604673400840) (lf 1106053) (lf 1106053)) (node (lf 92484965266054652776169490) (lf 97862709297164) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1892581) (lf 3539279)) (node (node (lf 5167620109) (lf 122605479362580) (lf 5167620109) (lf 5167620109)) (node (lf 1515701) (lf 9002812830075578630164) (lf 1515701) (lf 1515701)) (lf 110016824881924623630630988) (lf 589859)) (node (node (lf 12282159239) (lf 122607895412792) (lf 12282159239) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 103360267517988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8255135803) (lf 7600977378459460927516)) (node (node (lf 10805813393) (lf 882780298319003656) (lf 10805813393) (lf 10805813393)) (node (lf 12470512453668770955282) (lf 882806689282687032) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3260681) (lf 16107044936))) (node (node (node (lf 2483134469) (lf 81370235961356) (lf 2483134469) (lf 2483134469)) (node (lf 31339638579221) (lf 103361341259788) (lf 31339638579221) (lf 31339638579221)) (lf 7852630117) (lf 3440993)) (node (node (lf 7600842263877932630150) (lf 107758515421220) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150620029082) (lf 8560181044298291658772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1657395039200706664) (lf 95667175669776)) (node (node (lf 6107389979) (lf 1099000917779185732) (lf 6107389979) (lf 6107389979)) (node (lf 99740291233316286277107722) (lf 1098989367538040868) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 139105067245757) (lf 100067235512366)) (node (node (lf 8486322024707295297670) (lf 891787500258377736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248672278) (lf 909834883042984004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3473695) (lf 16912449622))) (node (node (node (lf 10134560903) (lf 108864469516300) (lf 10134560903) (lf 10134560903)) (node (lf 64325524299797) (lf 1044950569250865164) (lf 64325524299797) (lf 64325524299797)) (lf 16577798375) (lf 3285391)) (node (node (lf 3422773267) (lf 134153237332004) (lf 3422773267) (lf 3422773267)) (node (lf 139100905971869) (lf 91266713174052) (lf 139100905971869) (lf 139100905971869)) (lf 16309182643) (lf 981863890047156240)) (node (node (lf 51131384569869) (lf 122609640243282) (lf 51131384569869) (lf 51131384569869)) (node (lf 59929625469003) (lf 1044926380263669798) (lf 59929625469003) (lf 59929625469003)) (lf 2105535) (lf 113261777895476)) (node (node (lf 1053937981793255562) (lf 1098959680723648524) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133398229021) (lf 1044950569250947154) (lf 51133398229021) (lf 51133398229021)) (lf 3506479) (lf 119854821228616))) (node (node (node (lf 1122437) (lf 134153237331980) (lf 1122437) (lf 1122437)) (node (lf 31339772796951) (lf 909808493555646484) (lf 31339772796951) (lf 31339772796951)) (lf 7315742795) (lf 3416479)) (node (node (lf 12147925139) (lf 105014769844266) (lf 12147925139) (lf 12147925139)) (node (lf 1614019) (lf 891810587452260388) (lf 1614019) (lf 1614019)) (lf 8121147479) (lf 819740902141902876)) (node (node (lf 1564833) (lf 882780298318807048) (lf 1564833) (lf 1564833)) (node (lf 13893197967) (lf 846774592655032370) (lf 13893197967) (lf 13893197967)) (lf 8657969249) (lf 12214599734)) (node (node (lf 11142328850567594852366) (lf 882796790993436684) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 70925010313249) (lf 3293509) (lf 113256140816462)))) (node (node (node (node (lf 1138823) (lf 1004393985495842824) (lf 1138823) (lf 1138823)) (node (lf 100617462112403) (lf 882806686598234124) (lf 100617462112403) (lf 100617462112403)) (lf 1925351) (lf 3342675)) (node (node (lf 1140973575) (lf 1099000914557960212) (lf 1140973575) (lf 1140973575)) (node (lf 94905178124558541550665754) (lf 9002839851673342902292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449731119) (lf 13825761358)) (node (node (lf 1515671) (lf 1004418178241675324) (lf 1515671) (lf 1515671)) (node (lf 1035941177349128326) (lf 891820483057057828) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846250203) (lf 9298077833243826683932)) (node (node (lf 352291) (lf 1044909887320260616) (lf 352291) (lf 352291)) (node (lf 1728709) (lf 101162318266424) (lf 1728709) (lf 1728709)) (lf 3326221) (lf 119860458373196))) (node (node (node (lf 4630814725) (lf 14965571596) (lf 4630814725) (lf 4630814725)) (node (lf 64325524299827) (lf 107758314094604) (lf 64325524299827) (lf 64325524299827)) (lf 7852564517) (lf 3539297)) (node (node (lf 1224988445433233416) (lf 111063492804644) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4094124085) (lf 1044916484390486036) (lf 4094124085) (lf 4094124085)) (lf 1990771) (lf 9664266256)) (node (node (lf 14698127515) (lf 108864469827654) (lf 14698127515) (lf 14698127515)) (node (lf 120410282221707) (lf 1098993765584617508) (lf 120410282221707) (lf 120410282221707)) (lf 140754468946108) (lf 113261375242286)) (node (node (lf 12416508041) (lf 1098953083654602760) (lf 12416508041) (lf 12416508041)) (node (lf 51133398278171) (lf 107759388033092) (lf 51133398278171) (lf 51133398278171)) (lf 3227941) (lf 16107044960))) (node (node (node (lf 11208417415) (lf 115461539381260) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025331) (lf 7248510988) (lf 134702591025331) (lf 134702591025331)) (lf 16040911015) (lf 3506545)) (node (node (lf 12013723795) (lf 1004400584578973734) (lf 12013723795) (lf 12013723795)) (node (lf 138551150198940) (lf 846770192460890148) (lf 138551150198940) (lf 138551150198940)) (lf 13724936103172250681444) (lf 1134986279257047056)) (node (node (lf 87971467575444) (lf 14966161500) (lf 87971467575444) (lf 87971467575444)) (node (lf 51132458639373) (lf 846770195682263082) (lf 51132458639373) (lf 51132458639373)) (lf 2056383) (lf 131953475846196)) (node (node (lf 2885984269) (lf 101158828146700) (lf 2885984269) (lf 2885984269)) (node (lf 68725987057693) (lf 127550597431388) (lf 68725987057693) (lf 68725987057693)) (lf 3424567) (lf 138546787385416))) (node (node (node (lf 5033271307) (lf 122605478903828) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669491) (lf 81371108507668) (lf 135802102669491) (lf 135802102669491)) (lf 7181262891) (lf 3441023)) (node (node (lf 1286293) (lf 1004411580500721714) (lf 1286293) (lf 1286293)) (node (lf 1613893) (lf 97863783039012) (lf 1613893) (lf 1613893)) (lf 16577781943) (lf 113260167282716)) (node (node (lf 1564827) (lf 1044909887320064008) (lf 1564827) (lf 1564827)) (node (lf 16174932173) (lf 9002893911361545863218) (lf 16174932173) (lf 16174932173)) (lf 3187075) (lf 1080963973643943990)) (node (node (lf 16040452267) (lf 1098969576328445964) (lf 16040452267) (lf 16040452267)) (lf 12987084341976450695200) (lf 3342663) (lf 119854821228630)))) (node (node (node (node (lf 1335435) (lf 1004410478170505224) (lf 1335435) (lf 1335435)) (node (lf 6863008549520194945170) (lf 101161244229644) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1925283) (lf 3490135)) (node (node (lf 9731956875) (lf 122606955348004) (lf 9731956875) (lf 9731956875)) (node (lf 138001394393267) (lf 846758099980615700) (lf 138001394393267) (lf 138001394393267)) (lf 16040943823) (lf 1335416)) (node (node (lf 1515669) (lf 1004411581708681284) (lf 1515669) (lf 1515669)) (node (lf 40136939708425) (lf 1098986069003108388) (lf 40136939708425) (lf 40136939708425)) (lf 2072701) (lf 981870488727535644)) (node (node (lf 1466531) (lf 7305676339897124077576) (lf 1466531) (lf 1466531)) (node (lf 14161584277) (lf 882808887232200764) (lf 14161584277) (lf 14161584277)) (lf 3178773) (lf 138552156323916))) (node (node (node (lf 1006706695) (lf 122606955347980) (lf 1006706695) (lf 1006706695)) (node (lf 33538930286629) (lf 1044943972181000204) (lf 33538930286629) (lf 33538930286629)) (lf 16443547845) (lf 3309923)) (node (node (lf 9731956873) (lf 12818546724) (lf 9731956873) (lf 9731956873)) (node (lf 8389107771) (lf 1098959680724369428) (lf 8389107771) (lf 8389107771)) (lf 16577896691) (lf 119856431841296)) (node (node (lf 14698111115) (lf 111057050501194) (lf 14698111115) (lf 14698111115)) (node (lf 8043708269824413548682) (lf 127550597431332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1056879) (lf 11677925422)) (node (node (lf 127555698213000) (lf 828743699054886924) (lf 127555698213000) (lf 127555698213000)) (node (lf 1126021967331868874) (lf 909835983628353606) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162407) (lf 16912449656))) (node (node (node (lf 1122313) (lf 6376095756) (lf 1122313) (lf 1122313)) (node (lf 103916265447573) (lf 134148204101644) (lf 103916265447573) (lf 103916265447573)) (lf 1908841) (lf 3309941)) (node (node (lf 14161436819) (lf 1004413778718703654) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 945849385739436068) (lf 516143) (lf 516143)) (lf 13724936103172250566708) (lf 98966515908636)) (node (node (lf 103364831715476) (lf 1099005865245966440) (lf 103364831715476) (lf 103364831715476)) (node (lf 13758980293) (lf 8560181056392919564330) (lf 13758980293) (lf 13758980293)) (lf 1958111) (lf 8043699249423435006004)) (node (node (lf 7315218445) (lf 111055640756236) (lf 7315218445) (lf 7315218445)) (lf 12839492372788972978204) (lf 3440955) (lf 927853679867445324))) (node (node (node (lf 13624270987) (lf 860290892853379092) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 765693307761541140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16846250155) (lf 927831143100301328)) (node (node (lf 10537312389) (lf 1099000916571226162) (lf 10537312389) (lf 10537312389)) (node (lf 11953940559313576148996) (lf 945857082320945188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 66528306077753) (lf 131951865233436)) (node (node (lf 1826967) (lf 6567707497755597504520) (lf 1826967) (lf 1826967)) (node (lf 131955221430416) (lf 9003056040948131495986) (lf 131955221430416) (lf 131955221430416)) (lf 3260675) (lf 12483035194)) (node (node (lf 8781505959233624260750) (lf 891806189405683724) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 827427) (lf 3260747) (lf 1135039055815114848))))) (node (node (node (node (node (lf 155659) (lf 122608834625599) (lf 155659) (lf 155659)) (node (lf 1466419) (lf 846774590507466764) (lf 1466419) (lf 1466419)) (lf 876579) (lf 3440975)) (node (node (lf 1946296333) (lf 1004418175557320724) (lf 1946296333) (lf 1946296333)) (node (lf 171527639580724) (lf 7305712375291212873748) (lf 171527639580724) (lf 171527639580724)) (lf 8389533805) (lf 12080930868)) (node (node (lf 1237127) (lf 1004418177973239864) (lf 1237127) (lf 1237127)) (node (lf 1630279) (lf 882808885621522468) (lf 1630279) (lf 1630279)) (lf 8389615707) (lf 85768350007324)) (node (node (lf 6509830173) (lf 765686706262540296) (lf 6509830173) (lf 6509830173)) (node (lf 12470512453668972421186) (lf 846777892263657528) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3350935) (lf 704584))) (node (node (node (lf 2483101701) (lf 105012488142856) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 945859281344233484) (lf 1482805) (lf 1482805)) (lf 7852597349) (lf 3318163)) (node (node (lf 11745222791) (lf 105015977410596) (lf 11745222791) (lf 11745222791)) (node (lf 138001260109995) (lf 882786896999645204) (lf 138001260109995) (lf 138001260109995)) (lf 1657386792662171752) (lf 6715317483540607893520)) (node (node (lf 1269787) (lf 107764958199876) (lf 1269787) (lf 1269787)) (node (lf 99740291233317385855918146) (lf 111056849027108) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 68727329235005) (lf 1134992876326813724)) (node (node (lf 12282355879) (lf 846751502910849032) (lf 12282355879) (lf 12282355879)) (node (lf 16443285653) (lf 1044938474891575356) (lf 16443285653) (lf 16443285653)) (lf 3473693) (lf 786518))) (node (node (node (lf 4764917767) (lf 107764957872140) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864341) (lf 111057922768908) (lf 64325255864341) (lf 64325255864341)) (lf 7047274535) (lf 3309929)) (node (node (lf 3422724115) (lf 12818677796) (lf 3422724115) (lf 3422724115)) (node (lf 103916399665309) (lf 909818389160312868) (lf 103916399665309) (lf 103916399665309)) (lf 16577880243) (lf 8043699229632225706000)) (node (node (lf 33537050976269) (lf 115455097012306) (lf 33537050976269) (lf 33537050976269)) (node (lf 51132458688581) (lf 846767996659007526) (lf 51132458688581) (lf 51132458688581)) (lf 2105591) (lf 102266661453876)) (node (node (lf 129205167055019) (lf 81370034634764) (lf 129205167055019) (lf 129205167055019)) (node (lf 68725987057755) (lf 111057922916426) (lf 68725987057755) (lf 68725987057755)) (lf 3391789) (lf 981897974504865864))) (node (node (node (lf 1188989885118226438) (lf 12818677772) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1098981675520925844) (lf 846758097832935444) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 13282196222757368004680) (lf 3187075)) (node (node (lf 1243022085866012676) (lf 1099000915765919782) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 581699) (lf 828760191729549348) (lf 581699) (lf 581699)) (lf 16443547829) (lf 100066027552796)) (node (node (lf 1319067) (lf 74769206706184) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339913230) (lf 1098971775352274986) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8658067553) (lf 12214403126)) (node (node (lf 1351139265865924620) (lf 134148203511820) (lf 1351139265865924620) (lf 1351139265865924620)) (lf 778319) (lf 3195205) (lf 1080976068271931468)))) (node (node (node (node (lf 1138821) (lf 1004384089891045384) (lf 1138821) (lf 1138821)) (node (lf 92487031301390908245950482) (lf 1044932977064558604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1925349) (lf 3162451)) (node (node (lf 81000833945388945089052676) (lf 105013293449236) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1531963) (lf 6936804515414115024916) (lf 1531963) (lf 1531963)) (lf 7584211023) (lf 589891)) (node (node (lf 10134659209) (lf 1098983324787834936) (lf 10134659209) (lf 10134659209)) (node (lf 98531217821732469624815622) (lf 1044938474622779428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980599003) (lf 8043699236229295472668)) (node (node (lf 1319057) (lf 891787497707962376) (lf 1319057) (lf 1319057)) (node (lf 16309248211) (lf 909828287046959160) (lf 16309248211) (lf 16309248211)) (lf 3293449) (lf 983112))) (node (node (node (lf 4630618117) (lf 122605478772748) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864371) (lf 1098981670956531724) (lf 64325255864371) (lf 64325255864371)) (lf 7315693637) (lf 3473761)) (node (node (lf 1187857) (lf 122608700391460) (lf 1187857) (lf 1187857)) (node (lf 9224227824150619963546) (lf 9002902902068126203924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1974511) (lf 98965710602256)) (node (node (lf 10537361555) (lf 1004413780866187334) (lf 10537361555) (lf 10537361555)) (node (lf 120410416455883) (lf 115454895603748) (lf 120410416455883) (lf 120410416455883)) (lf 141304224719037) (lf 102266258800686)) (node (node (lf 1515687) (lf 945830695786921992) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248573974) (lf 909834884116725828) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3522847) (lf 14630518874))) (node (node (node (lf 13355786375) (lf 122608834625548) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 115455969345548) (lf 64324987297813) (lf 64324987297813)) (lf 15638257863) (lf 3375473)) (node (node (lf 5570256915) (lf 134148203995172) (lf 5570256915) (lf 5570256915)) (node (lf 103916332548252) (lf 1098969576328445988) (lf 103916332548252) (lf 103916332548252)) (lf 2007157) (lf 9298140877041540218896)) (node (node (lf 85837127537679366701088780) (lf 127556167467100) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 51132458688525) (lf 801734198334734378) (lf 51132458688525) (lf 51132458688525)) (lf 2056439) (lf 12080300084)) (node (node (lf 1053944578863022218) (lf 91262015537164) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 68725718605853) (lf 115455969427538) (lf 68725718605853) (lf 68725718605853)) (lf 3522863) (lf 1135026961187029064))) (node (node (node (lf 1187977) (lf 134148203995148) (lf 1187977) (lf 1187977)) (node (lf 31339772698647) (lf 945837291111481364) (lf 31339772698647) (lf 31339772698647)) (lf 7315742763) (lf 3359103)) (node (node (lf 1220755) (lf 122606955888682) (lf 1220755) (lf 1220755)) (node (lf 1630403) (lf 909824986230177828) (lf 1630403) (lf 1630403)) (lf 8121147447) (lf 102265050841116)) (node (node (lf 1826977) (lf 891787497707765768) (lf 1826977) (lf 1826977)) (node (lf 16040714439) (lf 8560136024794692288562) (lf 16040714439) (lf 16040714439)) (lf 17249050865) (lf 131953610063926)) (node (node (lf 11142328850567594819598) (lf 945847186716147724) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1585337444088922204) (lf 3342661) (lf 981897976518230094)))) (node (node (node (node (lf 1204359) (lf 1004400582565707784) (lf 1204359) (lf 1204359)) (node (lf 102816485367955) (lf 891813885987192844) (lf 102816485367955) (lf 102816485367955)) (lf 1990887) (lf 3359063)) (node (node (lf 3154255887) (lf 105014500835364) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550600218) (lf 7231970434992514236436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16175194347) (lf 1335382)) (node (node (lf 10805747849) (lf 1044940129527726140) (lf 10805747849) (lf 10805747849)) (node (lf 126457193447558) (lf 909834881834975268) (lf 126457193447558) (lf 126457193447558)) (lf 16846250171) (lf 927827290917290012)) (node (node (lf 417827) (lf 74774038741000) (lf 417827) (lf 417827)) (node (lf 2007251) (lf 1098979471933538360) (lf 2007251) (lf 2007251)) (lf 3375377) (lf 13690994764))) (node (node (node (lf 13221568645) (lf 105014500835340) (lf 13221568645) (lf 13221568645)) (node (lf 29140480991253) (lf 1044942872669356044) (lf 29140480991253) (lf 29140480991253)) (lf 6778560549) (lf 3162467)) (node (node (lf 1224996691971784716) (lf 122609103093796) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33539064504349) (lf 81371108966420) (lf 33539064504349) (lf 33539064504349)) (lf 7852679251) (lf 112159850332176)) (node (node (lf 12550627475) (lf 1099000917913403462) (lf 12550627475) (lf 12550627475)) (node (lf 129206375243915) (lf 127550328897572) (lf 129206375243915) (lf 129206375243915)) (lf 139105000128700) (lf 11677646894)) (node (node (lf 1515657) (lf 81366276538380) (lf 1515657) (lf 1515657)) (node (lf 67626206978123) (lf 1044942872938086468) (lf 67626206978123) (lf 67626206978123)) (lf 3260709) (lf 983136))) (node (node (node (lf 13355901063) (lf 115455096930316) (lf 13355901063) (lf 13355901063)) (node (lf 103915996995733) (lf 134148203970572) (lf 103915996995733) (lf 103915996995733)) (lf 16577781959) (lf 3178869)) (node (node (lf 14161207443) (lf 1004403883113906214) (lf 14161207443) (lf 14161207443)) (node (lf 138551150149788) (lf 882798990016725028) (lf 138551150149788) (lf 138551150149788)) (lf 13724936103172250681396) (lf 6715398554930970476572)) (node (node (lf 846764701413228692) (lf 134155384815708) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 59928551661581) (lf 7305793452179133595690) (lf 59928551661581) (lf 59928551661581)) (lf 2023663) (lf 12080578612)) (node (node (lf 7315218469) (lf 103358119837708) (lf 7315218469) (lf 7315218469)) (node (lf 68725718491165) (lf 134148204101724) (lf 68725718491165) (lf 68725718491165)) (lf 3277113) (lf 131949449314376))) (node (node (node (lf 5033287691) (lf 1004393986301149204) (lf 5033287691) (lf 5033287691)) (node (lf 100617327796375) (lf 1098959680723779604) (lf 100617327796375) (lf 100617327796375)) (lf 16040943819) (lf 3506559)) (node (node (lf 12147925125) (lf 1004418177570586674) (lf 12147925125) (lf 12147925125)) (node (lf 11953940561512800755778) (lf 1098976173398310948) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 135805928259766) (lf 10469687324)) (node (node (lf 1826971) (lf 74774038544392) (lf 1826971) (lf 1826971)) (node (lf 13893214353) (lf 9002902918560800620594) (lf 13893214353) (lf 13893214353)) (lf 3195139) (lf 1080963973644025910)) (node (node (lf 11745419407) (lf 828755793682972684) (lf 11745419407) (lf 11745419407)) (lf 1585337444088922144) (lf 3162443) (lf 131948912312406)))) (node (node (node (node (lf 1335443) (lf 1004411577682149384) (lf 1335443) (lf 1335443)) (node (lf 8929061901273753084066) (lf 1044936275599491084) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1990819) (lf 3539287)) (node (node (lf 9731956871) (lf 105015306240036) (lf 9731956871) (lf 9731956871)) (node (lf 103916399583387) (lf 8560136008302017871892) (lf 103916399583387) (lf 103916399583387)) (lf 16040911055) (lf 16912769148)) (node (node (lf 1319049) (lf 1004413780731969604) (lf 1319049) (lf 1319049)) (node (lf 57729259986953) (lf 1044943972181000228) (lf 57729259986953) (lf 57729259986953)) (lf 68727732084829) (lf 9298140883638609985564)) (node (node (lf 10773348927598900822020) (lf 8560054936911655288840) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16443400341) (lf 882808888305942588) (lf 16443400341) (lf 16443400341)) (lf 3277077) (lf 13825212494))) (node (node (node (lf 1543577607) (lf 105015306240012) (lf 1543577607) (lf 1543577607)) (node (lf 33538930286613) (lf 108858899480588) (lf 33538930286613) (lf 33538930286613)) (lf 1892455) (lf 3342691)) (node (node (lf 1187983) (lf 6376095780) (lf 1187983) (lf 1187983)) (node (lf 68723570860061) (lf 765703198936973348) (lf 68723570860061) (lf 68723570860061)) (lf 16846332147) (lf 9664462864)) (node (node (lf 14698373275) (lf 122609103241290) (lf 14698373275) (lf 14698373275)) (node (lf 8634004080183119200394) (lf 1099005860212703268) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1007727) (lf 138550143057966)) (node (node (lf 1400875) (lf 846758097832804364) (lf 1400875) (lf 1400875)) (node (lf 999919527894007962) (lf 108858899660870) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211559) (lf 981896874993221704))) (node (node (node (lf 40133315338247) (lf 14966030348) (lf 40133315338247) (lf 40133315338247)) (node (lf 134702859460757) (lf 747678904554389524) (lf 134702859460757) (lf 134702859460757)) (lf 66527500755017) (lf 3342709)) (node (node (lf 7748434236364146507923) (lf 1004418176765280294) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 93464662720548) (lf 1564859) (lf 1564859)) (lf 16980549875) (lf 7527082315773431414812)) (node (node (lf 270351) (lf 134153237332076) (lf 270351) (lf 270351)) (node (lf 13758972100) (lf 891806191956049962) (lf 13758972100) (lf 13758972100)) (lf 1958079) (lf 918833286473154612)) (node (node (lf 4093943821) (lf 115454224138252) (lf 4093943821) (lf 4093943821)) (lf 1826911) (lf 3522875) (lf 112156629188684))) (node (node (node (lf 11476885643) (lf 1004406080929234964) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651826838) (lf 9002776801278559600660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15772246187) (lf 89619862126608)) (node (node (lf 12147990677) (lf 860290895269298232) (lf 12147990677) (lf 12147990677)) (node (lf 11953940561512599404548) (lf 101161244229668) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 13872528070710259515496) (lf 10469965852)) (node (node (lf 1564815) (lf 6936642379230459625480) (lf 1564815) (lf 1564815)) (node (lf 16107815056) (lf 1098976173398786098) (lf 16107815056) (lf 16107815056)) (lf 3285391) (lf 12483231802)) (node (node (lf 1433745) (lf 1044928579017981964) (lf 1433745) (lf 1433745)) (lf 876647) (lf 3293515) (lf 138546787582048))))))
set_option maxRecDepth 524288 in
private def p17460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d40aa4c05865e12b609f85190785129e256853d094d2ffe1fa8bff02a1300604c836497ef04a40a84a4782a22ffc1f946778a1e0f0a33ac48f06120d9a339c65507ed19c61f986558c621952337c6050b2d07be24a81ee8b4f166c2d3466d8afe17aa335c3f30a5619a6326862a8ccf0fd45f280b88ccb18e4314404d809601340c0457d8afa16aa31ac4331859177e2ef863486d70bc41b545a987c216a2323c31f0c8d19860c38c008cb710d45fb465386a2305a321c357182918ce0148a4685ff0b9417f462785ca3012305c0330cd1178e0c88642841b065c10641ed85ba07b2187c2e7061d06960c981a48347064c0d141ef85ba07ba0f5c2dd03d50cae174832a84e70b6c139419f8322067a108c19704210bee17282fa87170bac1c5430d85ce0c321c3c2eb070d0e26175838887730f8c1dc436587ce0d922c2c5e30b09177e2f185de8b9f178c2e745e18c66182a005c5e1001516ee2f085ba8b2b17842ca45918bc216422e9c5e10ba515f6313857c8ca3194c32846098ca6182230cc6650c311936336866a8c4319b431046038cda180a2edc66d0bb5171e33685c68c7319c431c46178ce2185a302c6710c09176633885d88c7f193432d46258c9a18922ebc64d0bad188e33086228bf719842fd45af8cce16ba16cc66705b1183e333860e8a8719cc2a1463d8cee150a31dc6750a8518e63378542881718ec20546378c72102a2d7c637081516b631f840a8b5718f420541658b5a05922c2c5af02c916062d5816480171614005457d8b02002a2bdc57d001515de2bd800a8ae715dc00542d98ae6002a149c2d905250a5e16c829687570f941d543ad87ca0eb21d7c3e5075d0d9e1f3836686530ba4194432d85d20cb2193c2e9064d0e36175838c87e70f841f943ef87c20fba1f8c3e107e1126616f849895b70fa456d4c0985be30621fac18907e92fd62668c08877b0b945fa429585b20a520fec2e303f90dce1f583728393066c0e441cd833607320e5c19b03950c16176830487270fa41de434385e20d0a19ec2f106790cee178833a84fb0b8413e427f85c209fa140c2e105010ac616f82b085570b7c15542a985be0aa20d6c1990359073e0cd81ce843b067410e4221833a088218bc2f307250bbe177831684f70b8413d4225833a089210fc19d043d088e0ce822283a3066c0e8431585de0c52188c2ef06210c4e1778312867f0bc419f434185e20d021e0c3e907810efe1f483be87870fa41e14b8d85e22e32053c2ef014d290e0cd8a4282bb06740ae4c2f887213a230ec6330c39175633285d4985b136417e85ed8bda197218cc5a10cb9029e02c845b0631028e05380a300410bf617282fc9857063c09244998a220aaa1fbc3e107ed125e24c849708412606170810904f525fe31686638cca198a4b2c97f1302052c0a68964930326040a3897292ff25fc4b58149134d30a61a483571491309e2a3854f0a613096172803301ce304c17e4c1b98361bfa156c2df0559308e0b38171024930860b7817d0249307e60e8459831605c40ab445588b211542b0420f832e083a60ec18b0249306e15d877e983314441564647888a010c23380650bf3191c2c7c6270b1d17262fc85c8855f0b7c1574a4388fe020c0e747038852119a362c6c5010e1c0a519ca33148628d41a48a54948728cc52183471471291e190842905f9290e1a68a3286d70dac1a14a33948e290c1a98a32982f0d3c1a58bb4982b00bc17fc42f05fd17b631385ec8b43189c2d0466985ca0d540a48bf50cd2304e2f785a38bc2168a28dc415082e146a608c49105ba025c0f643f587c215b41fa4c0f8ba21672606c2ef07d60c622e8c6670ba1302e24384890fd5302606e839284e30b6c1384c078b16179a602c02905f5300e33885c898030f841fa814f17ff18ac2d2c66d0b4918c63198630852b143409682948a2f0b7c28b84970ac1057626680dd0441056e0ad816702b919a611d80e9818e03a2321c42b033d16f62d9858b8cd2162a2bcc5e70af2190c2de4bfd8a2215825fdc56f0a610bde17282f697f30b9417f464b8cc2192a5fbc24b0a4b149426d45f783160b3a08bc5f70cce1792087c117021e06025fac43300660bfa5f9c0c901d116a60c3816507e616a4338862897e30bac25b80c907192fbe0748b8f8b6e167e326859e95b7143c1e045bd8802119a2a2cadb0b7914e61f584a106e514de29b85450a71193e0ce825b171d171608482890249161e2c385c48be7170c31385f28bf319c432745bf8b7e19a42fc45f18cce17da2bac5750be12b6e33386408c2711bc2368ada8aff15fc3094bed88ce2fa62bc86428bff00a40138023004a2fa22c1c5830bfd2fae2b4850097d326dc1d189d897cf199c2de4be58c5e166e329859a97c706340aa4be1821a042c0104bdf820e04140104bdd812e02e25c7c0d3098608825c6c131026a0d025c5cb8d171e0d5c5c54b8d86a20d2c5c64ba3884e13f426a4b97972e092c57f4a29945228b41aa8ba294530d5c1a98a288437066420b821b03592dae5b58bdd17be2c4c1158b7096d72dac1208229047a2bda5efc22f048a2ba25eecbdd16d72dac11a824b15cd2dae582823116d52f7657c8b6904722e22028c05100aa060217cc2e505f12f6e5ed8bdd0046009c4db4bdd97b625ec016896497b70094015803112cd) (ReplayFast.packedGroup 6 0x96c1114d21809211241864319896e0c645f94c0d8afe15ea2bbc5770bf633c23afc97f0a05011602282d88b0318642c0475d809e3032193c46d069a0ecc19346df8ebe1b7c1e4875c9a3f05f42ac83eb014e0c4413f8417044134761f483eb1a37020c23f83429a33130c11146438056032417586550c85345e14c82d09a2b0fa46864d1385320b3a688c35517f10c6618c84da9a1f01bc1bd4c638136318a609c4e50a61256e68683a8918b150c1f9486592b6231443246559826038a1fac56d07ea150e32a84aa8a1b14342a18294918b078c462484187d2031406480c710b2210426683169a1b0bcc5fa4d0b849e067a427c84f014e20e2670c04f0625306602c8c1897fb15bc5fe4c0f851609fa108c0c7097208ec0738c0f0421268663a8464834701240d1498980ea0d3c670497d83aa26824bdc97d047208ec4bd497d92fa093c4c44d09880a0e32683c41b039d341614c8a429a07183c2ce4d018532073a67fc50f072533f623f834099f7048408a818099f3111c02081a299ef0a641114cf180ea11b46784cf5888a0c7c021830c8a4b093429281470cba16845f94c87888e321a679c445063e119a678c351065533be207840d06d20c5419fc015067d33b6016802712d90e7e41f885b19da0e7c42a4ced886e00d44338ced06a6338c336c66d17f133b643383b303ae32f2675c437006a067a64ec831108e10dc01a8253107e20ac06382371939083e21a84b9033e083c2e885b099d30d244334ce381a212ec1c645d38422174c2d642ff86a60bfa653c5550a9a14c24aec3b30719094e1298830921f0c84612425384a610dc218892684a7328c1298847006a215441580c912ba21b432f890f19392576129895c921f0b7c17082270486087c261890e92bb133c65183a88cd3113c673465f85be0b842618255043d196e02080608a4b12dc292425399c6211c17082df0cd2089c01a8253096b329c32f425385c20b7c3348257198e193c129895d096a06ec48b44b5896a196c0dd895892bb06ec4ae425385c20b7c3348253198e104420b8837034206f4673c4b108d1338e16f82e1108e00d4671864f198e19a425a822704a6178c2db863f10da210c672c4fd09b1338e415884719c600d42f185b90b42328c66a885499c7328c16f82e1044e087c26183a899c30ecc1964cdf863e330a66bc0af19530b8c102483799ae20dc6548cdf03aa078c4764cdf906e32a466b883b03ae219a66ec0630bf2119266dc0750655206e40d80290046211a40dc81b005e202a65ec83b197a214266cc44508c9335e41888c719ae077444d4cd7995220da66ac0c901cd334e0cf8c4905f5334620d81d0999f031c064889f194622e2666c245033d332e01482fd180e018a664c0fb024932a616f82e105c6072c65481c8924b249421584291155249649284371185331e16f82e101a60892662c0c701cd330e0218064998313f43ab4c5f98be118a65fc03518d731ac0cf4cbd85be0b8c65dc47f0106074265cc46f0b5d32de20a833e98c310ac63085e2996b009c2f14cb3886a08e40cf4cb1818e08dc5c74caf886a2572656c55502ea0e541e0445b88b601640d64cab8062090c5c74ca9882a00540d64ca78b76067a652c04f05dd328e16f82e101bb03742668224994300dc18248e385c612c410248978986087a41bc89711c6078c41b4b8f81ce2e3c2f1430f863e1114021830e993f00c464ec0e7171e067a63fc44f05dd31960cf84cb89b218fc2db44c78996131a295c5090a55186e04d8c648c2f062404c8c7f07ed182604c861b0c2e182431483670a7a319a64dc0650b7b16f40cf42f9808200a40328c0705f1326609f8519078114a62b38528992f027404f802098db13d41404c0b831231b22a1c5db0a851ff60c3812b0792291a3f3cc0b0ffa122c3f34c9589da14025d6ca330ca62eb41ab8bc681af036c06b818099270f441e983c50e3d09de16f81330301086e10d827684e3040c1384c91838204b2647c469037930260998c08991b313c09f8c3b055d315662a8c8b97ca02da644c0ef01f200820b2c165016d311e0c48c470171320664081390439321e02081a499030574640821e990b11f40e74c83830e3152640c4cb078131fe1b28c7d8c1218ba078c12f01e2055214ac209052919a6069821c8a530fcc33485288cd7159c335427189e209c2627c335078704f41e14607989e181a63dc5850c1931e609c81808afb0104223857c98ef17ec2bb4c7597d2179a60bc50f182d31ce2d28150987707340e4847f187531c630c862c98df2f9462b46218c4218aa636c099016d31ae62482fc98d304bc098802084ef09dc11041658b360592633c18907ed319624a8364898f131c2b04c63892a07b2630c46718bf2fa42d94c5d897216ba62dcb8d06e53166288853498af025c05b4c5587aa314e2b383f2985b143c616429783820a5a628c63b189f18641d74c4d8a1e312e09a8c168ce719cc25440fd81fa0552624c5bb0bdd311e5f283f6988b300c2cb4c4382f20492620cbe104fd30fe04d836697ff061c04383f517fe18bc0b0859b016d30f618484f102060eba600c48f180130ee09f83c2825b04b428682969873137c2984c37843209ea61ac10904fd30ce19783be986300541774c2d826a0f0a60cc45b05dd305e19783c297ff061c5ff4c158316)) (q (ReplayFast.packedGroup 6 0x2cc1f580b08167117423980b3071606d2059c0c9018e02cc29384cd076906d60da8441004e2e3a1c5c243080e06bc47281e3080906d62c184ba81670fa406280c9062e149a01fc0311a1500f622e843f088e111401e84410eba00fc1b180b3080e124c1d2892281671d74285403f888e111401e844108be236c0598243036a101a01ec445088e11742398445088e00fc49184710a3e0c84014845f0c3a110c1fc840107be08ec17e85e50bde183c2d18591076a345429380c90716038c1c6812b00790ed61f584d4807f111c22283970a4e24cc20083a507fe0324238851f064200a41fc82fd0bca183c1c683b5071617bc2c885a30c3a110c1ef80e3007b01a40328185007e00f42c083ae8927117c12280b288e3117430f8445088e11c41d0892288e3117c12780b288bf1114223843f08ba124c22f851f08e2236c0da844109f6187e1d1836289f71114223845f0a3e0fe401280b3033e16e42d08cd5072a149a22fc45f00660fe430f82fd0bde16ec27d461f888a111c24983210246110230ec3eb100e029c401445f888a111c1fc845d06c602cc1d28035124631ac1fc840108be31922c2c03101cd142e0da88da89f3192c24644d591ea029c46a4493888e111420384931a2a13e4220850b004a149c06484d48a4f0fac46f80a71261142e285845d076d142e2238445080e117449184fd0eae142c07d83628a1713e40708c2089f7067c05944f98926345422285831262046c1ff84f90192111c20383f907d6039c2cf85a10bd6197427d89230742147c5fc83451a1d13ee1fc840119c913e601880b28927124c05944d5888a111c1fc8401121e039c28f85a1074219746728922892710fc2388447088a101c24983ff11ea031c65544bb8362236a249c447088a11740708473808e1012238c3eb062111061f5881f014e2052203c3eb120a029c46b440587d6213a1f6cbe70b1102ce1f580b2876f0e941b143ab8b2217d21b2c04119350d8e023882e861706542128cb88203088415840d181a212ec2e94047861604040238d1d03ba2272192cc750e050c3629184d4861704044654145896e1362080c0471a3a078c0ea88ee819b0c8431340b3888e1114058c899014e22ca023c86507d6348c058888d110a225421380b3110200bc68885ef0b22011c44180a70b0621dc40780410a4d011e44a888d1102109c0178d110bca17c41a7807502de05dc0aa8047065a11cc238840706520ba41f4831b06c604043e4831b084e00bc68885e50616033416c410187060ea2066c10107fe109c0178d110bce2fa42f5862510020f7c1f4888705e62fd443c80cd028a13b43814145875a187c30c85850c7605141f683da808f0ffc213802f1a2217ac31f85e50aea0ba440083df07d20ecc1db888705e62fd443c819709720d9427c84fb0b5e11c4192863d0c3a10141d583ad0636011c186440587d61fb41e4871687ff0fac223844510ee029c44143658972136411c8874816722540598864822f1c4c1e487e8819f1c241e487d28167109c1ca8887096e033c44184450165033e1f58311087e02ce004846d112502c61d188251a4621941cc844105ca10a40178355016202cc49d8945096e2fe42f280cf0b5e064445b40cf87d6111c22288dd014e24ba059c355005e219421482e507320fac06780b3064218cc2f78591198624c405382f911bd033e1aa802f1312045c5fc40b38732046c41140b1873202c449d846d129902c620288251a4611041aa802f10ca10a41ef8bf90bca17bc307859507fe20244a2811b10420c84285838d000e001406580cf0cb2124c05983650162332a1b2cc7b06c902ce1aa802f028a02cc047465987d20fac3e3450b86420d54017842917f217942ba83eb0a1633d449780a705f22372285c32110120d541ef850b06be1f02285c4930a160d54017842917f217ac31f8405078e135427c84fb0c7218f4314865902be0fda32cc5e106c90e161c2830b05b1160e1f58ce087ff2094691844106aa00bc432842917f21794307840507660e3400283ff0b06046c41445838bde1644017852687ff1014691882508820d54017886508522fe42f2860f07660e3400285eb0c7e0ffc08d858309b2091443283e9023a206419087cc8b0710a45fc85ef0b2213f408e88190a4f0c8403245218132311a1ffc11b1a4620942208355005e21942148bf90bce2fa4409832107fe13f429043ff87fe119a290c11d11491106432891f125a110427e811d120500261d982e9131217f42c1857f0b5600241c6451f87d6111c22288d9014e2472220c92d0732248425b8865084e20141ef87ef127e23cc457819108820ffc23a88eb0a3e2fb432c451f89aa136428e8527044e345c4894441876612dc21382e9131217f42c1863f0afe16ac26a8387071a110422184450a3e14840808c50927f12dc671860f0cae136411c88ae8fdf24b41cc892107661fba3fac2e919c6034460647ef87d20fac3f787f5061203ec077811d123a1d5c4818d1f045e23ca491c3eb11ce029c49b490981a6088a412cd23127e21944ab8d250746248c1a5842717f2179c5f4882509fa0474484482590ca248c4128933084e119a412c32102362092692c02f0746248a499c3eb088e111447080a7126519ce2b686729a470e94691889299c70ecc6714d2383c621d212dc4c301a6) (ReplayFast.packedGroup 6 0x15a4633862d0c5e198c32884ff0a8212aa576c9b70476274a41ec83d15a101a600e834080cf01a4000806695af115c2b04ad58c3a11a20ccc19903f9285e0d78a1680a7014c1894719892215a438c4ad38212049255dc1bb03720492557c1990832104c6474a2d88c2140a3e4c5690f91285e0d881248c37139429b45e198c6186c0dac5e10b9903ae058886481cb10dc0da400381d6000c072465b804a196a292c02b0a49015606a8054942b10dc516495d8a222572289c495187d0e3e289838e93f70b2c604438585ce0e122e9c1970ba527e650f8a17063628523f1c1e315a5045e08b87e2921f076c4874987930e078c0ee8ad6930f27ec0eb89d883b7076c4c349a1967a268452c41db83ca076c0f089d0930f261c4eb81d713f1261e0f18986955301fc15280d902812a1e1e487888bd3188c2f44671886e00d466944a98ada19c42544a6b960628840ea8b52930f07740f28ad492d325a40ee81e3130d25be4b7831b12e926164c28966948f2f7c6154a3388562f62516c42f08522cf250cc42b086210dc5db49bb8972136a4d1c4b709b523162b688c492d325a40eb8966934307545b2497d92ee25f44cb498593b20c744ed497b8862067a4aec2c9055d255e51581e3161d243e5168b5503aa2c423e4c8d508c2150a38cc4610955157618e8a3c84e31bb4138871888e315ac3e4847088f305c40bc808517bd07462af855d08f20744487807b0301253609a8c148ca728cc5d6865306b20d545d749458092069215cc0ff02b50ade15b82b90e0115264408549092d24fe1e386f892772a3c5b4823715f11d7e2b584ed0ebd216642c86c081e703cc60e45818ace16022a4c5510a9230e2487c07f121d128e20c841d094524ce1e4879492630d2c554492f94ea08ec57a47b187921ec248fc2391515244e04f805a890b12143cd490f88f20742486c43b089523de229831091eb006400a800d03562f8402d47e18e020f243d9420984e208243be43d787ae0f3c3f048ef81b20a6c10e45a980fe0602081c1030b5123ae0cd819d0d322084345452b83ba14aa473c015062916a61e4812b0b51177e23c81ca8527061c09488d50bbe0a4a472c3d30cc1149e20b841b094503460cb80d0893f06640ce827c8897112c234449d893e12721c7c38f0a4d238658f831d1631237e0c386a891a7023446948dd80f607321b3c09b02060c24278836691b70324179488189c612ea41cc29903950eae1f183aa8c0f15ac1fb450d861e135418f8814875b040c1d644cd847226ea1d5c2db0a190c3e26688390c0e2cfa031c043061e0eac031481591022052303c23b049e2bca1b3c60706cd162e04683d311b515ce2c5857291b7061c46cc2bb17ed235e18484d491ab15b41fb4839899a29ca26ac4d51071234e0c383d30582291a37ec2c10df92276190831f162916f62de8060912b00d45fc45f9808617e466c48939716288450a83491431223652c8977063e28fa443c9b3176e0c745e041a38892068a442cbc914b20d2c5db480f81b2203a440c97b130a08dc4d148798532099243bc29905a9216635882850d5d213e12c8cf6907b08ec5304839964629ac11d8aec905f2c6c4f2834b165520a62b5875e904b121c3ce47c5890e12243e24821827e0ac240ac97b1331203e14d82229013010c6654807853e073a402c31f06422eaa2fcc5f900c5200e06b8316900303ec133475f8ebe0fda3fac1a70c751fbe27785028fd300a40318c070c4d1f264bf83f68f8f1f1c58b835113b11f1e1ab834913b91f065dd8bcb069629723aec1e919f10bee4d082fa81a30bac0684717832e1fd21b5c47706d51c4e2138ce4873f094c1cf430d885a0c32107c239041d14962168524843700c4658405580aa086a381c519191911ce1e48472871700c41c5465985be2ff231ec02f1a2118ee0848c0e8c6700d467642e585ca18ca066c42901991876225844d0ac116061f98c7d06cd149e09a83c08a3f015c189450b82e205a40aa44fb88ee0d0a274c0530301135626a8239046e2aba26aca87049e2dda266c4cd16fa093c54444cd847208dc55d439f873e211a260c4c7044502861f580a10301127624e8420897715242a8853089270fa463c43f5891e0fd2239c12b030e0542238c56b1929117e127823b1141110e064895c8883095411044058192031c47b43ff87d2130418b41b58192327a058c3a1016206d449543f9898613a2179c03117de067a0dac0b1074222bc0f1884a816734740eb883c816311741db81b5016602c418d84290066032417e85ef0b4616ec1c582f301c50ed614c825a85e720d40a488c0836b0bcc0da884503c62432179c835114a02c418d842908ba011c01582fd0bde16440918cc3102502ce1cb80b310b20bcc22e8047005602c418d842905fa17bc2dd802b11760e2e121819e85e706bc48341b5835e02ce22e80b3008e20e2059c8e105e6237c1da88d9036a02c418d842905fa17942f8860f071620e41ef88dd1a3a02cc46943df876634244c443b585e6237c070803d02de05dc1d088e711c2109c25b883902aa05241da835d11ba23942368008876b238447385530a96239429883590a461c52179c0b1072a2364214831b072a23641f482f317ea23541c5839711ce08ec612438b87d2032406388df1a1a23520dac035113102ce0ea88988163))) (q (q (ReplayFast.packedGroup 6 0xfa43c987950e9619fc3cd8769059615ac27683ab0ef51a0e0bb8c148cfb19f4340c28907d224ca33fc79d078e1e5233ec2890de519ee3328715078e1c3a33cc3eb06f119961e483d50fc9117e22f88fd046e2342318c28907d20fac3ed87dd07921c3219ec14b12290cee06388f285130fac1f4828906760cf22f0c42708562342144c289067b0cf4435834f12850cf61ac834d10a50a2620783e907d60cf414484f1801e0c12144c28912560d64425428986a60d54435428184fe0a041448222875b13c41d645db925e093c48f45cd9396093c4f245cb94ba07545b345a78dc60f3c3b24507810e315200ec9d5003a288a255c24f150104a656881dd15e9007e0ee8b40803b08e450240138cf61a8c34d81290332007c00c801d00261a741ba8b4f0d210a5e2b684aa825319ec09485070d361a040c48199052e021c62b859b0c5e320c34f868b0a2223aa29dc5a516450a5e0c482a90566066404385a718ad04a62f0850705520acc0cc86790cfa19fc0c381290382318c2e685cb0c62176c14b853b07ed178628381990bc21a9434181c1030a021c6318c4518ad17862838695033207045f680870d01141e33d850705520acc0cc86950d3e0b2c34581c10bc2318c19185cb185a176c64886988a0f066434d83e10ace1a54283849503320b7434b869d09da19943034c3d82ea05b40aa44e9826a2f8a02bc05709d130e661281548cab04cc32a43b9962608ec57440a981520082095c12b030e0ee2333c1890ccd0006000800501cd30a639487490e9a1d0c1b3874e95af1e7c39c876d06ce1e9a373c6d90dce1bd41b386f688a7114c56b45f38be6068a176c1b303f901a6176806896af0bb45ab48c185da2302612c2ed18d1303e1768c40948f0bb4523447985da11e22a4c2ed0a9123d617688f4893b0bb424e4c0985da325a603c2ed1911125e176849697c30bb45f04bdf85da2f7a010c2ed00411086176842095db2bb44f349e983ae078c4f44abf939e077455f45d3818e12e42e94bfd968607544f94235856608d21c8c56907212fde28785308a1310ac666449988560e2a10ac10b0429028e17681e90332028a031c31f00c50aa62848499056a1a1c30d82a8893306740cd82a909321a2a351c19903d20812154c2a90a111a1610186a28a13066c48742a98d3e06740cd82c517ee0aa434045078a0a141c28488ea83331a140ff8685033208041bf4b17962e0b3a07fc0ff02a92fde34f82bd0d15066605584a103312ec61ba82048fab03ec13247cb85da01bc52345c3863a00a413589450b86163c66147078faa1c1c1e787ca96c7306458dcb1b18691956165815685fb00cc064865505f92d760c381850d7d285621982fc92fb285464f437d86be0df24b4c96912f928ee1908b5c8f831f046148bb106a228ea2b9c57300c92d3e0c48607011631ba53fc2cb0ade316253dca6114f608e453f466d969e08e45b141ad835a06f21a3c035086e0d1c3368ce2855304cc154407797ee2c52022c077008918861108269034909f6109827d04f6153c310494588922512546c54f0a651a4e0c480b687e70624178cc8b07e50bb617682f106be194c3494a2d951a28b22d3c5a708e52bc659d8af1045e2bfa470c8e114ad2fde317859b18152fd60c480b917df166c3178b148c130c243048c3c97db302c6228c628a7302ac29c4baf840207325bccab716f208ec5eb487990f2099a417c18b04ed1f1e3e3882e96eb2a84588824f175108d611a824b145908d65ba8a77046a298a5bac233049a2bda58dc45719490d2e1ab834b128119ae1ea81870cd528661ae8b74930f0d8419544c98992261a50aca19142a2c6c2128b18975b29cc1198af285f710a422382fa975710dc65f4675813219d463e8b148c0f0624303432586420c940664987930e2c721bdc37b171f080c1bc4b8b86d2029a5bec08308fe07325bbc417082211a25baccef06d20c14006800f196e0c525b8c5a100052d6e2ba8cf4951b08e4125824f150528b6516823704922dc2516caa304622a32377c087016d0e462768a2c856f1b7415b86ee82bf131c11240bb82720e441df40b5816a057c05d462182e20ab21dcc3f30c420ee2081c56b02052aae2148321199516a60e4807b0b51280624885438ada150c58a46918d261a44010439f873e20c20e9c9e503a6280251cc419082611a24d1c1e513a9261e2648b75046e2aaa217c42f085210cc5ec4927882a103c23441998336066210ac21504f5230663481529157261c5ad8b1b03aa28e2423c8471156078c4934465888e11921b3c49506cd01ce0ca807305b1217e42f88c092ab12c41bf485f90be078c4aa44b5886a12d44d14b69896e0e32294c3d5030e14a25b2c44f06212d5e09e8b5696b304fc28c82ac96af04e4010406980d2108231ec4330c791c4e123871291170e8c4454b55849e32d25a9cd0317e52a1625b83e307ca0e1a506c3e307c2148c1ec438987c60f940648388865b11b419643af91aa31c41d7499b810633f2028c05103591326264824f04722a124c7cb5716b20c7c4cd48e193c208e4506489d931e22744704aeb82460474286498f932a263418d898e94d30a8464244c994d208ec57544c5898e087a25fc4c9098a158225ec4bf097a1582591c185058a021c0a84b178a220ac20f7c09b03dd2c562b68c6689ff) (ReplayFast.packedGroup 6 0x5e407681248d1726945c0831d170502b603d80ac8d07221c40289ab063626b2340c98f0d0228ec4ce468186360c744cf467d811a022c355467b810e1bc232ec1110232060232cc4fd14ad055e0b9816b02ad189e31386f08bf30c7c2fc463b950e1bc231bcb89049e2a3a313c2c50f21188658783211315187e1278a2e8c3b093c25a460b8082111c66e45fb8226047c0c045ed848e2c4a2f0c9e309fa279a2e6cc25030116be2d789e5084a278a2d7c42b086229620c6c18d0b5304cc0aa45a782e605e406f45a3850a1db22c2c2d710ee099201fc435007d160e29184b4899712dc26545618b9a297217bc2f7044103fe16880ff05a90eee1dd856089a313442c18a3f03aa2d7a2c1c1d703c627f22b0c47b06850cb6216846d05d20ecc25b8637081617ec2bf832c8ab330240108317066b2d5c19a808485a7068c29882df05a5152e4ea8aff0292299228bc335077d13464ed8b2103ba2b62263cadf13c2077459c44c586ba11e2260c3d5078e1c1225fc13b026e0082200c40109a2118a25ec0810681119e0b58c4288bf0b84084818081ef063413b40ed81da03dc05143b9945a0ee45334455827e290a229c0a303f910de0f88b7c8853010c18f802500c9101e03f818080af1f143e1848b0fb100f601e8056880b00f422943ff807a13121f5c03d105d0fa601e8cfa876f00f42d4415f807a057a1b2c03d09810d8e01e8ad4867b00f425f4325807a12f2028c03d00a1043e01e810e862b00f430e42f9807a196217bc03d098d09de01e827681af00f406b404d807a0132144c03d08a9070e01e8516834700f42b04181807a06020bec03d097e200a0bbc03d00ae0c520b7cc930cf503ae261884e816711242d740b1804e3182024c02706c9011e00d81ce807b217c05983a101620bdc01e817710ca02cc0758047043623c4070842b07d2343448380c9193e182c2ac817d034209fc2618227043e0a6447482eb006205bc40c819105120d1448188950b0617942f7890517ce01240d181c30015011e17b80b102ee011c42242f782ee02cc1db80b10ab205f40bb80b301d6068413f8865007a10ac1c58243193e16e406285a107fe101419e84c30b0902ce0bb80b2807b00f40bb88650162229445783a111a2152c41a804702921c4c1238b710cb900f60b7817710ca0a241a28429007a00cc40983250b0622cc18d82f70bda0be2192c177076d00f60bb8865085205bc144834517f217ac31f88130b0622cc18d82f901d60e9401e42f9816222940bb886507d2234427e854b0f9a1f4c1e38ba2807b02c4452816f102605dc432842905120d145fc85e717d217bc2d185e517ce00f423384fd0b0623444598397128a0a142f0416f82ee05bc1b1886501620a241a283a3064a240c19082e500520be42f78437080d0c960bb816f06c603ec1d183a510ca00f4144834507d6117c27e8245064a22ba22fc17702de0d8c1d183a510ca0a241a2892d06420b9401482f90bde248c21bc59119850fae0bb88650eae13f449688d106422eaa0b7c0e102de05f402e80b102490f7e0d081bc82ef05dc0b7817d074602c40dd8124867717c430783de82ef06ec0bb881d0c3e0e944968399124202c448183e901ea03ec4578027048a12d42d383d5078e1b820bbc61f023605dc21b881308660cec144834507d6010c18e87e9015e255221bc1770c3e0e9446841778c42187c1d28289068a10dc0bb824508bd188630f80b10c42046c40c462185120d1419d831d0c3e0e9405889110866189c2f785910052330c19d45858b0a031420282590441187e0be816f1575182e305861f10f608f443f461f84860924480460b914a21d411f88a8867b161400180c90679178645d8cd510e90cee2f088b30bc22474058890505120d1421b803517f217bc2dd838b02ee220c12283a5126d0bf621b824302ed095621b822b02ed02c60d781230162204c44c833b05120d141d088af04aa1a044324255915e22644098289068a1784459831d05f102c605881b910c902c619d83a104aa187c215833b01620a241a283970246182c17c882305fa0524406460b8676048c1cb82550c3e00c40588921103a032402080650b1a167c07181491095095630f833b0ab20fac091821b0c42182c40e825509860c7c48e8313002e18ec1104621885602c401e8289068a0fac18d889502ee0c842f28227103e205c5f38313098600ec00b86208c3f11741db833a819f033c3e6460b915e086c479432d865a001c5b445e187d62d922a9c435047226ea2a5c4b709721a0c45d433b837202ca0bbc895189233aa059c8650bc205bc0bb80b3067620d4023814901c2055446882890aa6152c1f4839506ba19f429888cb0a461c7a19dc33b08bf21c40f1896286770cec30f824f1082327a19dc047029200b4127819f05e72dc42dc40b390ca178430580b3125a212c023814901c2093c1d482f31a2a0cea059c60b10ca1784144834507d222542f785bb19d602cc438804701c2256c22f40b3849e011c059460b91a222bc41a804701c2182c1d486839a2a2282340c32105f10eae675843718922252059c28906be02cc435428985120eac3cb467d916e0ecc45d467992661bca318c6cb078e1b1a1d5c3ab0d0219e434182890c62125410086da875719f41f58d0f02de05dc07a815718420a3414582b30512)) (q (ReplayFast.packedGroup 6 0x19fc1e883c485ef1fec17b46cd810e1c9a364c2c110f518c61f083e507ce1fb21ebc5270dc50f1633f83c50f650f2e454875282df0f5c0b787110e460f2c38d45ed8bda1b3436786c88bdb17b431846cf87961b422f6c3d1078a1b3a087c10f180d169e0fe85a708a5090645085ed048208f459d48b3916621ec0a488b68df31bec1e286f8916f08dc50348b3961a08dc5b64517849624245b5432d869a0cb21ebc51707ad208603f882085db02ac17643bb81020eea344c01304061a22342c68500251d8e2a387628ba708ec2e948238c7e0fea0a5c8af029a052c4de47a590461e923c0c1af0fca0812161c2b505861e02457ca8f170a0524509489b834e081215dc2bb0e8d07ee0fd82048c6f0a2c56945ed961a09145d2424d96b61792125c24b113609342f68a66849b090411f8a76849718dc1258b05049a2992454c1890d5d1fe639083cd0ff122960c488de91432e5c5c2471d87a60f1438e489b848608f41228aa2913323d401047eb81aa08721ebc3d70fd51b8654e8b0d049e2e92293c6df078a0f4c37041d183a20dca217c527085e2c742138b18912b2e741d58b0c903309d414e81a28ff70b7c10e47eb8fd60f343fd405b80b60082387c5331031132638784c8910f11843aa487f90fe0ea2054c0a50151220e2a38a8c907b2594157883d06422ad40a38a528a4f10bc21a842b17710abe4d38b9d06422e82155c135077d087e155821f0a4e0ffa155c2af055605cc293884e90ff057411a487b961a299c0a489d6854f03d460e415f961a090c54e404788fa0a9c023815e878f2df4233837282830f1c00a8017028121de5be86528f8b1f143d245078312141a43ac3ed0ea5136e24584da807b00f40c0807b0041016e5ef805a90e32f7c60e46958d2a1d22203c07b080d03b607681fc89f313e42da486b81a60d92362c67d0d890cfe1888313082a0cfa33dc67b0d6921961008b7c8be717cc690408582f2021242fc08b011a1aa23bdc73303821dea42dca29144a2e7c1ac8b9c90a712c40de47cf8f9e099a210c4df09c610823f4c0a70fd1213e06a82208cdb07543364705889e1c12412cadd13be077459947e98622147c22b827e8fcb12843f2420d818e08323f2c0ab03f91dfe0d1840509ed007e4f3801f15c9135e26b877f0fd22c0a26ec8250f3105060a0803c89af1dfc3f289a287f713741fd84d68c6f18dc57c484b81aa088a3bfca1315f2078c5c340d781ae0ea215fc6ff0efe0afc3de483594f620d411b824f16a121160ef8a588a37255c5d343c78a360bba1dcc7910f160f1c3c441db886a2f620e9c1db03a508d611a83b8908308c4587483d907a28d40a589c0907b05340a38aa68a37146c20244f5833a309206cc55709e9035606a80d8906b20f457246ab893a0dca352c6a50d560d441ab8aa4905f29b4596823b15dd0c2e25c830a88f70d0423bc47708f51f163e28823858a1d6236dc2e10db520861528cd104491c56133871504c9207e1bc8373103b266c5ac8cba846320741248231151120765b78237153d1006213840082570f24095428182120a02022c2e70089199615488c08a2f0f4c33242ed89420bb2220c4c3088104f609e85168217042c61b428983420a22125c24904962a52087c07b00fe043a39bc7370ebe1cf240cc79d07aa1bca24fc49f181d1da63a5879b050a1da2403cb65100d036606c8180902f205c1a9835510cd205e4a8835710b5040600d813b0201204e39e87018ee21eac1b387a28a670f441e9870085930b242888532901b15bc29a48079226301a3e7c2650592089207bc2d701ee0b42299c4e50a651c2e58b82d68e0f30944034289906e0a220e1c415083613dc0e142db882a0bba081c2db0136040a260c70709821c2c1e487ce8f5b2d5c1df408582e202145f047a58f8a1b7215dc2bb0db90aae157813705ee0aaa1cfc39f193912f65ab84bc8ee71e443d287730f5a0d9c39f45bd804e16f2404cbfd15990fe60eb81e313fd076612c83f883a7243c0e981d903be2b8a403c4bf05a9201623e81ca900707740f1889a8fd3077c51047e583c2078c50947e393c6077457047dd973e26a41908ba68d03157434081dd0d051f6e53587db03ba1f8a3edc9d503ae27da278c1cb0392103c27841778e1a1f6c16f84050fb60a7c0bb42b7856e0b1415d87808fb7072c0e4841511cd1f663c882bd0ef114ce2b785328a8b33642a289448f8b0b0416187008f870a34132479580fe201a3b1c4f7067b0c9419e4761803607223a2c16d02f60492396c07f039d1cae2b485028e3f1cac3a2876106ce1d8a264c4d50992205440484d509920c7440a46f78dba1bd446b86f68e2b084c16a44f58a9e13d234bc697076d1c4e1ea893e81af035c18b470d88fa1c3227ac48109e9146628c88208c131cb430487368e1f10bc264470d8542072a090c121023a0552269c7910e92134c3c74705807a0bba028c28900a11b6e27a81a28d8f2c14573823b14c91576363896f06421572365c08d07a62382363ca31146e0c7c4b645a3851a03b21f6c5a30f6d01961f68064867b0cf41d4469d882a1a72355c93115611a964e089cb0692270a27ac4f509e61082351c1cf0d3f106c112447b88f6068a34ec41b09ed1a6e264881506420c3a34cc29f059d1a5e14f81808d2b1d9c142878e8d23029c34140ed82d6) (ReplayFast.packedGroup 6 0x632034c231175a2102006c0c10019015e45581db12d2134412682e4807b30640fe87e511ed003608e800c8033006451b8a5906a6294a00cc019176e0d545ea401986b20d5c5d9400d851a003420c801905de080c51c82a9083e0674209841d0336000438582cf027e0a2c01e806900a3194c3408782807b107c20c84f7033207a4154819d03361c2c16782a302ea0b5c00c82ef040628e40008377094600f429781a2801b0a3402b8397031e00340dc811500020a2c0ff8a1700a2063c09b80a10a9a155432f83c10a6a05bc38d4137859e0b7c05040518072080c1bc8051026e05d40b981ac826f04dc0e9881d0ca61d2a09bc1d3103a01fc15d86530f0604dc16086f2826f0abc1a386790e2101460ba82cf05ae14b409b813b09be138c2978021093a014202bc00d00ad028610180a106f106360ba8173059e1a5c09b813b01b600ec01040db9156076c555896880af04540dc828b01b600041d4815d031e080c5c780a10ab615342af855505a6065402b40db800207fc0c78203075206e4145811501b621fc1e6805681b7036c0ba8173051605741678697027e04ec18b841b0682194c3c1869b04690036145800d06ee04540008039031e07fc50b80bf031a197c0d6c0d5088106361af8b7d03a61c2c1dd808102ea0b3c16b813f026e137c29784fb004201463bf8912801b06e4145811506ee00040068313007b07fc05783a902ba1324614400d831e285c0ff8377000200e400b89130622105c11083a9062e00f4167887f185100060c78001001a030407a850b00a10036060800c80a30e8c092400d8746003400083a1072a0144125853704ce080c2338c2b020e063c5698c230e8a07fc0818121109e06341c98c9909e2074a0c6c1d30f4a207c486871280a3080c000800d06f20e541d0805080ab076c4b4831f09a1014610184671856041c082818f15a6308c3a281ff020601543e181210f9e08942b8829d00a206f421d83628243105c20884690359015616b82cf09762b6c1b9899b0e16213c02a84170822323a081c70500df30640de400d86ee00041d0818f074630ac5698105001a06741fc81ff00ce092c133806280cf0a6434f8838801b00041d1835d18460e541df818f15a60ddc18183a104ca00345b5806383fe30a2006cbdb04ca30ac28f818f15a6308c10181ff155e1c2c16b82cf0f960a8429880710ac630a4006845d00c60ab403383ed0dee0f5c1e482850ed5019e14b8ad680c72bc447081e316f1003613280af102a0c3c26a850d00ce0fbc2fc80630d2a162437c85750c7633d45c887890d1a0e12000c06f0002040c07a818f02b604840c6825102e605d414587ea8003000408180f509d20e84101812102e60de40ad81b9026205d40c68115031e0c1400681c105b608d4146874885b705d40b986970f2a266c16d8538846b0a3411a41c184060de41b081b9022a063c057830f102a0e4403381ff0b121a5c2ba8cf509aa28640e04391822a06e40c78aeb143207fc34b81c0860b080c1bc818d060a103c1a081cf07220a340ff81c10e910e4610181af0fca0a340e082358eae221c0ed41c1906a08d43bd805915da0d3c417405983aa075c2b04001820603d41d0818f06060ddc0ad8c15031a142c07883950002094427a8223035e105c1888912800303d40ad8c15037204c40ba8173031e03c4285818d06ee063c000828d03fe1d2434b88350e6207043bc4001815e06bc02c80210626066c2868001051a1d5c230868880b306bc489820300b20c4447b841518da073c2d3828d07221d5c38f846103b50e461018391061d10961f78b3d085a2cfa1f7c42b084e10945a043cd8a6e1e921c9c527079a1b7a15dcc991486073c28a8392855b18ec3c54103823a040a11ac8e10cda131a081c203037202fc1468395022a0a0c1d0828b03fe040c11a85370f8a015e29b82ad00ae2dd43a442ad8a6e0ab438786e11742221c3ab42ad8fce2dd43a9423587420e54081818f06ee14dc3e282ad0e92074c11a86e10e3a32b426042ad8a6e1f1410182ad046a2dd437082bb0cfe1c0c64042bb8576255c24384610ffd0ab610187570a36118438f4103831e080c16b82cf05be144464c81810d2e0ab41bb85310ac60fbc0ed846f0ece1bc4398878f0f0e1e24081878488df1f4c37187d087df2b5c14b83918722118440943918f421cec3b783670f510aee3f887410eee0d9c3fb42ad91de0b3c16b85110a62158c15687490f061e2c36586f0855b0ab428183ef0c5a198c15d883511c207745bc42bb8eae1d541c8874e855b1d4c18787b508c21eda14bc6e7030e0a5c3808736833f07944f14195846a0ab415d400197b6067c59e8ae1163e2cfc5798acb132a11bc0ca82e7089210b425c80010b55067e0cf85b9000226cc0f1897487f30c0c26241db9342076c3f140018b42163c030804300022ab20edc3f91341067e0cf897b03b51c760c080d510411c6e45e88f91112086c4a74713961a2db454e821b17411be63db86e388c21e2a1ebc7b10dfd0f361eb83cd0ec91a7638e81168a0719e41e986f8852f0fdc3af862d0c5e198c32887ef0a061dd42a0829688f704c45c6869d08f51b460bc80df0151146629b82cf0a2214c201ec2df027e00f428c46cf96fa074a364c1d7140519fe38987e0868f22cc3648a9715362a641a38a82878b)))) (q (q (q (ReplayFast.packedGroup 6 0x6b45f180250aaa0b7c2a6853105aa04ec0a68918804b00940d6882a804b06ec40588e3015e20dc01281590372210c32d858d0b3e039c1218830835b0e8c0024159818e032441f8ca310a9012617480750aed001e035806d00410016003800510c6001400381ac800b00140db8159009220440d2c1e3104d05660028049036e202a002c0051086001445181e312150016002800102b2211c65481a5102e046c0f182fd111d069601784a5106e0b7c17188c706ae0bec18d88b1194a338420a837505c900161cf8831000a09144364005906e111c4238253073e20c401a85e30b6221b441f8be704d60012024c847000e20dc49281a504a60e7c418886310da20fc1908239009106960008847000e24940d68ca9106e0c8401484a5034a022c305420f84ba21ca0d6c8c303c625620acc00707be20da0a9c1e5029b078c453413b85be05b40ba815304ce0ada003c1ad027606e4451820f000e2ddc453883702f60b7c0b6817505c20b8c0ac88bd029a000455d8cc7113e09ac37486eb0dca1a9c36b86ed052230442e48718841f20c409dc007106e0b8409d839f10da094c41f82390372210c131817784d61d0a09dc00703c6077c48c4007835a001c41882df05c6231c40189270395001e0dc81bb108e0b7c17082e3000e078c0ea890b11da32ec0e4813b0036019c12a88fa800f206c42388370a9a05b4171839f10da210c1298867101620fc12081d704d6170c2d8883b197a083c42685f1069211b4003898702ed0b960e582e310061dec47642db89fa33ca0d2c32105f502ce17380b280b320d402c801f15da07742ed409d92ce02744cb4005841e00140d240d193c603441d189c885a710dc0ed40d18586286451e82e708620b0c24181e103b628ac5218b7d051e0a640f88a0f13e208dc22485d301a2296c1cd8a4c85870b0c1a8834d14a50b0e522835917890af625783808577093c21684b717e2183c32b84da84ff05cc13f40f981f230ea0d6c1bb035905ae00088a481fb05ac07e80a8856b0ad4096414b880e07320a3c14b115e28740a38a90856308f433842af831630e2156c78f0ad61e2a06ec26510f20372154cabd139a078c53b42a3845608c2029c17302d6055201ecc190fca014c01e410d821a09ea150c00119510a761618759057a1d1a14dc1f103790a5e0ed84d1063622aa13fc17102ea1a5a0e2c1c503c607844f541c5968e077c4f9400f8036003c0e2845281b30ef412388230bd5021604280d904fd093621c8468848310d40138ccc846b009430e423195ee28440f18b7e810302042fd41fd90a60e020d4c205035207f20fbc1f70379087e2f48bf8822f287452b824513c103060608116838306245ee41ad837206b20aec15d193232020d6c1b310a5063e349859b0c5e181a0c6c447065905be4dc89cb03ae26da09dc34b19d22142092c4e517ed01be63f806e82432f9405a4115834609d41ff410782e61b42081ca4306bd04061d1835e81f311f40e640f1937e187c4eb40ef8a8220a206dc7bd058a1bfa060c69d0ff102f620282ee814325fc395409f8bb62dfc5a08237157902760f2898a80a325a4455832103b500ee03f80d5054a1a8a006c07f054a341c42540018182000400680f5031e142c55d4001801a03d40c78637001a03d40c780010a160492000c28d022a003407a8001007213a40c780af017e0fac01d866501ee03c460a8c39187a0874098819b0832107c34382ef09ee1324297852d03460dac1af80508077003408a80bf07d607fc01d80150392000405780da808f0b04378400d801a0284154804702f2027404f8c07017a30aa031c39701bd011e060800d01f203ec3a2818f00c6117c05082a90002080c0ff81010ae203bc1bc8801072e1384273849d02060d8c130804703a5040e1bc81030c4e041c5be83690d01041e32983bf0f361e640b78461107a2f545e68ab514a6190c5d9410390b61e0c26e87dc820303e4050861a81f307fc0c7806308be02840068001020203be0ff80a100021b3c1af4063800200340508c2301f603e407783a500c6080c29b85710552040c1bc8c23074a14dc07c80fb0552041c6038b57027602040b782b70ca6090444a4107984605d40d588f513020dbc43582a503a5040e1bb835f0fd2020444c4063840614dc2b881ff00c6040626b81d310ee1da2031c1ff02ea063c101837706be0eec0318b7d043e2daa06bc71505ad02860608203001a040455780fb1856041c08284670e8a063c2e281ff01420004081812101ae019c5be87d509ce0d7c355837881af00341018101155e03ec00080390f96063c2e281ff1856041c09087450142040c233822708f206341bc833901ae13940b788ab098e2eac0cac96911560c74268418d8002003408080fb007230ac1018aaf0f96063c2e281ff020e0484050810508ce089c159834506ee156419a83a9099e139412c80ff056214140c684c111560eac263418d95ae1dcc29486e6826f091c660410182020b3c16f80a1017e1972080c2d7059e144416f81ff01420034000818f040630ac2338ad30072041c0818aaf0242291c080808306be0de41b9888109390286060800d184603ec0b880010406028451c892703661a64167813f053604ec4c0880706ee0d0432987690fb502860068c2301f203ec0b88001031e080c0578aaf03fe) (ReplayFast.packedGroup 6 0x26d406189b083fb091415141fb93d220220c6c18d13aa0e5401a818d143a286c06183a1035506361ca8035031a0d14650843d035607ec581835915fd07ee0f181fb172506361d081fd036206ec0d5821906ba08140f18aff16022b0c57d8193031908660fe81ab085a00d40158ca10822081429281e315fe152c57c85230de60c641138081101e3052102c1e315f907f601a8b93074206ac0fdcb9501862c0a0d5cb051446078c5cd4035937a2a4c0f18a64805f12c41264029805e00a401a8966821b06ac08641f9810e1ada0e8c305159a079456241a99832214a090c1210c0d068e2578180833b25dc4b381e112d505d616382b88097012c1b94165886200fc29184f882bb0e845eb40c38062030a0a5c9e5139629745ed80c3149d03ae5958ab1018700fc2dc85a10b62183c12784b517e20f3c5f940bf848605d202bc16503a2006c12d80d4809b0bb452185388023000402b84c304b2203c29780bf009a004468c80eb0186057417a827902960dfc036885282971f940a540bf802e096468982cf09c602fa0aec557095e07e461a40c385c208a425781fa817f015c2618259101e14bc296819d06f60af41c082f50db60b84240827906da0c7202bc4c304b2088400880bf009a015c1bd40bf818602fc06a4057833a130c271849d05ea096444b82990c9e0e84407852f0a5a015c1148253047e0a240fe405786c20dc41b68653090210840d1876900ae06dc3ed404d89c60674261852d0a5e0e841af815d055e013424b837e809b096400b82cf07420d7c297815d033a14b436d833705ea09d42618259101e0e5c56d82af1a360a4410c845300420814429811f009905761d0835f098609640ce864f112e08840ae829900360dac17a833506620db41ba81a908410cd61af801b06d60d0c20a8252852314bc296819d051209e41488420855f127419886da84b707cc0e44017866a130c16682cb0446004400b825b033a0aba079c16d01e50cd61d2815a856b1de415a8788865b0004102416583ea177a0abcc1f08b2055c0b6407d80fa059217fc07d0c710bd6297852d03010aee0c581550a1605cc0b68c2285432d7433d87910d6a320c283862b02c231ca10fc78b0de20f543c8407d80fa087c17a835f00fa0d1415d407d80fa0a8215dc3e307ca0f8431887df065e1fca03ec21f00fa0d5c1aa8952843f087c19a807d80fa0aec1d2882c857701f415d85e50c1e0e241cb88568577087c424803310ba0bfc434421f874201f615d821f00fa0e5442b407d85760cb4416807d07c62fc430a85bb007e20ca196c3a3043f0aec42482bb043e00d4419421f80fa10cc15d886910ba0d4c10f8a0c85770aec03e833d005e10b41ab8bf90bd6189419f42bb865a0e541a3833d00fa0aec49c8a850c22188c19c893c85770cb419e807d07c60f941f0835d0fbe0d644a388bf0576222a19fc339067d0cb6196833c868f01f419e835107ce33c42fe8625141a0cfe0f188be867b0cf449483a3112200ac4a981490746224403e83951192252c1278b5315090cf603e833d12962a142bf85eb0c7a254a19ec95300fa0f8c1f0863d06aa17ac31283db02920e64448433986b2283219ac929065b078c4564325886628542bc863480fb258419288ce800b01f4002432583c621ba150c3e50f2509de13b82a0863b08fc429431789fa317c28441538a72054a0b6c001002601b4035816c862b121c2544305838a273a08ac299022907e60fc820483bb05bc0ee81e314c10bee4f3814916750b96597814914dd02063638081055208dc1184081847212aa002c00501010b8e0028406822b001408a40bd800a02f201dc00500750036002800c85c3001440c42df800a11ea087c005021d05060028140856f00143bf42a1800a212a14ec0050e09035600280d48523001423b425d800a1a5a12ac0050679094e00287628483001432e423f800a17ea0bec00502f908a600283e8841f00141db41d1800a0d920d6c0050649069600284928347001418a404d800a01320c0c005034505fe002818082f70cbc29c4175848a0aa2077c7c908c203ba0b6c005031617320acc369067d054e65d81d0829b299c55081e3137d011e023874882970ddc5d8413b8276052c58981e31751052e0ef81e5168104ee4f38a5d03c228ba07fc005029503de11e8229047e298a073c06b00da12fa012c4990b6e18fc12184fd0a460fea002c0e7000a0b7c0b6817507420e8c012826701ee03fa012c00507460e84073802505be03dc168829d123621f447f8137122d03de00283a1194d039e07380f70276257c0f1886c827706dc07b813b034a202a09dc0f7004e20dc020814d02a6038412785bd19ae04ec0f1824f02b2327a0a9c0f7004e0a8407b8005074620ac0f1813a81ef06dc41888cd004a230c2138837088e00140c9817b0aaa05fc2a688110046231c29888bd06b2148c0d684a50f3a0d7445a82e908da01d419688b91946227c25c857d02a6333c654820f01ed06b61ac82df05c606b445a8cbb100506b623682e9004a230c2138837088e064c196852311721234651864918ba227a0a6c025085632ba09dc4a5004a001441b819310ce2564413888f12be0fbc020803f0b6216cc5f48465063e24d450c894105d201d416c80c7019223ec6518948804b06e401280e787420012012c8e302ea)) (q (ReplayFast.packedGroup 6 0x60439083ed028d07962728217057d060621c802f089a0e5c258824d074a000400981b90376119c22583a102f600e45ef845100b6308c06f81d9040e2aec0c18871093e0a545bb8c2f112e14440c0856307ee18b431785d50ca207940a3827083cb0a543ab815f03760004258824d087200bc22683a50372119c22583a102f600e4228849f08ba088c11e84a703ca26120afc439005e11341cb84b1049a0e940008013037206ec233844b00e60e840bd803917be114402d8c2301be07641af837f065e21c424f82950d160a4402682170eae21d41eb815e852b06ec2588001002601cc1cb83a106be0dfc126836d0872112c0bd802f089a0e9422881b90072127c5ef8c2300b6037c0ec84d70962093400084cf08ba0a44026821710b2088c27f8874852312c419642898ace0f4417840bd809e02f2142c0f502ad020e03d808306e5087e313821f0f160a8437841c382e6316a07fc20f038603fa13fc11f05c6001a0c3c3d5030d02b60098113023e01b4035820f097e02b411f427b891e15b430b42758292057600f81e30d9105265a08a5d02360aa413a8bbb02ba05240db8b9b017e0e545e988db0376088213ac11b05522f5c52e835505fa06dc5cd4221886228ca0efc2270a2d020604081df048a0882104c13b04ea0b2c3be82cd0ea625343d781fd05060acc145876d052a1e9c2ee85d5041109d60fe822f827604cc14682d0826704cc60a41fd81ea0aea09dc0f502b504a61d0813a803b07f400e801f045e04a208bc28313c2295c4e38a4b022e00fa068c65901a103ce14680f284b7109c16d40b3832602ca129c07b04b5076600881d8849b113c126423582ce09fa01dc173007500360b9800c833704d416f403b82ce00ea006c1670019043e0cd810e845b084c13d4221845e091c53141df855208c41168080835332940d4401d803a07f411089e681a329640688018830f141c64181610a7618aa052c087180219bc6054025858a061c1ea8487062a14fc33540218962002c1d18201095e0dec010840f19420f1c0ef402186f612bc100800b094a1a14012803700d6044c08f823501fe0294010402586f612bc258800b074606f42338373086e077a010c4b100160e8c15d86f30f360e84252868503be00dc0358ca1031a008421180c503b6009402f84fd193e0bea11ac373097a08fa0efc0550f0506761d18878813b067404e81e303be26a2104c2090ea5088e3b78755050a1eea110c22f13a500a60148633131a008c4ec42198f8a0b5c0e6c1b7039908161ac86f2839b0e8c1d081bb04ce092c0e6875683bb0d741bd41d7829a21ec12188ae839b04ec26b84fd0a3500fe265803e8357053449d8243045a2ba20cfc51b033e211459e419f83c2067a025c04f009505ee1bf838106660dca0b7c4fd0649052e00d800f044503c60b58b5d0df503ae1bf817b0701032e20a840f19cd02be35787550e5228043a9402580be1f6c0128247003d023e2858c1c80e712c4038c0010701017e0ee816f14ea075453e4025849e02fc0d5400b87460e5401283a100be002c5e98b33149e2acc0a4824f05e600fa005c05f072a00941d083a3183209d45ed814b001629d44cb8b41159a12dc0c9804100e603241758075181a110a005c3a3004a0e8402f8275072a088460c814b17b60814057821907de0dec1b08a19011e01d41d983290bfa189400586f307ba0f6c155851d0789002e0a1814900e229e40208447096e0bac03a83b300121c5c19484751516180453e80410322161c0058c8719f2077c062826903d2019c55040af874600941d0834f1432023e0758bca80e72864595407194ba0aa40a486f3069e28645e5405f872a00941d08a5517ae2f3c1d18ab701920bac59c802d0322306413a8b4b1362010401f85b10c1e01cc16c8bf116c201d41d8899b178d009613a8025046a0e8c5ed8221072a0e8450c837b06c202bc0788071055203240a486f30556032c03a83b306761a843df81e30b2601244cc805f011d032e0f18b2c80e30c1c21680cb03c612dc175899114da2ca4064842d18322b1c0c984470082075c2e0840b0af633e4235861300e207a40e641d78292167c07140f1860e16bc07889dd0196279a078c253055229244bc8a5b01920c9c65586010bfa288c2c385bb0afe32d40eb8ce3049203c45018231035e0a644fa875d09e1094e2d783070196030c14440cb8a4612dc23683b3064e17f42f8863f0afe1894324830d071a0e1c1ec83dd091a13b40658187075d02be5ed80af0b5e271c52b89e10192093c64f40af85d6078c2128b3714e2264c59d8b27019212dc236807518322b240c9857c804b0e540128a4b03c62cba012c3a1072a0e8c1108253046a00940578a1903c62c92057c3a1072a0e8c11a822104a6009403a846d07de2f6c0f18b3505ca148c1bd8361065618042f885950c92023c0578381094a1232012c9df14a227144b88a190a4600941278b551482286c0f085b708da289c31f81650aa60fec2308a0b04a21d6a11ac395046a0a441a6835914322902148ca4b06a228645e1423587420e8c11a834d06b20a2414880c314322772148ca1914910a2650c89c2846b0e841d1823506a2078c50c8b26846b25cc4e38a5713c2122c11a42759942103465242539662078c5264221887619a210ccbd901862ae2102c9af1306) (ReplayFast.packedGroup 6 0x8c0a6887b072a012c585859d0192038a027c3a316222c340ad887b0409012e23685f113120e54585403f895a03e440283c2805701d40648c771311001602b811b0962024c002811f007e29cc4f1802b03b6031401981130406004c100820f00c60a3c1088b3e807f12c4002804f0362024c02b811b03b60314019803f0182090c02581e302ee2d32025c17713e100ce5798a0f03c62dea002c06d009609d408d8005009622ac02f804f026e00fc12384fd00da001402584b1085e12940198067077a03642f585e70c7e2fa420084d880cf0d14192829702b21f1a025c005023601b4258804f0406080402b8b7d015a019c1ba804b0ed100162588005010a028e10182010145021608d806d0362013c25283ef02be017c223827509fa04dc1238463007e191431f8145072a2092036c06b00da043c0498203002608040368063846a044c08f827f041e0a64031406d8962024c036806b009e080c00980f7010a12cc05e852d0e0e08fc07b808506e2338201fc0930406004c01f80a904b2097c02f8113023e01b410080ad04ba0e5c08340a9807e015c07d80a900bd03064e481e3157100fe02b8227012612c407080c103c600fc0ed80a904b22dec06383a112f902a61008066807f06c406081e303aa00c40708057044e013c252842b0152052427e8317007e111c5a480dd168502a602784990b6e175c2dc85a1036203040f182270126096406780a907422dcc001808d0755033e0f1821b1689030602b8227036212c402780c113e2057c06783a113da03941cb89ee819f038411389f501ba13f401f89ee818312c42d7804f0062015c04984a5019e111c18b80c104b22974062815c8183089c070826507420302067c4b10b5e013c1c585b90b4200c402b82270126076c0628cc5141d031601d829904a608fa060c38b0b6e175c0548a0901ca0e5c50540a984d60a1a042c3a1052d015e04981b1021230d44c085470a9e015c116825704b2021412980f31826035a042c1b11302024c02b8259163609a425884a503b6057c268808507de151202bc1b1186a151c4c08093009e015c07b8085896206c458d820300260a5c01b800506020d740424057853217dc14c8056812706c410180130152042461a8b1b1302151c0e98093023e030402b810b04fd03060e9810904fa03041298a4302a60dea060c1d304fa040a054c4b303a60804089811f01fd028e1ba80ac8127033c259815b0742099c049404f8fb608040278375040602b2027c11f06f6126c0278203002602a405184b100da1f6c041818d17be03041b688930de61e0c0fc89f881830dcc0bf87db08aa266a054c7db03521054054817102f208fa054c2e3175d013e03680c10152013c1bd8203002630941b8823e81831f6c07a84d7018a063406040c58f2a3052060c7db08fe0d7a054c18b01ea0dec089815b0936014c0bf814706e5028e035810f0fb5012e0c086a5026e1f02002c20319420e8c005840f06f60af40028053038608fa002c3a3031a080c15e837b072a3284207842300160e8401b80210026001402583730a721eb405480c511ba12cc049822710be028c060805f193e1782051c0d1022d024e28c8218800b0dec650840f0406004c002836d0682044c08f81a5000d019e033826680ef1d5c3aa80ef0ea5011e00086b4804b07a43c5819901ee009414182ad0e62069c04980011302081c051804700ee1f940df86b50f1a1bc433d8bff05261ff41e987790f1230143c140778d6a1e3433d80770f09028e04980250fea13cc0d38283130204240c582770122000409086b4812700940d3828302121fd41168557014603b404981cf019606f2049c0250fea155c14180a30b4603dc0ff8015012605ea051c283004a069c10a80f70fea155c0ff806d16c6001c051817a81ef03dc100873081ef03dc012810904060a0c04b8121855a1e2c0c483f70c5e166c05c80b700ba0a9c33d40f784061ad204ac3750f05024e60c82ef08ae30d2012c1250e6202540498791042e1bc4012878a81271a54141809301ea0b340ab409584021e32049c00101ee1e0c33e86f10f161d9c3c7868d0d1e000435a856b07a6181c09083f30c5a058404980950bfe1864472857301920eb43c340f780021ad407b81250e621e3c3b384ef0cf608043c6820b0f0a1e2c0a785f304de0ebc3c3420b8f1a000435a80770f15053e37880f709de1a343478607024218b4315862f0baa16942cd80b702c2058c04980950bfe09cc2b9820b018e1de40a78c05150d049610b81248357022c144412583561e3400086b5012e1a5437882210ade19ec156878b07e60f24092878884431e2c37887910002061c35a4217850607f20d5c1e9094a0cb2047c0f5011d03de0c286f0806b06ac07b8035049208cc573403f886a00fa0fdc435044107962d2862b07e107660d787da830712143de406784ca21e43b0806683030b0c442415f901207ec55f41478fb60a7c52140df896615c2067c06b021e074a039c50f189d00be258824d074a0004009843908960e84039845d052a06e40dd846706be00e41bf817b064621c45ef832f1576060c01782ad0e12033c3eb87d30f9a231429f812a805f10e4017844d072e12c412683a50002004c0dc81bb08ce112c1d0817b00722f7c228805b1846037c0ec8871093e0a540af81e50eae))) (q (q (ReplayFast.packedGroup 6 0x80442984b100062e6400c834500b20dd4348400380320d14252802d08da01d4258802703c2146c0f1843105d206440558861143e080404889c900620e2c2d885b90b6a17442d0858f0c96123428e80030b0a0b5c16a8259051e00cc063820d04d209ac13689f10362116c4ba8a3d0086011407482d900c2061403c807c800710c425881e3004e287c04889c9071616e42d080750286000a048c019005a0c8c08040758962009c03a82450456090c0f0851b03c602ac0608a5b076a283a03ac1e3143d00b6258802d015e2f22016c0af0962078c52240278172006425880c3004e03241ba81e317aa02ac0cf81af036e080425984af169a26cc0488235008201d4019802d08d62374114402d85d200b40c880d303f62f6465984b90b6216ec2d680b3087e0c445e040d385d20e9c55c839b00562f42064c0c3004e12c405581e310ca2f22013c4b1004e02bc5224027818612c40db8975004e294c52c80b90156067c10084b3095e024403a803301920e9c1ce8a5b149a08e42c140c980320d1425884a5018629642368a53017227240b283a114b5030e25889e3019212c406140c9817200641a284b1094a2cf459b837506ba2ca423680d30192109459f8523091a19242f88989072a2cc2069c04300822c7c0538aca819312c406481af15950326258801901720e9c5398b3d06ba2ca423682e9166e008c0c9802b07362cc2061c1b7132902e600c835f015f08040574019804208042588019058602be5be80aa80330084258801909620e841d18ab909622cf45ec8bd501860e545e840ab8962076a048c19f0e1a076a02cc4af096612c45db8b3d056219c428d82270456090c0ed80c10e1a2dec069805904f20bda02ecbbd069e2efa010c07101921e5c3cd86070c5e166c0c482010e66025c05b802100a60242010c0c90f2e1e0c3cd8607015601741008733012e12c43148c030042214c0d081eb037e0142055c0c90f2e1e6c303862f0b36062405c80970e6608040384091810e1bca044c75301f6024436e818501121d54055848f01321d24057875907aa16041fa831f0ccd02ae3a687490eae0454087853f01221b7405584a101121d543a485690ea6048c07583730ea20c8c095410f8e9203ec04886dd030a02240878754822b1d5c044875501f61ca424880910dba0614087c7c90ea502862a188d50a820282077c08909121d52044c0910dba1d4c07d87570c0e18bc2cd80890e960dd43a680871815022608a80fb01120f4c1f9809701dd0246048874881df080439440918092024402e808e812303bc07d87530eaa2fd4048810f0227044c0b6410f8092023a077c0ef06ea045c3a640ef8ea6045408780fb0e960fdc317859b016a022c07d40af815e1d443a4875301f61d5c3aa846109fe181c31784cf021e03bc141859b0c56169429b82b3024a07f409841258ea603ec05a847300ba023c36e40af8e921d4c07d87570eaa118408787c90a8202bc096812502c61d3c1d7830701d504c604386dc825b04b44a686dc825b1d5c08787530eaa03ec044812d0e9604c43a6832f0e9214e423080ae8263123c3e48748825f0c8c13d412d82861d24091c6dd060e1d4c3aa80fb021e1d5c3e48541010e04940b183af0e9d045e3a981150a4203ea08ac56b0ead03f607f807106ba14e204fc6210095004e089801280ef03d460f407584a20452036c17301f901261468053031603d4091822f037201b403880ff068a056c1b081170caa055419681af14861e540068bdb03d20d7c23583a1013e0c3c40a8049055201d40f184cc80eb2bb4417807514bd012603b8231032e031c11b8aed105e2b3c020804880ef08ec1278aef15da2b0403accdb0b7e33e2036c053051a0a0c087807680a7014c09d40598966068a029c28d025a15bc02c837b093603d40c58155129a014c145818b01ea05f40cd837300160ea412a852d056d016607a818b051a04b40aa8131025e142c029856f026612941ba8093051605b4100821d039201b402c81ad0a5a0e8415b807480b30164614412d827603d40c585a905a104965f78692824319840b083f280ff01fc11f404b80962c1a01fcb7d007d0006000837c8027004c13f40078026001a02dc01300b503c600080f0815f000405740eb800203aa073c01301cd03f600980fc823f000444d411780021e02087c0010795042e00085ec821300043624107800219ea081c01317bd03fe000837e81f7000435740f980021aca07bc0010d5903ce00086b881cb000436a40e380021ac206ec0010d51036600086d281af000435d40d180021afa067c0010d81032600086b6815b000436140a980021af2009c001002502563c884870127015c3c6401f803e05742e54085836e001203ac4b10d0101b610180130a91018e0848005054d015e02b80630406087a031c05704061ad403387910f16018c1008731012e06ac04a40638406015c35a878501321e2c03380630f1e1e442b2894d07721e2462983f30c5218ac2ec864d02ea1de43ec852b0259019e0c4878a80c7015c269878f04061ad407b878b031211c43c3405784021cc410186b50f160ab402b878306ea1e1424a818905ba1e3c07b87870c0e13b4238862905fe133c2828bfa80af2d3c3c7401793f60b2c00b8536809f00bc0de404b93ae0e8c0278b1106ba2c2458681cd1316) (ReplayFast.packedGroup 6 0xb5c011c51b013e0c8408e814d049e04a401a400f801e009c01f8005004600bc065803105aa00e414c800a80731f5416b4031808204640e981f305c605fc0e7813f155200b61318b6b0111008e00280190379003e0888169004e00fc00280df004600b41818395020604f401980030942003c0a0402d804604140bc8019000a00cc1af8369066600e402d40278032023a003c0190f1e0acc01380070095009e024828d0059001e159801900ee00c43db856d019e001c00c80051836009c37f83d70112021c09080e1184625740278878809701dc06d402d804e022200ac03d00de0054680810c803301ac0dd803f0f1e001400c802d0fca076c455831b06261342016c019005a290c015402d805a00fa015c35f004500660158019036e00fc002804b05aa0b3c001803316361f94272811b00a706dc062801c809700fc002800b005b039c0f9823e805706dc0fe4019805a00ac044861b01b6073442d803507562c4400c89d6805b00b4015c1b7050a06dc013802b0dfd00d60258a2503c62e7a015c11b03ad009e16086fe8033009c243801880171f940194005805600d40d781b30362002c0ed8bdb18320012005c02300160e841af40358046002c080402b83e200fa014c261006a022200ec26500a9002e0d8800b086e06cc1ae8345171622ac0ed8969019a17bc2c8802919be1342005c37b001606c421b8361003a0da4268401d805e00ac4b481db19ea17d42c8842900be0e9c0148cc2801710dc0e9801f03b2002c0d981db09fa06c40158969003a089c12b805309a20b9c222825b0162190407a810913ca274418589d280a710dc00e81b30362076401581db044e007c27e801f143200a419288aa803b10dc0d881b303b20a0c01f81f700a6002c0e98089003a23bc120400b836606c421b81db003e017c0ec824705062f6c02b800b0009015e5ed843705a6007c015816f115501061258267011100b615c8088804333e402080648023260461a8011184d001e00387bd019e1edc01081870dfd0086018802d0042033c00387bd0f6e0f440c1808b14a900b609a80310f6e15b4067838f005a1e8c602832f189630cc05d854f0aa20e0c03683730f563064633862d0c320eb41408770805b1edc067803100b21eaa003c7b7019e00c401180070dfe3134616812f0f45001e01187b7019e00c40168057004601cc09c817102ce0a340038cc880af050c02b813f059e14dc3d5805d072e33fa02ec0230f6e033c018832f0f46016633a878e80af008c01887b7019e00b633b8c17064602943d14027804e021c0164017802e290a02ac0810111000e00180fc8003000c00040538006047a028c00316ed011600186fc8087000c486403f80060cb2019c00301fd00c600187ba805b000c06c402780061c92011c00300e1006636680e48007000c068820101ee00c402b801902d6014c03180e306ce035a00cc4b100ae02140188201000603dc01f8629013600640168513004618340df85cf03de06844298053004e0372016c30901ad009e0688c83015a01441f881dd072a0f2467f80a8800700c40428057040212c404c80030e72082401f802701e2165c37740038062026402b8201000600b436c8087031e1cf2016c05300c61822001c189006202640428057000612c40198607005a00fc2cb80b7010e1bfa01fcc030c0a318c28981bf060e0152019c6290c5e18142cd8513063e0702018c0190f3e080439a80f3012e00c437a8085005900c60798087031e1e8a013c2090df5008e24a8513036a07b200cc0270046015c1ba84b1040212bc042802b00620344056803314fe144407880dd011a0f4c00c880c8067072c0e48415002a0bbc041403189620dd402b80850402009c015808b006213c40e581c90aba10546184031840212c40198739012e015c1ba8023004e021401887b7011600ac0df84af096629fc17c80f109d6315c2cc85970cc6300c0f581ed034214f44298283059214042678518806712c402b808506ea00ac10083750046009c0188b7d0066194c01f84f114fe140a019c18900ae08041ba8023004e0214018808b00060fc4315862f0b4a180c2cd8c57016a02dc39e832102c215ac1ad802d0db2162c469872f059203ba018c08b0e7e1ee404b81890d26166c31783f10a6625341e2402d80a6023a015c05100160152013c3750041008e1ba8021004e0dd4005800300ae008c18f848b010a08042588055111a2df402e402780ae122c042837509621a0c0ac86528047122c0428023011625da011c0850a3a0dd41008023021600fc4b44023891602144d8800300ae0c7c2458bbf00ae000c190837500162ed200cc56f03ca0acc46c815108e603e409380a90a222fdc1cb83c080130b5c04e400587de1f6c00f896909a213f4323400380320dd400280030962278a002c009004e00144294009814e06c401684a50126000c00c834509622c7c4ca889d05ce010c011835d16522cdc2368031072a2cc44c485f100121924539848d074a148c59f40098056100c204800880632cdc1fe83a3072a29cc0158b30805b000c2588b3c800702ac00c80a3003201140198143006212c40018027173200b419183a1072a04040fd8bd1157202fc46d40458062080402c880500890166288804587422fea019c0310962009c0cf82d705aa0e840ce4031804e)) (q (ReplayFast.packedGroup 4 0xbc02881bb0372007443c8d05039e006c112801506e6000c0004009804e0024005829b000e0124011400b801a074a003c033004a002c003845d0126011c03380a10f15002e00287e5000e00940498009001a011c033878b0142181c0058629012a176400780230379002e22e8025000a002c01987e5001a1e2c15981bf0126001c0238067162a19cc31686290c56150433185d90b8e2fac0f38107001e0a34269400f837e0b341658017185a0ad4044400b800a0044005400d801207cc0f48007002208a4146811d001a022403480130092003c23080448027001404e8bdb004207140e84011802200260f9811b047e059c00481b703e600a406a8012801307cc08981f3006a00642a381f508fe071c16a82f5005600240db8005006e0e8c24f8052806b002453480bd006a11fc29c8032806b07cc00cc795047d004600281bc801301ec03f4007800a00fc00c8009000e004401381f3009e220c0168041186a00c601d8240802300fc002800b000e00640048031000a013c00e81bd00a2032c01f81f50532073c00d814b00221f3a018c03f000a06f4065802703e61e541204007807e1e3c00c81b9004e0a3400380490046003a013c0050015008e146803f03e61a64114400f8112008c04e4009800e00643c7800f0372012414680890012) (ReplayFast.packedGroup 3 0x1f8009037200bc000808900061f6c00f800d048e017a001c0010112002401780cb00a206e40f980030f2a00141208080800b07d400282990296073a001c08903be2dac02082a504810006004800303a607cc00081b9005e00b413381d30196001c109872d02320a72000c009037200bc00182670746074c0f9802d0002001e0dc802f04ce00c4016400184260002001c009037606e40028003000e010c0764007801206ec0058006801b00240dd80070746002e01e819480070024065879503e6090400140018012290c02680008007002406581f503e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17460 : (runProg 6 (evenMask 217) (s17460,get4 s17460 0) p17460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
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
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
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
  intro h22 h32 h44 h70 h76 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z6944 u70 70) u118 118),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R u49 Z2515 49),Z3670⟩,⟨⟨(R u65 Z238 65),Z6132,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1393,Z7095,Z1393,Z1393⟩,(R Z2750 u118 118),(R (R Z4146 u32 32) u96 96)⟩,⟨⟨(R u15 Z525 15),Z6452,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u106 Z1755 106),(R Z7235 u82 82),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R Z3094 u44 44),(R (R Z5147 u32 32) u96 96)⟩,⟨⟨(R u79 Z757 79),(R Z6744 u110 110),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z7633,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,Z3325,(R (R Z5662 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6000,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1285,(R (R Z6980 u70 70) u118 118),Z1285,Z1285⟩,(R u113 Z2540 113),Z3735⟩,⟨⟨(R u79 Z335 79),(R Z6184 u82 82),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1482,(R Z7126 u118 118),Z1482,Z1482⟩,(R u127 Z2852 127),Z4601⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z6548,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1834,(R (R Z7263 u82 82) u118 118),Z1834,Z1834⟩,Z3189,(R (R Z5188 u112 112) u124 124)⟩,⟨⟨Z917,(R Z6791 u118 118),Z917,Z917⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z7727 u110 110),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3418,(R (R Z5729 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6052 u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1301,(R Z7010 u70 70),Z1301,Z1301⟩,(R u49 Z2595 49),Z3793⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z6220 u82 82) u110 110),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u22 Z1517 22),(R Z7175 u82 82),(R u22 Z1517 22),(R u22 Z1517 22)⟩,(R u113 Z2946 113),(R (R (R Z4857 u32 32) u96 96) u124 124)⟩,⟨⟨Z669,(R Z6622 u118 118),Z669,Z669⟩,⟨Z1922,(R (R Z7292 u82 82) u118 118),Z1922,Z1922⟩,(R u63 Z3241 63),(R Z5503 u112 112)⟩,⟨⟨(R u22 Z1025 22),(R Z6891 u70 70),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2344 u110 110),(R Z7794 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3503,(R (R Z5757 u100 100) u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z6089 u70 70),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1335 u82 82),(R Z7038 u82 82),(R Z1335 u82 82),(R Z1335 u82 82)⟩,Z2664,Z3854⟩,⟨⟨Z459,(R Z6280 u110 110),Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7199 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u106 Z3001 106),Z5110⟩,⟨⟨(R u15 Z732 15),(R Z6711 u118 118),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1977,(R (R Z7484 u110 110) u118 118),Z1977,Z1977⟩,(R u127 Z3263 127),Z5563⟩,⟨⟨(R u22 Z1094 22),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u22 Z1094 22),(R u22 Z1094 22)⟩,(R u63 (R u15 Z2411 15) 63),Z3613,(R Z5807 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5922,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1236,(R Z6961 u70 70),Z1236,Z1236⟩,(R u49 Z2522 49),Z3684⟩,⟨⟨Z262,(R Z6154 u110 110),Z262,Z262⟩,⟨(R u76 Z1423 76),Z7104,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u22 Z2769 22),Z4410⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z6480 u110 110),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1770,(R Z7240 u82 82),Z1770,Z1770⟩,(R u63 Z3128 63),(R (R Z5155 u100 100) u124 124)⟩,⟨⟨(R u15 Z767 15),(R Z6751 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2105 u42 42),Z7642,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3351,(R (R (R Z5712 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6028,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1289,(R (R Z6988 u70 70) u110 110),Z1289,Z1289⟩,(R u49 Z2544 49),Z3758⟩,⟨⟨(R u79 Z344 79),(R Z6192 u82 82),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1494,(R Z7135 u118 118),Z1494,Z1494⟩,(R (R Z2883 u24 24) u40 40),(R (R Z4757 u32 32) u96 96)⟩,⟨⟨(R u15 Z621 15),(R Z6563 u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1893,(R Z7269 u82 82),Z1893,Z1893⟩,Z3200,(R (R Z5420 u32 32) u96 96)⟩,⟨⟨(R u84 Z950 84),(R Z6837 u118 118),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7732 u118 118),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3460,(R (R (R Z5740 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6063 u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1305,(R Z7015 u70 70),Z1305,Z1305⟩,(R u49 Z2610 49),Z3810⟩,⟨⟨(R u1 Z415 1),(R (R Z6227 u82 82) u118 118),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1533,(R (R Z7184 u82 82) u110 110),Z1533,Z1533⟩,(R u113 Z2955 113),(R Z4872 u112 112)⟩,⟨⟨Z689,(R Z6666 u118 118),Z689,Z689⟩,⟨Z1930,(R Z7386 u118 118),Z1930,Z1930⟩,(R u127 Z3250 127),(R (R (R Z5532 u32 32) u96 96) u100 100)⟩,⟨⟨(R Z1070 u86 86),(R Z6898 u70 70),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2352,(R Z7815 u118 118),Z2352,Z2352⟩,Z3536,(R (R Z5774 u100 100) u107 107)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z6095 u70 70) u118 118),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1341,(R Z7043 u82 82),Z1341,Z1341⟩,(R (R Z2694 u100 100) u124 124),Z3868⟩,⟨⟨(R Z484 u42 42),Z6304,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7216 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z3013 u124 124),(R Z5117 u100 100)⟩,⟨⟨(R u79 Z743 79),(R Z6716 u70 70),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2004 104),Z7567,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u63 Z3269 63),(R (R Z5599 u32 32) u96 96)⟩,⟨⟨Z1129,(R Z6917 u70 70),Z1129,Z1129⟩,(R u127 (R u79 Z2443 79) 127),Z3635,(R (R Z5812 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5962 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1260,(R Z6970 u70 70),Z1260,Z1260⟩,(R u113 Z2527 113),Z3701⟩,⟨⟨Z300,(R Z6163 u118 118),Z300,Z300⟩,⟨Z1452,(R Z7114 u110 110),Z1452,Z1452⟩,(R u63 Z2815 63),(R (R Z4518 u32 32) u96 96)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z6492,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R (R Z1812 u100 100) u107 107),(R (R Z7246 u82 82) u118 118),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,(R u127 Z3154 127),(R Z5161 u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6756 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2116 106),(R Z7674 u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3359,(R (R (R Z5716 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6034 u70 70) u82 82),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1293,(R Z6992 u70 70),Z1293,Z1293⟩,(R u49 Z2548 49),Z3762⟩,⟨⟨Z354,(R Z6198 u82 82),Z354,Z354⟩,⟨Z1499,(R Z7150 u118 118),Z1499,Z1499⟩,(R u104 (R u88 Z2904 88) 104),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u79 Z646 79),Z6580,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1900,(R Z7280 u82 82),Z1900,Z1900⟩,(R (R Z3224 u110 110) u118 118),(R (R (R Z5454 u32 32) u96 96) u100 100)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z6879 u110 110) u118 118),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2295,Z7747,Z2295,Z2295⟩,Z3488,(R (R (R Z5745 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6070 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1315,(R Z7026 u70 70),Z1315,Z1315⟩,(R u113 Z2624 113),Z3829⟩,⟨⟨(R u1 Z426 1),(R Z6232 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z7189 u82 82),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,Z2966,(R Z4900 u112 112)⟩,⟨⟨Z695,(R (R Z6694 u110 110) u118 118),Z695,Z695⟩,⟨Z1934,Z7422,Z1934,Z1934⟩,(R u127 Z3254 127),(R (R Z5537 u32 32) u96 96)⟩,⟨⟨Z1075,(R (R Z6902 u70 70) u82 82),Z1075,Z1075⟩,⟨Z2362,(R Z7840 u118 118),Z2362,Z2362⟩,Z3553,(R (R Z5783 u100 100) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z6100 u70 70),Z194,Z194⟩,⟨Z1364,(R (R Z7049 u82 82) u110 110),Z1364,Z1364⟩,(R u49 Z2712 49),Z3881⟩,⟨⟨(R u106 Z492 106),Z6404,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7223 u82 82) u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3037 63),(R (R (R Z5138 u32 32) u96 96) u100 100)⟩,⟨⟨(R u79 Z747 79),(R Z6725 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2010 104),Z7587,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z5606 u32 32) u96 96) u124 124)⟩,⟨⟨(R u88 Z1156 88),(R Z6929 u70 70),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R (R Z2476 u40 40) u44 44),Z3642,(R Z5832 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5984,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1273,(R Z6974 u70 70),Z1273,Z1273⟩,(R u113 Z2533 113),Z3719⟩,⟨⟨(R u15 Z309 15),(R Z6172 u82 82),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1478,Z7120,Z1478,Z1478⟩,(R u127 Z2837 127),(R (R Z4534 u32 32) u96 96)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z6526 u118 118),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R Z1817 u107 107),(R Z7254 u82 82),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u127 Z3166 127),(R (R Z5181 u107 107) u124 124)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6763 u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7685 u118 118),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3394,(R (R Z5722 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z6040 u70 70),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1297,(R (R Z6999 u70 70) u118 118),Z1297,Z1297⟩,(R u113 Z2569 113),Z3769⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z6210 u82 82),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1507,(R Z7170 u118 118),Z1507,Z1507⟩,(R u49 Z2921 49),(R (R Z4851 u32 32) u96 96)⟩,⟨⟨(R u79 Z657 79),Z6607,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1912,(R (R (R Z7288 u82 82) u110 110) u118 118),Z1912,Z1912⟩,(R (R Z3229 u110 110) u118 118),(R (R (R Z5460 u32 32) u96 96) u112 112)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z6886 u70 70),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2319,Z7767,Z2319,Z2319⟩,Z3495,(R (R (R Z5749 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6080 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,(R (R Z7034 u70 70) u118 118),Z1321,Z1321⟩,(R u113 Z2635 113),Z3843⟩,⟨⟨(R u65 Z449 65),Z6256,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7193 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2989 u42 42),(R (R Z5091 u32 32) u96 96)⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z6702 u118 118),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1944,Z7450,Z1944,Z1944⟩,(R u127 Z3258 127),(R (R Z5541 u32 32) u96 96)⟩,⟨⟨(R u22 Z1084 22),(R (R Z6907 u70 70) u82 82),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2369 u42 42),(R Z7852 u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3589,(R Z5787 u100 100)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6120,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1382,(R Z7066 u118 118),Z1382,Z1382⟩,(R u113 Z2739 113),Z3978⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z6434 u110 110),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R Z1734 u42 42),(R Z7227 u82 82),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z3073,(R (R Z5143 u32 32) u96 96)⟩,⟨⟨(R u79 Z751 79),(R Z6730 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R Z7628 u110 110) u118 118),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,Z3320,(R (R (R Z5653 u32 32) u96 96) u100 100)⟩,⟨⟨(R u88 Z1162 88),(R Z6935 u70 70),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u49 Z2509 49),Z3663,(R (R Z5864 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5890,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z6945 u70 70),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R u49 Z2517 49),Z3672⟩,⟨⟨(R u65 Z239 65),Z6136,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1394,Z7096,Z1394,Z1394⟩,(R u22 Z2763 22),(R Z4174 u112 112)⟩,⟨⟨(R u15 Z531 15),Z6456,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u106 Z1756 106),(R (R Z7236 u82 82) u118 118),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R Z3096 u44 44),(R Z5148 u100 100)⟩,⟨⟨Z758,(R Z6746 u118 118),Z758,Z758⟩,⟨Z2083,Z7634,Z2083,Z2083⟩,Z3326,(R (R (R Z5708 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6008,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1286,(R Z6981 u70 70),Z1286,Z1286⟩,Z2541,Z3745⟩,⟨⟨(R u79 Z340 79),(R Z6186 u82 82),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1483,Z7127,Z1483,Z1483⟩,Z2855,Z4610⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z6556 u110 110),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1871,(R Z7264 u82 82),Z1871,Z1871⟩,Z3194,(R Z5189 u112 112)⟩,⟨⟨(R Z940 u20 20),Z6817,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z7728 u110 110) u118 118),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3420,(R (R (R Z5730 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6054 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1302,(R (R Z7012 u70 70) u110 110),Z1302,Z1302⟩,(R u49 Z2596 49),Z3794⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z6222 u82 82),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u22 Z1518 22),(R Z7176 u82 82),(R u22 Z1518 22),(R u22 Z1518 22)⟩,(R u113 Z2947 113),(R (R Z4858 u32 32) u96 96)⟩,⟨⟨Z671,(R Z6624 u118 118),Z671,Z671⟩,⟨Z1923,(R Z7305 u118 118),Z1923,Z1923⟩,(R u63 Z3247 63),(R (R Z5510 u32 32) u96 96)⟩,⟨⟨(R u22 Z1026 22),(R Z6893 u70 70),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2345 u110 110),(R Z7804 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3505,(R Z5758 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6090 u70 70),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1336 u82 82),(R Z7040 u82 82),(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R Z2669 u20 20),Z3860⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z6286 u118 118),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7200 u82 82) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u106 Z3008 106),(R Z5111 u112 112)⟩,⟨⟨(R u15 Z735 15),(R Z6712 u118 118),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1990,(R Z7485 u110 110),Z1990,Z1990⟩,Z3264,(R Z5574 u107 107)⟩,⟨⟨(R u22 Z1095 22),(R (R Z6914 u70 70) u82 82),(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u63 (R u15 Z2417 15) 63),Z3620,(R Z5809 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5954 u70 70),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1247,(R Z6965 u70 70),Z1247,Z1247⟩,(R u49 Z2524 49),Z3686⟩,⟨⟨(R u22 Z263 22),(R Z6155 u110 110),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z7105 u118 118),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u22 Z2773 22),(R (R Z4470 u32 32) u96 96)⟩,⟨⟨(R u79 Z550 79),(R Z6486 u118 118),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1783,(R Z7242 u82 82),Z1783,Z1783⟩,(R u63 Z3138 63),(R Z5156 u100 100)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6753 u82 82),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2107 u42 42),Z7644,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3352,(R (R (R (R Z5713 u32 32) u96 96) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6030 u70 70),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1290,(R Z6989 u70 70),Z1290,Z1290⟩,(R u49 Z2545 49),Z3759⟩,⟨⟨(R u79 Z346 79),(R Z6194 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1495,Z7136,Z1495,Z1495⟩,(R (R Z2884 u24 24) u40 40),(R Z4758 u100 100)⟩,⟨⟨(R u15 Z622 15),(R Z6564 u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1894,(R (R Z7270 u82 82) u118 118),Z1894,Z1894⟩,Z3201,Z5428⟩,⟨⟨(R u84 Z951 84),(R Z6846 u118 118),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2210 u44 44),(R Z7739 u118 118),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3463,(R (R (R (R Z5741 u32 32) u96 96) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6064 u70 70),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1306,(R (R Z7023 u70 70) u110 110),Z1306,Z1306⟩,(R u113 Z2621 113),Z3813⟩,⟨⟨(R u1 Z421 1),(R (R Z6228 u82 82) u118 118),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1536,(R Z7185 u82 82),Z1536,Z1536⟩,(R u113 Z2956 113),Z4875⟩,⟨⟨Z690,(R Z6667 u118 118),Z690,Z690⟩,⟨Z1931,(R (R Z7393 u110 110) u118 118),Z1931,Z1931⟩,(R u127 Z3251 127),(R (R Z5533 u32 32) u96 96)⟩,⟨⟨(R Z1071 u86 86),(R (R Z6899 u70 70) u118 118),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2356,(R Z7817 u118 118),Z2356,Z2356⟩,Z3538,(R (R Z5779 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z6096 u70 70) u118 118),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1343,(R Z7044 u82 82),Z1343,Z1343⟩,Z2700,Z3874⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z6312,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7217 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3018,Z5124⟩,⟨⟨(R u79 Z744 79),(R Z6720 u70 70),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2006 104),Z7577,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u63 Z3270 63),(R (R Z5603 u32 32) u96 96)⟩,⟨⟨(R Z1150 u24 24),(R Z6921 u70 70),(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R u127 (R u79 Z2447 79) 127),Z3637,(R Z5813 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5964 u82 82),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1262,(R Z6971 u70 70),Z1262,Z1262⟩,(R u113 Z2529 113),Z3703⟩,⟨⟨(R u15 Z302 15),(R Z6164 u118 118),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1468,(R Z7116 u118 118),Z1468,Z1468⟩,(R u63 Z2820 63),(R (R Z4520 u32 32) u96 96)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z6496,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7247 u82 82),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u127 Z3162 127),(R Z5163 u124 124)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6760 u82 82) u110 110),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2135 u107 107),(R Z7676 u118 118),(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3372,(R (R (R Z5719 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6035 u70 70) u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1294,(R Z6993 u70 70),Z1294,Z1294⟩,(R u49 Z2549 49),Z3763⟩,⟨⟨Z364,(R Z6200 u82 82),Z364,Z364⟩,⟨Z1500,(R Z7161 u118 118),Z1500,Z1500⟩,(R u104 (R u88 Z2905 88) 104),(R (R Z4838 u32 32) u96 96)⟩,⟨⟨(R u79 Z647 79),(R Z6588 u110 110),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1901,(R (R Z7281 u82 82) u118 118),Z1901,Z1901⟩,(R Z3225 u118 118),(R (R Z5455 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z6881 u118 118),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2300,(R Z7763 u110 110),Z2300,Z2300⟩,Z3489,(R (R Z5746 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6072 u70 70),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1317,(R (R Z7031 u70 70) u110 110),Z1317,Z1317⟩,(R u113 Z2632 113),Z3830⟩,⟨⟨(R u65 Z440 65),Z6236,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1549 u96 96),(R Z7190 u82 82),(R Z1549 u96 96),(R Z1549 u96 96)⟩,Z2978,(R Z4901 u124 124)⟩,⟨⟨(R Z718 u70 70),(R (R Z6695 u110 110) u118 118),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1941,(R Z7432 u118 118),Z1941,Z1941⟩,(R u127 Z3255 127),(R (R (R Z5538 u32 32) u96 96) u112 112)⟩,⟨⟨(R u22 Z1081 22),(R (R Z6904 u70 70) u82 82),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2363,(R Z7842 u118 118),Z2363,Z2363⟩,Z3561,(R (R (R Z5784 u100 100) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6102 u82 82),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1367,(R Z7050 u82 82),Z1367,Z1367⟩,(R u49 Z2717 49),Z3882⟩,⟨⟨(R u76 Z497 76),Z6412,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7224 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3057 127),(R (R Z5139 u32 32) u96 96)⟩,⟨⟨(R u79 Z748 79),(R (R Z6727 u70 70) u110 110),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,(R Z7595 u118 118),Z2029,Z2029⟩,Z3317,(R (R Z5607 u32 32) u96 96)⟩,⟨⟨(R u88 Z1158 88),(R (R Z6930 u70 70) u118 118),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R Z2477 u44 44),Z3649,(R (R Z5853 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5990,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1274,(R Z6976 u70 70),Z1274,Z1274⟩,(R u113 Z2534 113),Z3721⟩,⟨⟨(R u15 Z320 15),(R Z6174 u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1479,Z7122,Z1479,Z1479⟩,(R u127 Z2840 127),(R (R (R Z4538 u32 32) u96 96) u112 112)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z6530,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1821,(R (R Z7255 u82 82) u118 118),Z1821,Z1821⟩,Z3175,(R Z5183 u112 112)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6783,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2170 106),(R Z7687 u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3395,(R (R (R Z5723 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z6042 u70 70),Z88,Z88⟩,⟨Z1298,(R Z7000 u70 70),Z1298,Z1298⟩,(R u113 Z2570 113),Z3771⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z6212 u82 82),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u22 Z1508 22),Z7171,(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u49 Z2932 49),(R (R (R Z4853 u32 32) u96 96) u107 107)⟩,⟨⟨(R u79 Z658 79),Z6608,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1918,(R (R Z7289 u82 82) u110 110),Z1918,Z1918⟩,(R u63 Z3232 63),(R (R Z5461 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R Z6888 u70 70),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2341,(R Z7768 u118 118),Z2341,Z2341⟩,Z3496,(R (R (R Z5750 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z6086 u70 70) u110 110),Z139,Z139⟩,⟨Z1324,(R Z7035 u70 70),Z1324,Z1324⟩,(R u113 Z2636 113),Z3847⟩,⟨⟨(R u65 Z450 65),Z6260,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7194 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2990 u42 42),Z5093⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z6704 u118 118),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z1950 u40 40),(R Z7451 u118 118),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u127 Z3259 127),(R Z5542 u100 100)⟩,⟨⟨(R u22 Z1085 22),(R (R Z6908 u70 70) u82 82),(R u22 Z1085 22),(R u22 Z1085 22)⟩,(R Z2370 u42 42),Z3591,Z5791⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6124,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,Z7069,Z1388,Z1388⟩,(R u113 Z2743 113),(R (R Z4006 u32 32) u96 96)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),(R Z6442 u118 118),(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1735,(R Z7230 u82 82),Z1735,Z1735⟩,Z3082,(R (R (R Z5144 u32 32) u96 96) u112 112)⟩,⟨⟨(R u79 Z752 79),(R Z6731 u82 82),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R Z7630 u118 118),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,Z3321,(R (R Z5654 u32 32) u96 96)⟩,⟨⟨(R u88 Z1165 88),(R Z6936 u70 70),(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u49 Z2511 49),Z3665,(R Z5865 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5914,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z6959 u70 70),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,(R u49 Z2518 49),Z3680⟩,⟨⟨(R Z244 u70 70),Z6140,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1398,Z7097,Z1398,Z1398⟩,Z2767,(R (R Z4326 u32 32) u96 96)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6460,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1761 u100 100),(R Z7237 u82 82),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z3124,(R Z5152 u100 100)⟩,⟨⟨(R u15 Z760 15),Z6747,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2096,(R Z7639 u110 110),Z2096,Z2096⟩,Z3327,(R (R (R Z5709 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6016 u110 110),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1287,(R Z6982 u70 70),Z1287,Z1287⟩,(R u49 Z2542 49),Z3746⟩,⟨⟨(R u79 Z341 79),(R Z6188 u82 82),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1490,Z7129,Z1490,Z1490⟩,Z2859,(R Z4634 u112 112)⟩,⟨⟨(R u76 Z612 76),Z6558,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1885,(R Z7266 u82 82),Z1885,Z1885⟩,Z3195,(R Z5190 u124 124)⟩,⟨⟨(R Z941 u20 20),Z6818,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7729 u110 110),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3452,(R (R Z5731 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6056 u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1303,(R Z7013 u70 70),Z1303,Z1303⟩,(R u49 Z2597 49),Z3797⟩,⟨⟨Z406,(R Z6224 u82 82),Z406,Z406⟩,⟨(R u22 Z1520 22),(R Z7177 u82 82),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u113 Z2952 113),(R Z4859 u100 100)⟩,⟨⟨Z686,Z6628,Z686,Z686⟩,⟨Z1924,(R Z7330 u118 118),Z1924,Z1924⟩,(R u127 Z3248 127),Z5518⟩,⟨⟨Z1063,(R Z6895 u70 70),Z1063,Z1063⟩,⟨Z2350,(R Z7812 u110 110),Z2350,Z2350⟩,Z3506,(R Z5760 u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z6092 u70 70),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1338 u82 82),(R Z7041 u82 82),(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R Z2670 u20 20),Z3861⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z6288 u118 118),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7201 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u106 Z3010 106),Z5115⟩,⟨⟨(R u15 Z741 15),(R Z6713 u70 70),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2001 u40 40),(R Z7486 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3265 63),(R Z5577 u112 112)⟩,⟨⟨(R u22 Z1096 22),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u63 (R u15 Z2420 15) 63),Z3632,Z5810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5956 u70 70),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1256,(R (R Z6967 u70 70) u110 110),Z1256,Z1256⟩,(R u113 Z2525 113),Z3688⟩,⟨⟨(R u22 Z267 22),(R Z6156 u110 110),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7106,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2774,(R (R (R Z4513 u32 32) u96 96) u100 100)⟩,⟨⟨(R u79 Z555 79),(R Z6488 u118 118),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1788,(R (R Z7244 u82 82) u110 110),Z1788,Z1788⟩,(R u63 Z3140 63),Z5157⟩,⟨⟨(R u79 Z786 79),(R Z6754 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2108 u42 42),(R Z7650 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3355,(R (R (R Z5714 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6031 u70 70),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1291,(R (R Z6990 u70 70) u118 118),Z1291,Z1291⟩,(R u49 Z2546 49),Z3760⟩,⟨⟨Z349,(R Z6195 u82 82),Z349,Z349⟩,⟨Z1496,Z7142,Z1496,Z1496⟩,(R (R Z2885 u24 24) u40 40),(R (R Z4802 u32 32) u96 96)⟩,⟨⟨(R u15 Z634 15),Z6568,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1896,(R Z7271 u82 82),Z1896,Z1896⟩,Z3210,(R (R Z5432 u32 32) u96 96)⟩,⟨⟨Z969,(R Z6854 u118 118),Z969,Z969⟩,⟨(R Z2212 u44 44),(R Z7744 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3464,(R (R (R Z5742 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6066 u70 70),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,(R Z7024 u70 70),Z1307,Z1307⟩,(R u113 Z2622 113),Z3823⟩,⟨⟨(R u1 Z423 1),(R Z6230 u82 82),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1545,(R (R Z7186 u82 82) u118 118),Z1545,Z1545⟩,(R u113 Z2958 113),(R Z4894 u112 112)⟩,⟨⟨Z691,(R Z6668 u118 118),Z691,Z691⟩,⟨Z1932,(R Z7395 u118 118),Z1932,Z1932⟩,(R u127 Z3252 127),(R (R Z5534 u32 32) u96 96)⟩,⟨⟨(R Z1072 u86 86),(R Z6900 u70 70),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2357,(R Z7837 u110 110),Z2357,Z2357⟩,Z3542,(R (R Z5781 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z6098 u70 70),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1344,(R Z7045 u82 82),Z1344,Z1344⟩,(R u49 Z2706 49),Z3875⟩,⟨⟨(R u76 Z488 76),(R Z6342 u118 118),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7218 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z3024 63),(R Z5125 u124 124)⟩,⟨⟨(R u79 Z745 79),(R Z6721 u70 70),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2007 104),(R Z7584 u110 110),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u63 Z3272 63),(R (R (R Z5604 u32 32) u96 96) u112 112)⟩,⟨⟨(R Z1153 u24 24),(R Z6922 u70 70),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2470,Z3639,(R (R Z5824 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5968,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1264,(R Z6972 u70 70),Z1264,Z1264⟩,(R u113 Z2530 113),Z3706⟩,⟨⟨(R u15 Z305 15),Z6168,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1470,Z7117,Z1470,Z1470⟩,(R u63 Z2826 63),(R (R Z4522 u32 32) u96 96)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z6512,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1814 u100 100),(R Z7248 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z3164 127),Z5164⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6761 u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z7683 u110 110) u118 118),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3380,(R (R Z5720 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6036 u70 70) u82 82),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1295,(R (R Z6997 u70 70) u110 110),Z1295,Z1295⟩,(R u49 Z2550 49),Z3764⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z6202 u82 82),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u22 Z1505 22),(R Z7167 u110 110),(R u22 Z1505 22),(R u22 Z1505 22)⟩,Z2912,(R (R (R Z4849 u32 32) u96 96) u100 100)⟩,⟨⟨(R u79 Z648 79),(R Z6594 u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1906,(R Z7282 u82 82),Z1906,Z1906⟩,(R (R Z3227 u110 110) u118 118),(R (R Z5456 u32 32) u96 96)⟩,⟨⟨(R u84 Z1004 84),(R Z6883 u118 118),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2302,(R (R Z7764 u110 110) u118 118),Z2302,Z2302⟩,Z3491,(R (R (R Z5747 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6078 u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1318,(R (R (R Z7032 u70 70) u110 110) u118 118),Z1318,Z1318⟩,(R u113 Z2633 113),Z3831⟩,⟨⟨(R u65 Z446 65),Z6244,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z7191 u82 82),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R Z2986 u42 42),(R Z4903 u124 124)⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z6696 u110 110) u118 118),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1942,(R Z7442 u118 118),Z1942,Z1942⟩,(R u127 Z3256 127),(R (R Z5539 u32 32) u96 96)⟩,⟨⟨(R u22 Z1082 22),(R (R Z6905 u70 70) u82 82),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2364,(R (R Z7849 u110 110) u118 118),Z2364,Z2364⟩,Z3575,(R (R Z5785 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6104 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,(R (R Z7051 u82 82) u118 118),Z1371,Z1371⟩,(R u49 Z2719 49),Z3883⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z6416,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1712,(R (R Z7225 u82 82) u118 118),Z1712,Z1712⟩,(R u127 Z3062 127),(R (R Z5140 u32 32) u96 96)⟩,⟨⟨(R u79 Z749 79),(R Z6728 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2059 104),Z7596,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3318,(R Z5640 u107 107)⟩,⟨⟨(R u88 Z1159 88),(R Z6931 u70 70),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R Z2478 u40 40),Z3651,(R (R Z5855 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5992,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1282,(R (R Z6978 u70 70) u110 110),Z1282,Z1282⟩,(R u113 Z2536 113),Z3722⟩,⟨⟨(R u79 Z328 79),(R Z6176 u82 82),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1480,(R Z7124 u110 110),Z1480,Z1480⟩,(R u127 Z2846 127),(R (R (R Z4546 u32 32) u96 96) u124 124)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z6536,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1822,(R Z7256 u82 82),Z1822,Z1822⟩,Z3177,(R Z5185 u124 124)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6784,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2171 106),(R Z7693 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3412,(R (R Z5724 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6044 u70 70),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1299,(R Z7006 u70 70),Z1299,Z1299⟩,(R u113 Z2575 113),Z3773⟩,⟨⟨(R u88 Z385 88),(R (R Z6218 u82 82) u110 110),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u22 Z1509 22),(R Z7172 u118 118),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u113 Z2940 113),(R (R Z4854 u32 32) u96 96)⟩,⟨⟨(R u79 Z659 79),(R Z6615 u110 110),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1919,(R (R Z7290 u82 82) u118 118),Z1919,Z1919⟩,(R u63 Z3234 63),(R (R (R Z5462 u32 32) u96 96) u124 124)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R Z6889 u70 70),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2342 u110 110),(R Z7774 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3498,(R (R (R Z5752 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z6087 u70 70) u110 110),Z141,Z141⟩,⟨Z1326,(R (R Z7036 u70 70) u118 118),Z1326,Z1326⟩,Z2647,Z3848⟩,⟨⟨(R u65 Z452 65),Z6264,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7196 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2991 u42 42),(R (R Z5104 u32 32) u96 96)⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z6706,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u104 Z1951 104),Z7458,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u127 Z3260 127),Z5554⟩,⟨⟨(R u22 Z1086 22),(R (R Z6909 u70 70) u82 82),(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R Z2373 u42 42),Z3593,(R Z5792 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6126,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,(R Z7080 u118 118),Z1389,Z1389⟩,(R u113 Z2744 113),Z4018⟩,⟨⟨(R u106 Z503 106),Z6448,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1736 u42 42),(R Z7232 u82 82),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z3086,(R (R Z5145 u32 32) u96 96)⟩,⟨⟨(R u79 Z753 79),Z6735,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z7631,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3323,(R (R (R Z5659 u32 32) u96 96) u112 112)⟩,⟨⟨Z1181,(R Z6937 u70 70),Z1181,Z1181⟩,(R u49 Z2513 49),Z3666,(R Z5870 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5918,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1235,(R Z6960 u70 70),Z1235,Z1235⟩,(R u49 Z2520 49),Z3683⟩,⟨⟨(R u22 Z261 22),Z6148,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),Z7098,(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,(R u22 Z2768 22),(R (R Z4378 u32 32) u96 96)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z6472,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1765,(R Z7238 u82 82),Z1765,Z1765⟩,(R u63 Z3127 63),(R (R Z5153 u100 100) u112 112)⟩,⟨⟨(R u15 Z762 15),(R Z6749 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2104 u42 42),(R Z7641 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3328,(R (R (R (R Z5711 u32 32) u96 96) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6022 u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1288,(R Z6986 u70 70),Z1288,Z1288⟩,(R u49 Z2543 49),Z3756⟩,⟨⟨(R u79 Z343 79),(R Z6190 u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1491,(R Z7133 u110 110),Z1491,Z1491⟩,(R (R Z2882 u24 24) u40 40),Z4755⟩,⟨⟨Z618,(R Z6562 u118 118),Z618,Z618⟩,⟨Z1892,(R (R Z7268 u82 82) u110 110),Z1892,Z1892⟩,Z3196,(R Z5192 u124 124)⟩,⟨⟨(R u84 Z948 84),(R Z6835 u110 110),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 Z2182 106),(R Z7730 u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3455,(R (R (R (R Z5739 u32 32) u96 96) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6062 u70 70),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,(R (R Z7014 u70 70) u118 118),Z1304,Z1304⟩,(R u49 Z2598 49),Z3799⟩,⟨⟨(R u1 Z414 1),(R (R Z6226 u82 82) u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1532,(R Z7180 u82 82),Z1532,Z1532⟩,(R u113 Z2953 113),Z4871⟩,⟨⟨Z688,(R Z6659 u110 110),Z688,Z688⟩,⟨Z1929,(R Z7351 u118 118),Z1929,Z1929⟩,(R u127 Z3249 127),(R (R Z5521 u32 32) u96 96)⟩,⟨⟨Z1064,(R (R Z6897 u70 70) u110 110),Z1064,Z1064⟩,⟨Z2351,(R (R Z7813 u110 110) u118 118),Z2351,Z2351⟩,Z3528,(R Z5763 u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z6094 u70 70) u118 118),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1340 u82 82),(R Z7042 u82 82),(R Z1340 u82 82),(R Z1340 u82 82)⟩,(R Z2671 u20 20),Z3866⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z6292,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7215 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u106 Z3011 106),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R u79 Z742 79),(R (R Z6714 u70 70) u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2002 u40 40),(R Z7488 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3267 63),(R (R (R Z5598 u32 32) u96 96) u100 100)⟩,⟨⟨(R (R u22 Z1100 22) u24 24),(R (R Z6916 u70 70) u82 82),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,(R u63 (R u15 Z2421 15) 63),Z3633,(R Z5811 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5960,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1259,(R Z6968 u70 70),Z1259,Z1259⟩,(R u113 Z2526 113),Z3697⟩,⟨⟨Z269,(R Z6162 u118 118),Z269,Z269⟩,⟨Z1447,Z7107,Z1447,Z1447⟩,(R u63 Z2814 63),(R (R (R Z4515 u32 32) u96 96) u100 100)⟩,⟨⟨(R u76 Z593 76),Z6490,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1789,(R Z7245 u82 82),Z1789,Z1789⟩,(R u127 Z3153 127),Z5160⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z6755 u82 82),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u106 Z2115 106),(R Z7665 u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3357,(R (R (R (R Z5715 u32 32) u96 96) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6032 u70 70),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1292,(R Z6991 u70 70),Z1292,Z1292⟩,(R u49 Z2547 49),Z3761⟩,⟨⟨Z353,(R Z6196 u82 82),Z353,Z353⟩,⟨Z1497,Z7144,Z1497,Z1497⟩,(R u104 (R u88 Z2895 88) 104),(R (R Z4815 u32 32) u96 96)⟩,⟨⟨(R u79 Z645 79),Z6572,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1899,(R (R Z7279 u82 82) u110 110),Z1899,Z1899⟩,Z3216,(R (R Z5443 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z6872 u118 118),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2214 u44 44),(R Z7746 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3467,(R (R (R Z5743 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6068 u70 70),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1308,(R (R Z7025 u70 70) u118 118),Z1308,Z1308⟩,(R u113 Z2623 113),Z3826⟩,⟨⟨(R u1 Z424 1),(R Z6231 u82 82),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z7187 u82 82),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,Z2965,Z4897⟩,⟨⟨Z693,(R Z6690 u110 110),Z693,Z693⟩,⟨Z1933,(R Z7419 u110 110),Z1933,Z1933⟩,(R u127 Z3253 127),(R (R (R Z5536 u32 32) u96 96) u107 107)⟩,⟨⟨(R Z1074 u86 86),(R (R Z6901 u70 70) u82 82),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2358,(R (R Z7838 u110 110) u118 118),Z2358,Z2358⟩,Z3543,(R Z5782 u100 100)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z6099 u70 70),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1349,(R Z7047 u82 82),Z1349,Z1349⟩,(R u49 Z2707 49),Z3880⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z6344 u118 118),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7219 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3025 63),(R (R Z5127 u32 32) u96 96)⟩,⟨⟨(R u79 Z746 79),(R Z6722 u70 70),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2009 104),Z7585,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3292 127),(R (R Z5605 u32 32) u96 96)⟩,⟨⟨(R Z1154 u24 24),(R Z6926 u70 70),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R (R Z2475 u40 40) u44 44),Z3641,(R Z5830 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5980,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1267,(R Z6973 u70 70),Z1267,Z1267⟩,(R u113 Z2531 113),Z3716⟩,⟨⟨(R u15 Z308 15),(R Z6170 u82 82),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1471,Z7118,Z1471,Z1471⟩,(R u127 Z2834 127),(R (R (R Z4530 u32 32) u96 96) u107 107)⟩,⟨⟨(R u76 Z602 76),Z6522,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7249 u82 82),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u127 Z3165 127),(R Z5166 u107 107)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6762 u82 82) u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z7684 u110 110),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3392,(R (R (R Z5721 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6038 u70 70),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1296,(R Z6998 u70 70),Z1296,Z1296⟩,(R u49 Z2551 49),Z3765⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z6204 u82 82),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1506,(R (R Z7168 u110 110) u118 118),Z1506,Z1506⟩,(R u49 Z2920 49),(R (R Z4850 u32 32) u96 96)⟩,⟨⟨(R u79 Z656 79),Z6600,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1907,(R (R Z7287 u82 82) u110 110),Z1907,Z1907⟩,(R (R Z3228 u110 110) u118 118),(R (R (R Z5458 u32 32) u96 96) u107 107)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R (R Z6884 u70 70) u82 82),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2303,(R Z7766 u118 118),Z2303,Z2303⟩,Z3493,(R (R (R (R Z5748 u32 32) u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6079 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1320,(R (R Z7033 u70 70) u110 110),Z1320,Z1320⟩,(R u113 Z2634 113),Z3842⟩,⟨⟨(R u65 Z447 65),Z6248,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z7192 u82 82),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,(R Z2988 u42 42),Z5089⟩,⟨⟨(R Z720 u110 110),(R Z6700 u110 110),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1943,Z7444,Z1943,Z1943⟩,(R u127 Z3257 127),(R (R (R Z5540 u32 32) u96 96) u124 124)⟩,⟨⟨(R u22 Z1083 22),(R (R Z6906 u70 70) u82 82),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2368,(R (R Z7851 u110 110) u118 118),Z2368,Z2368⟩,Z3585,(R (R Z5786 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6108,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1381,(R Z7052 u82 82),Z1381,Z1381⟩,(R u113 Z2738 113),Z3885⟩,⟨⟨(R u76 Z499 76),Z6428,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1733 u42 42),(R Z7226 u82 82),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R (R Z3068 u107 107) u124 124),(R (R (R Z5142 u32 32) u96 96) u107 107)⟩,⟨⟨(R u79 Z750 79),(R (R Z6729 u70 70) u118 118),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2060 104),Z7604,(R u104 Z2060 104),(R u104 Z2060 104)⟩,Z3319,(R Z5647 u112 112)⟩,⟨⟨(R u88 Z1161 88),(R Z6934 u70 70),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R (R Z2479 u40 40) u44 44),Z3661,(R (R Z5857 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5996,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1283,(R Z6979 u70 70),Z1283,Z1283⟩,(R u113 Z2538 113),Z3724⟩,⟨⟨(R u79 Z331 79),(R Z6182 u82 82),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1481,Z7125,Z1481,Z1481⟩,(R u127 Z2849 127),(R (R Z4550 u32 32) u96 96)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z6540,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1828,(R Z7262 u82 82),Z1828,Z1828⟩,Z3183,Z5186⟩,⟨⟨(R Z888 u20 20),Z6790,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u106 Z2172 106),(R Z7695 u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3417,(R (R (R Z5728 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6050 u70 70),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1300,(R (R Z7007 u70 70) u118 118),Z1300,Z1300⟩,Z2594,Z3774⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z6219 u82 82) u110 110),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1510,(R Z7173 u82 82),Z1510,Z1510⟩,(R u113 Z2943 113),(R (R (R Z4855 u32 32) u96 96) u112 112)⟩,⟨⟨(R u79 Z660 79),(R Z6616 u110 110),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1920,(R Z7291 u82 82),Z1920,Z1920⟩,(R u63 Z3238 63),(R (R Z5463 u32 32) u96 96)⟩,⟨⟨Z1023,(R Z6890 u70 70),Z1023,Z1023⟩,⟨(R Z2343 u110 110),(R (R Z7792 u110 110) u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3500,(R Z5756 u100 100)⟩⟩,⟨⟨⟨Z148,(R (R Z6088 u70 70) u110 110),Z148,Z148⟩,⟨Z1333,(R Z7037 u82 82),Z1333,Z1333⟩,Z2655,Z3849⟩,⟨⟨Z455,Z6272,Z455,Z455⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7198 u82 82) u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u106 Z2997 106),Z5106⟩,⟨⟨(R u15 Z728 15),(R Z6710 u118 118),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R Z7459 u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,(R u127 Z3261 127),(R Z5555 u112 112)⟩,⟨⟨(R u22 Z1093 22),(R (R Z6911 u70 70) u82 82),(R u22 Z1093 22),(R u22 Z1093 22)⟩,Z2401,Z3596,(R (R Z5803 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6128,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1392,Z7081,Z1392,Z1392⟩,(R u113 Z2745 113),(R Z4034 u112 112)⟩,⟨⟨(R u106 Z504 106),Z6450,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1737 u42 42),(R (R Z7234 u82 82) u110 110),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R Z3092 u44 44),(R (R (R Z5146 u32 32) u96 96) u124 124)⟩,⟨⟨(R u79 Z754 79),Z6737,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z7632 u118 118),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,Z3324,(R (R (R Z5661 u32 32) u96 96) u124 124)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R Z6943 u70 70),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,(R u49 Z2514 49),Z3668,(R (R Z5871 u112 112) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17460 ok17460)
