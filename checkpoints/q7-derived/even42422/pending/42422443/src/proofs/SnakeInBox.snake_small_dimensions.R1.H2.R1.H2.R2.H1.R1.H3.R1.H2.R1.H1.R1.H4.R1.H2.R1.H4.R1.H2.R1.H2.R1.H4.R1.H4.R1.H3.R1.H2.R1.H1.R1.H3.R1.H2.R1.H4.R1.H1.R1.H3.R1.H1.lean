import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s35093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150269686876188377104) (lf 57349) (lf 57349)) (node (lf 2214830097) (lf 136350985551916) (lf 2214830097) (lf 2214830097)) (node (lf 9076798001593970114710) (lf 765686706262540296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 8560235097389424853030) (lf 8121147479) (lf 8121147479))) (node (node (lf 6198790635083801870468) (lf 8855401004873196158992) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218125) (lf 2031736) (lf 15906218125) (lf 15906218125)) (node (lf 1135030266232471708) (lf 936825693676011532) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1139548161054703836) (lf 8117504239017405317170) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 82209907356971112272592904) (lf 8265096191712208519192) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16845856939) (lf 1004411577950584844) (lf 16845856939) (lf 16845856939)) (node (lf 66528037642343) (lf 8560036929110215540756) (lf 66528037642343) (lf 66528037642343)) (lf 3326245)) (node (node (lf 13745439023113) (lf 9298239962830412316700) (lf 13745439023113) (lf 13745439023113)) (node (lf 63228026216531) (lf 1004411580500721714) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194287) (lf 1098971775351734308) (lf 16175194287) (lf 16175194287)) (lf 3359063))) (node (node (node (lf 1409359877) (lf 6420223621556246741008) (lf 1409359877) (lf 1409359877)) (node (lf 126455515504774) (lf 9150422825756193669166) (lf 126455515504774) (lf 126455515504774)) (node (lf 136354475966616) (lf 8560036922513145774088) (lf 136354475966616) (lf 136354475966616)) (node (lf 1693423836756623464) (lf 8117450191423830261802) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 13624254603) (lf 8264843990133075312664) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 138555109113976) (lf 62125695688749) (lf 62125695688749)) (node (lf 942181) (lf 801717702841729036) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 9003002007648207601732) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570224147) (lf 92369446043676) (lf 5570224147) (lf 5570224147)) (node (lf 178127595151364) (lf 1004417076045676564) (lf 178127595151364) (lf 178127595151364)) (node (lf 9150666052579048063144) (lf 7231925398996240449556) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211569)) (node (node (lf 1253513) (lf 102265856147496) (lf 1253513) (lf 1253513)) (node (lf 1089990970954121427) (lf 1004413780866187334) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 132507192107217) (lf 1062947375842476068) (lf 132507192107217) (lf 132507192107217)) (lf 3260771))) (node (node (node (lf 1105927) (lf 9297933711458680799248) (lf 1105927) (lf 1105927)) (node (lf 127554691580040) (lf 138550143057966) (lf 127554691580040) (lf 127554691580040)) (node (lf 9224371956933029675210) (lf 8560090965708674318344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266875) (lf 936856480001851440) (lf 8255266875) (lf 8255266875))) (node (node (lf 86321394720907) (lf 8855211858086892765208) (lf 86321394720907) (lf 86321394720907)) (node (lf 7718002739) (lf 136354475212896) (lf 7718002739) (lf 7718002739)) (node (lf 7047258149) (lf 9002893890470824935436) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 9003074085033454960744) (lf 3293449) (lf 3293449))) (node (node (lf 5704425491) (lf 7822203199355556839452) (lf 5704425491) (lf 5704425491)) (node (lf 1663051) (lf 127558314950692) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 8707773011286746021908) (lf 16040943787) (lf 16040943787)) (lf 3506491)) (node (node (lf 8043618171440365453450) (lf 131952670539816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12544308438262509879364) (lf 1004423677276291154) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577896691) (lf 1098992666072973348) (lf 16577896691) (lf 16577896691)) (lf 3539313))) (node (node (node (lf 13356032135) (lf 1179664) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 131953878499386) (lf 26941055131685) (lf 26941055131685)) (node (lf 12839366271999406669852) (lf 666609713080860684) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492573) (lf 1044949469739221040) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 385039) (lf 1245208) (lf 385039) (lf 385039)) (node (lf 170432221560854) (lf 122604673695752) (lf 170432221560854) (lf 170432221560854)) (node (lf 7986815079) (lf 747678904554389524) (lf 7986815079) (lf 7986815079)) (lf 3244315)) (node (node (lf 954846693886673028) (lf 138548935098396) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6510223377) (lf 1004410480452206634) (lf 6510223377) (lf 6510223377)) (node (lf 132507057823917) (lf 801731996492808228) (lf 132507057823917) (lf 132507057823917)) (lf 3260747)) (node (node (lf 10537312397) (lf 102266124582956) (lf 10537312397) (lf 10537312397)) (node (lf 134705007206597) (lf 8117197971152999383048) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 936839987327270950) (lf 8389566549) (lf 8389566549)) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 6420169578360718196752) (lf 155655) (lf 155655)) (node (lf 6509830161) (lf 9298113870836938735660) (lf 6509830161) (lf 6509830161)) (node (lf 16711950551) (lf 909801896485879816) (lf 16711950551) (lf 16711950551)) (node (lf 16712130791) (lf 9003056034351061729318) (lf 16712130791) (lf 16712130791))) (node (node (lf 756688309946753158) (lf 9150593946049359642640) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26941189316623) (lf 136353669906516) (lf 26941189316623) (lf 26941189316623)) (node (lf 1843297) (lf 1062926485121433612) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 8560280139982768406578) (lf 1007727) (lf 1007727))) (node (node (lf 114908697059469) (lf 9298122867041077215256) (lf 114908697059469) (lf 114908697059469)) (node (lf 1532077) (lf 1004423672578670604) (lf 1532077) (lf 1532077)) (node (lf 13282196226605860044900) (lf 8707628896098669903892) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309863)) (node (node (lf 1261021641035644936) (lf 94569274638376) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12470512451469814947858) (lf 1004423675128807474) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1974385) (lf 111055640854564) (lf 1974385) (lf 1974385)) (lf 3277149))) (node (node (node (lf 2483134469) (lf 8855193839290336739344) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 117659421818926) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133398278171) (lf 8560054936911655288840) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130793) (lf 8707800044979138199594) (lf 16712130793) (lf 16712130793))) (node (node (lf 13624500363) (lf 6346436649659320827928) (lf 13624500363) (lf 13624500363)) (node (lf 26941055115281) (lf 131955623329876) (lf 26941055115281) (lf 26941055115281)) (node (lf 1594336947366314084) (lf 990868890009862156) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3187075) (lf 9002920943954426413126) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 9150341751067296202780) (lf 10403094675) (lf 10403094675)) (node (lf 15302557893) (lf 1062972117538930708) (lf 15302557893) (lf 15302557893)) (node (lf 1117024664621449384) (lf 8560090972305744085012) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3375413)) (node (node (lf 3959644179) (lf 1376296) (lf 3959644179) (lf 3959644179)) (node (lf 1089990970954113170) (lf 1062972120894373958) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 132507124990184) (lf 990899676335603748) (lf 132507124990184) (lf 132507124990184)) (lf 3211625))) (node (node (node (lf 4764803079) (lf 8264925050528321617936) (lf 4764803079) (lf 4764803079)) (node (lf 10994736874783114616842) (lf 9298167915131978907694) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 9224371956382669815962) (lf 8707754990291166740488) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 1062957271447273520) (lf 16980599003) (lf 16980599003))) (node (node (lf 95117487743109) (lf 95667712540696) (lf 95117487743109) (lf 95117487743109)) (node (lf 16241811602) (lf 138555109113976) (lf 16241811602) (lf 16241811602)) (node (lf 7852564549) (lf 9002902897670079692812) (lf 7852564549) (lf 7852564549)) (lf 3244301)) (node (node (lf 5704458261) (lf 9150368772665060474908) (lf 5704458261) (lf 5704458261)) (node (lf 15705260235) (lf 122606686961702) (lf 15705260235) (lf 15705260235)) (node (lf 9224444023324234301610) (lf 8707800032884510294036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178821)) (node (node (lf 51129505521677) (lf 8855392010868080934952) (lf 51129505521677) (lf 51129505521677)) (node (lf 14295916693) (lf 1044957723861254236) (lf 14295916693) (lf 14295916693)) (node (lf 16577880275) (lf 1098993765584617508) (lf 16577880275) (lf 16577880275)) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 131951059927056) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964965) (lf 8855401027962940342330) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709890977949) (lf 7231790286609372577804) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227553884) (lf 1044950569250865200) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 11745222795) (lf 123155503644696) (lf 11745222795) (lf 11745222795)) (node (lf 2039961) (lf 1004413776705437704) (lf 2039961) (lf 2039961)) (node (lf 6912794663) (lf 891794094777729044) (lf 6912794663) (lf 6912794663)) (lf 3490077)) (node (node (lf 204823) (lf 123155772080156) (lf 204823) (lf 204823)) (node (lf 132506252353681) (lf 1062972119015325738) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080994218402152620) (lf 990883183660941348) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3457359)) (node (node (lf 270363) (lf 9150422824656682041388) (lf 270363) (lf 270363)) (node (lf 9003002017000365523092) (lf 666607514057605128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 1098969576328527910) (lf 139104664576213) (lf 139104664576213)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 7822122127965194256400) (lf 1138821) (lf 1138821)) (node (lf 3154452519) (lf 8855446056262632734764) (lf 3154452519) (lf 3154452519)) (node (lf 15101239449) (lf 1044909887320260616) (lf 15101239449) (lf 15101239449)) (node (lf 1117028513516142806) (lf 909820588183650346) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 5033271307) (lf 9298275985030361579536) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 123159932829786) (lf 131403384971407) (lf 131403384971407)) (node (lf 1585320401323032608) (lf 8707610877302113878028) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 2056415) (lf 9003074055346641010738) (lf 2056415) (lf 2056415))) (node (node (lf 936828446616682632) (lf 9150593950447406153752) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16980074653) (lf 122605478903828) (lf 16980074653) (lf 16980074653)) (node (lf 13282196226605860044840) (lf 891794094777827348) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3309867)) (node (node (lf 10268893333) (lf 8264916056523206393896) (lf 10268893333) (lf 10268893333)) (node (lf 133605092925651) (lf 1004411581708681284) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129722695729) (lf 127550328537124) (lf 62129722695729) (lf 62129722695729)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 94567664025616) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 136351119769646) (lf 26940786647049) (lf 26940786647049)) (node (lf 67626072694811) (lf 882780298319101960) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712114409) (lf 882803388063301680) (lf 16712114409) (lf 16712114409))) (node (node (lf 24740152582155) (lf 8264898033328603856920) (lf 24740152582155) (lf 24740152582155)) (node (lf 11215841098488869093392) (lf 123159664394326) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1925351) (lf 7674647252368028483596) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 9003002010946742485066) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 7822194192156302082076) (lf 14161207443) (lf 14161207443)) (node (lf 125358554259588) (lf 14965669924) (lf 125358554259588) (lf 125358554259588)) (node (lf 7449960523) (lf 8117450179329202356244) (lf 7449960523) (lf 7449960523)) (lf 3359031)) (node (node (lf 10537361547) (lf 123156577386536) (lf 10537361547) (lf 10537361547)) (node (lf 51132995624981) (lf 1004423676739420234) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 1062958370958917668) (lf 1990771) (lf 1990771)) (lf 3178861))) (node (node (node (lf 9597689991) (lf 102264245534736) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 116560715481146) (lf 102816082649227) (lf 102816082649227)) (node (lf 53332555816989) (lf 8707800026287440527368) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 1062958370958917680) (lf 16846250203) (lf 16846250203))) (node (node (lf 774698310208405636) (lf 9297942723055982067736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852154901) (lf 9298239993616737894484) (lf 7852154901) (lf 7852154901)) (node (lf 16443580645) (lf 8707800028486463782924) (lf 16443580645) (lf 16443580645)) (lf 3457297)) (node (node (lf 86321931657363) (lf 8855274910680699322396) (lf 86321931657363) (lf 86321931657363)) (node (lf 5436432455) (lf 1004413778718703654) (lf 5436432455) (lf 5436432455)) (node (lf 110016824881924623630630956) (lf 8560280123490093989908) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293509)) (node (node (lf 10478164982626875817996) (lf 9150593959243499175976) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 134704470319301) (lf 1099005867393450088) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 1062977062656868388) (lf 16309182643) (lf 16309182643)) (lf 3539321))) (node (node (node (lf 9740061028098481635332) (lf 117657408552976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 9298167921729048674362) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709890928797) (lf 8707529812508821061644) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599029) (lf 1062970465587003440) (lf 16980599029) (lf 16980599029))) (node (node (lf 9346855575561) (lf 116558433779736) (lf 9346855575561) (lf 9346855575561)) (node (lf 1414162721943142426) (lf 1099000913752653832) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15638257831) (lf 990873288056274964) (lf 15638257831) (lf 15638257831)) (lf 3440927)) (node (node (lf 712727) (lf 8855392004271011168284) (lf 712727) (lf 712727)) (node (lf 131956429430928) (lf 122609103093808) (lf 131956429430928) (lf 131956429430928)) (node (lf 1957999) (lf 93461709930532) (lf 1957999) (lf 1957999)) (lf 3244369)) (node (node (lf 1288047087359016974) (lf 131952938975276) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1540295949585891350) (lf 6567707497755597504520) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 139104664461525) (lf 7748515307749944885286) (lf 139104664461525) (lf 139104664461525)) (lf 6420151563962208682000)))) (node (node (node (node (lf 1204363) (lf 8855139796094808195088) (lf 1204363) (lf 1204363)) (node (lf 95668787273862) (lf 9298276000423524368428) (lf 95668787273862) (lf 95668787273862)) (node (lf 123159665344664) (lf 6567788562548890320904) (lf 123159665344664) (lf 123159665344664)) (node (lf 13872528070710259515496) (lf 1062942977795948586) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5033517067) (lf 85772107743256) (lf 5033517067) (lf 5033517067)) (node (lf 130853629149326) (lf 136354475212896) (lf 130853629149326) (lf 130853629149326)) (node (lf 15101305041) (lf 7674611223571009454092) (lf 15101305041) (lf 15101305041)) (node (lf 137455464202462) (lf 8117513256112264724548) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 1204243) (lf 9298275989428408090648) (lf 1204243) (lf 1204243)) (node (lf 138550948757660) (lf 1004400583371014164) (lf 138550948757660) (lf 138550948757660)) (node (lf 136905372803301) (lf 990873288056373268) (lf 136905372803301) (lf 136905372803301)) (lf 3440941)) (node (node (lf 1253527) (lf 95668786282536) (lf 1253527) (lf 1253527)) (node (lf 133605361377491) (lf 1004423676336767044) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991999184976) (lf 891810587452260388) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3539297))) (node (node (node (lf 10000375941) (lf 8043555114444149587984) (lf 10000375941) (lf 10000375941)) (node (lf 11342766217) (lf 119858445107246) (lf 11342766217) (lf 11342766217)) (node (lf 138003542139083) (lf 990866690986606600) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615723) (lf 1062947375842476080) (lf 8389615723) (lf 8389615723))) (node (node (lf 9887652990688889487364) (lf 94568200896536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 131956025983066) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1876069) (lf 7674728317161321299980) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 9003002014245277368400) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 9297933718055750565916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15436792007) (lf 122609103093796) (lf 15436792007) (lf 15436792007)) (node (lf 16846266603) (lf 8707754996888236507156) (lf 16846266603) (lf 16846266603)) (lf 3522871)) (node (node (lf 14698111123) (lf 116559507521576) (lf 14698111123) (lf 14698111123)) (node (lf 64327672045637) (lf 1004418179583852624) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896947) (lf 1098989367538040868) (lf 7986896947) (lf 7986896947)) (lf 3441009))) (node (node (node (lf 11208351879) (lf 8264979093723850162192) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981860438154) (lf 136351925076026) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 68725987057749) (lf 9002956938666584981512) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 1062960569982206000) (lf 2072701) (lf 2072701))) (node (node (lf 1171471) (lf 8264979098121896673304) (lf 1171471) (lf 1171471)) (node (lf 169332575715348) (lf 1004379691844468744) (lf 169332575715348) (lf 169332575715348)) (node (lf 16443547845) (lf 9003001976861882023948) (lf 16443547845) (lf 16443547845)) (lf 3408153)) (node (node (lf 117108525670533) (lf 119857237147676) (lf 117108525670533) (lf 117108525670533)) (node (lf 1504262754050555918) (lf 1044957720237375526) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 13429788193594314358828) (lf 9003056024455457079316) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3293511)) (node (node (lf 10537361557) (lf 95669054717996) (lf 10537361557) (lf 10537361557)) (node (lf 14832803989) (lf 6272523563778688778248) (lf 14832803989) (lf 14832803989)) (node (lf 68727597867093) (lf 8560054953404329705510) (lf 68727597867093) (lf 68727597867093)) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 136349106503696) (lf 92918464454791) (lf 92918464454791)) (node (lf 11068532857727317475340) (lf 1753174) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008927827197329564) (lf 76969035464716) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104664527069) (lf 1099008059235991600) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 26939175837705) (lf 131951596797976) (lf 26939175837705) (lf 26939175837705)) (node (lf 12550824107) (lf 1004396184787566604) (lf 12550824107) (lf 12550824107)) (node (lf 16577781927) (lf 747678905225494548) (lf 16577781927) (lf 16577781927)) (lf 3178789)) (node (node (lf 14429642899) (lf 8855419025868775440412) (lf 14429642899) (lf 14429642899)) (node (lf 50033618231379) (lf 127558314950704) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449960495) (lf 936842186350477348) (lf 7449960495) (lf 7449960495)) (lf 3277139)) (node (node (lf 1237135) (lf 117659287601196) (lf 1237135) (lf 1237135)) (node (lf 14430134423) (lf 8559955857719852957704) (lf 14430134423) (lf 14430134423)) (node (lf 1117027414004498644) (lf 7674737338654227218470) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 7822104113566684741648))))) (node (node (node (node (node (lf 90117) (lf 9297843639466133225488) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 138550008840236) (lf 6509830173) (lf 6509830173)) (node (lf 15101255893) (lf 74770012209160) (lf 15101255893) (lf 15101255893)) (node (lf 991351) (lf 9002956955159259398182) (lf 991351) (lf 991351))) (node (node (lf 684626317392527492) (lf 9150548910053085855760) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129753983303820) (lf 2064508) (lf 129753983303820) (lf 129753983303820)) (node (lf 1843423) (lf 945832893064970252) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 8707800049377184710706) (lf 1056891) (lf 1056891))) (node (node (lf 82209907429036952849072140) (lf 9150539907251877609496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16845856923) (lf 1004413776973873164) (lf 16845856923) (lf 16845856923)) (node (lf 66527500754985) (lf 9002758786880050085908) (lf 66527500754985) (lf 66527500754985)) (lf 3162407)) (node (node (lf 18143619751945) (lf 9298275991627431346204) (lf 18143619751945) (lf 18143619751945)) (node (lf 50033618214931) (lf 1004413779524010034) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943791) (lf 97859890708516) (lf 16040943791) (lf 16040943791)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 6862945479326081286160) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 9297996778346138517550) (lf 1384489) (lf 1384489)) (node (lf 1794139) (lf 8707610875103090622472) (lf 1794139) (lf 1794139)) (node (lf 1693423836756607080) (lf 9002893906963499352106) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 11476787339) (lf 8855139800492854706200) (lf 11476787339) (lf 11476787339)) (node (lf 26941189333009) (lf 117661971955796) (lf 26941189333009) (lf 26941189333009)) (node (lf 876647) (lf 882782497342357516) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 8707908145663846449220) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570256915) (lf 92369446043676) (lf 5570256915) (lf 5570256915)) (node (lf 1459221260487139332) (lf 1004418175557320724) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1080992019110461608) (lf 7305712375291212873748) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244337)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (node (lf 981902380739747986) (lf 1004417079401119814) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132507192074449) (lf 1098976173398310948) (lf 132507192074449) (lf 132507192074449)) (lf 3309923))) (node (node (node (lf 1006706695) (lf 6862972500923845558288) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 9298113871936450363438) (lf 1400875) (lf 1400875)) (node (lf 8191345281055680184474) (lf 9002812823478508863496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 945863679390810160) (lf 8255135803) (lf 8255135803))) (node (node (lf 95117487743115) (lf 9150359763266782461976) (lf 95117487743115) (lf 95117487743115)) (node (lf 133603213598867) (lf 138553498501216) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852630117) (lf 7674737324360576057356) (lf 7852630117) (lf 7852630117)) (lf 3326217)) (node (node (lf 1946361877) (lf 7895990175650529263644) (lf 1946361877) (lf 1946361877)) (node (lf 7181393995) (lf 129757338239012) (lf 7181393995) (lf 7181393995)) (node (lf 16846250187) (lf 9002920916466635718676) (lf 16846250187) (lf 16846250187)) (lf 3522875)) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (node (lf 14832804051) (lf 1044957723190165586) (lf 14832804051) (lf 14832804051)) (node (lf 16846332147) (lf 990907372917112868) (lf 16846332147) (lf 16846332147)) (lf 3277173))) (node (node (node (lf 7305658333200028598407) (lf 116557896908816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 136351925076026) (lf 26941055131661) (lf 26941055131661)) (node (lf 12839492372788973043740) (lf 6272559594774731063308) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727329366109) (lf 1062963868517138480) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731956875) (lf 116558433779736) (lf 9731956875) (lf 9731956875)) (node (lf 170432221462550) (lf 1004400582565707784) (lf 170432221462550) (lf 170432221462550)) (node (lf 7047274567) (lf 765693303332306964) (lf 7047274567) (lf 7047274567)) (lf 3375389)) (node (node (lf 954848892909928580) (lf 116558702215196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7583965201) (lf 1004411579963850794) (lf 7583965201) (lf 7583965201)) (node (lf 139104396091565) (lf 882796790993436708) (lf 139104396091565) (lf 139104396091565)) (lf 3293515)) (node (node (lf 14832345237) (lf 7822257251347178405932) (lf 14832345237) (lf 14832345237)) (node (lf 121510330671253) (lf 8559919828922833928200) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187077582389332) (lf 990883183661023270) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 6862891436130552741904) (lf 155659) (lf 155659)) (node (lf 3020234789) (lf 8855401020266358947884) (lf 3020234789) (lf 3020234789)) (node (lf 15101255833) (lf 936823494652755976) (lf 15101255833) (lf 15101255833)) (node (lf 16712130775) (lf 801734195516145706) (lf 16712130775) (lf 16712130775))) (node (node (lf 756688309946753156) (lf 9298167898639304491024) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11142328842871013457934) (lf 138552693194836) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 70925010313297) (lf 1098955282677268492) (lf 70925010313297) (lf 70925010313297)) (node (lf 1720445434587955310) (lf 9003001997752602951730) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 114908697059465) (lf 8265123213309972791320) (lf 114908697059465) (lf 114908697059465)) (node (lf 1532061) (lf 1044957718492545036) (lf 1532061) (lf 1532061)) (node (lf 108807751488355205487820840) (lf 9002776801278559600660) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326247)) (node (node (lf 1261025489527685128) (lf 94569274638376) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12470512453668838203410) (lf 1044957721042681906) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 62129856946281) (lf 114354578391076) (lf 62129856946281) (lf 62129856946281)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 9297915697060171284496) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 119858445107246) (lf 26940786663433) (lf 26940786663433)) (node (lf 67626206978123) (lf 8707628889501600137224) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130793) (lf 8707908131370195288106) (lf 16712130793) (lf 16712130793))) (node (node (lf 7453250302387237781643) (lf 6420223625954293252120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672361) (lf 136353669906516) (lf 62125695672361) (lf 62125695672361)) (node (lf 1892581) (lf 1044912086343614476) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 8560226107782356140102) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 9297915703657241051164) (lf 12013707411) (lf 12013707411)) (node (lf 14228693124) (lf 1099000914557960212) (lf 14228693124) (lf 14228693124)) (node (lf 1925227) (lf 8707664924895688933396) (lf 1925227) (lf 1925227)) (lf 3391797)) (node (node (lf 6107389979) (lf 116559507521576) (lf 6107389979) (lf 6107389979)) (node (lf 1744981) (lf 1099000917913403462) (lf 1744981) (lf 1744981)) (node (lf 132507124990160) (lf 1044942872669356068) (lf 132507124990160) (lf 132507124990160)) (lf 3228009))) (node (node (node (lf 2617368583) (lf 8855220860888101011472) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380184383498) (lf 9150666020136072118318) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1810525) (lf 9002920909869565952008) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 1098986069003108400) (lf 16980598971) (lf 16980598971))) (node (node (lf 95118293082253) (lf 8264925054926368129048) (lf 95118293082253) (lf 95118293082253)) (node (lf 133053390676114) (lf 8265123246295321624660) (lf 133053390676114) (lf 133053390676114)) (node (lf 7852564517) (lf 9002920912068589207564) (lf 7852564517) (lf 7852564517)) (lf 3293453)) (node (node (lf 1946329093) (lf 9297942725255005323292) (lf 1946329093) (lf 1946329093)) (node (lf 14631395466) (lf 1004400584578973734) (lf 14631395466) (lf 14631395466)) (node (lf 1941613) (lf 9002947938064399990804) (lf 1941613) (lf 1941613)) (lf 3195205)) (node (node (lf 51129237020685) (lf 9298113868637915480104) (lf 51129237020685) (lf 51129237020685)) (node (lf 121510330785989) (lf 1062972122370768988) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880243) (lf 1044956066809085988) (lf 16577880243) (lf 16577880243)) (lf 3424633))) (node (node (node (lf 79790579942186610048679940) (lf 136349106503696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964941) (lf 8265123232001670463546) (lf 59926403964941) (lf 59926403964941)) (node (lf 139103053766869) (lf 7305577262904345001996) (lf 139103053766869) (lf 139103053766869)) (node (lf 14020102025498824900700) (lf 1062964968028782640) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 11745222791) (lf 131951596797976) (lf 11745222791) (lf 11745222791)) (node (lf 16711491737) (lf 1004418174752014344) (lf 16711491737) (lf 16711491737)) (node (lf 16040927463) (lf 909808493555646484) (lf 16040927463) (lf 16040927463)) (lf 3522845)) (node (node (lf 5838675991) (lf 131951865233436) (lf 5838675991) (lf 5838675991)) (node (lf 16107962577) (lf 122607492284464) (lf 16107962577) (lf 16107962577)) (node (lf 1135039063399415980) (lf 1044926379994693668) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3490127)) (node (node (lf 270359) (lf 1409068) (lf 270359) (lf 270359)) (node (lf 1761367) (lf 6124985639985762959368) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 8117369124431514189862) (lf 139104933028069) (lf 139104933028069)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 7895909104260166680592) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253702) (lf 9298167914032467279916) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16711852185) (lf 1062924286098178056) (lf 16711852185) (lf 16711852185)) (node (lf 2039929) (lf 936842186350526506) (lf 2039929) (lf 2039929))) (node (node (lf 2885804043) (lf 6346382606463792283672) (lf 2885804043) (lf 2885804043)) (node (lf 131403384938639) (lf 131956025983066) (lf 131403384938639) (lf 131403384938639)) (node (lf 1585337444088905760) (lf 765688905688498188) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 2023663) (lf 8117477227315245695044) (lf 2023663) (lf 2023663))) (node (node (lf 114358941237388) (lf 9298167903037351002136) (lf 114358941237388) (lf 114358941237388)) (node (lf 1417373) (lf 1004393986301149204) (lf 1417373) (lf 1417373)) (node (lf 13282196226605860028456) (lf 909808493555744788) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3326251)) (node (node (lf 10268893333) (lf 8855211866882985787432) (lf 10268893333) (lf 10268893333)) (node (lf 118211795902611) (lf 1004413780731969604) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722499121) (lf 129749620228132) (lf 62129722499121) (lf 62129722499121)) (lf 3473761))) (node (node (node (lf 9463472261) (lf 94567664025616) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 138550143057966) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510733439179) (lf 909801896485978120) (lf 121510733439179) (lf 121510733439179)) (node (lf 2040053) (lf 936846584397054000) (lf 2040053) (lf 2040053))) (node (node (lf 24740957921293) (lf 8855193843688383250456) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124826914795126824) (lf 136353804124246) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1990887) (lf 8117369110137863028748) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 9003056054142271029322) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 8043555121041219354652) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 122607492284452) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 8560172037099036901396) (lf 8255266891) (lf 8255266891)) (lf 3408183)) (node (node (lf 12550643867) (lf 131952670539816) (lf 12550643867) (lf 12550643867)) (node (lf 64327135158341) (lf 1044957722653294666) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 1098987168514752548) (lf 7852679251) (lf 7852679251)) (lf 3244397))) (node (node (node (lf 10134560903) (lf 102264245534736) (lf 10134560903) (lf 10134560903)) (node (lf 129205167055019) (lf 119859250413626) (lf 129205167055019) (lf 129205167055019)) (node (lf 68725718605909) (lf 9002947931467330224136) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 1098987168514752560) (lf 16846250171) (lf 16846250171))) (node (node (lf 774704907479523466) (lf 102264782405656) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7852040213) (lf 9150666047623862812768) (lf 7852040213) (lf 7852040213)) (node (lf 15638241477) (lf 9002947933666353479692) (lf 15638241477) (lf 15638241477)) (lf 3522833)) (node (node (lf 117108525670547) (lf 1277980) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449747531) (lf 1004417077253636134) (lf 7449747531) (lf 7449747531)) (node (lf 13429734148749317144620) (lf 8707854076080038838292) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342661)) (node (node (lf 10478164980977407000588) (lf 9298167911833444024360) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 134704470319253) (lf 1099008066416705644) (lf 134704470319253) (lf 134704470319253)) (node (lf 9224480056519836713138) (lf 1099005860212703268) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3187075))) (node (node (node (lf 9740061028098951421958) (lf 119856431841296) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 59926403915789) (lf 9150666026733141884986) (lf 59926403915789) (lf 59926403915789)) (node (lf 139103322218653) (lf 9002677717688710758412) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 1098999263142838320) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 26939175854093) (lf 117657945423896) (lf 26939175854093) (lf 26939175854093)) (node (lf 1414197357163462698) (lf 1004384090159480844) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 16040911047) (lf 1044916484390027284) (lf 16040911047) (lf 16040911047)) (lf 3473695)) (node (node (lf 10268893331) (lf 9150539909450900865052) (lf 10268893331) (lf 10268893331)) (node (lf 131956429430928) (lf 122609505796144) (lf 131956429430928) (lf 131956429430928)) (node (lf 925807) (lf 801734195516096548) (lf 925807) (lf 925807)) (lf 3293521)) (node (node (lf 1269911) (lf 136350985551916) (lf 1269911) (lf 1269911)) (node (lf 1540295949585793046) (lf 7453151213295266594824) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 9298276040563618513108) (lf 8117450189224807006246) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 6862873421732043227152)))) (node (node (node (node (lf 80273610948740) (lf 9150287701274697891856) (lf 80273610948740) (lf 80273610948740)) (node (lf 126455515512999) (lf 102266258800686) (lf 126455515512999) (lf 126455515512999)) (node (lf 1117015867253227672) (lf 7231871349203642138632) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872528070710259515496) (lf 1098971775351783466) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9597722763) (lf 85772107743256) (lf 9597722763) (lf 9597722763)) (node (lf 130853629116558) (lf 138553498501216) (lf 130853629116558) (lf 130853629116558)) (node (lf 123709958095056) (lf 8560054939110678544396) (lf 123709958095056) (lf 123709958095056)) (node (lf 8658067577) (lf 8560235113882099269700) (lf 8658067577) (lf 8658067577))) (node (node (lf 1812111379) (lf 6346436651858344083484) (lf 1812111379) (lf 1812111379)) (node (lf 1613893) (lf 1004410478975811604) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 1044916484390125588) (lf 132506789388457) (lf 132506789388457)) (lf 3359023)) (node (node (lf 10268876937) (lf 95668786282536) (lf 10268876937) (lf 10268876937)) (node (lf 120410953375891) (lf 1044957722250641476) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279995991998988336) (lf 909824986230177828) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3162467))) (node (node (node (lf 13221601413) (lf 8264916043329066860560) (lf 13221601413) (lf 13221601413)) (node (lf 15637749927) (lf 123156980039726) (lf 15637749927) (lf 15637749927)) (node (lf 138003542139035) (lf 1044909887320358920) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615707) (lf 1098976173398310960) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887652997286160605194) (lf 94568200896536) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1466419) (lf 136354072559706) (lf 1466419) (lf 1466419)) (node (lf 7315726437) (lf 7748515293456293724172) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 9003002015344788996178) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 6862972507520915324956) (lf 1220629) (lf 1220629)) (node (lf 14362927238) (lf 122609505796132) (lf 14362927238) (lf 14362927238)) (node (lf 15906726091) (lf 9002902902068126203924) (lf 15906726091) (lf 15906726091)) (lf 3359035)) (node (node (lf 12550627467) (lf 117659019165736) (lf 12550627467) (lf 12550627467)) (node (lf 51132995510293) (lf 1004423677142073424) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332435) (lf 990906273405468708) (lf 8255332435) (lf 8255332435)) (lf 3457393))) (node (node (node (lf 13355835527) (lf 8855274904083629555728) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578930204810) (lf 138550948364346) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 53332555767837) (lf 9003001974662858768392) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084829) (lf 1098989367538040880) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3154255887) (lf 8855274908481676066840) (lf 3154255887) (lf 3154255887)) (node (lf 169332575600660) (lf 1004384089891045384) (lf 169332575600660) (lf 169332575600660)) (node (lf 1099008067021611204) (lf 8707908114877520871436) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3424537)) (node (node (lf 702645114753925252) (lf 123155772080156) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1504262753647902734) (lf 1062972118746890278) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 139104396091627) (lf 9003074038853966594068) (lf 139104396091627) (lf 139104396091627)) (lf 3342663)) (node (node (lf 121506572230805) (lf 95669054717996) (lf 121506572230805) (lf 121506572230805)) (node (lf 16443416773) (lf 630578717843881992) (lf 16443416773) (lf 16443416773)) (node (lf 8389599349) (lf 882796790993518630) (lf 8389599349) (lf 8389599349)) (lf 3416479))) (node (node (node (lf 84122371432581) (lf 138548129792016) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234445) (lf 1785946) (lf 11611234445) (lf 11611234445)) (node (lf 9298167940976811344028) (lf 801717702841630732) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980549869) (lf 9002893911361545863218) (lf 16980549869) (lf 16980549869))) (node (node (lf 44531361882121) (lf 136349643374616) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550824091) (lf 122604942131212) (lf 12550824091) (lf 12550824091)) (node (lf 15503777959) (lf 6567788569145960087572) (lf 15503777959) (lf 15503777959)) (lf 3195173)) (node (node (lf 14429642887) (lf 8855446047466539712540) (lf 14429642887) (lf 14429642887)) (node (lf 63227757764691) (lf 129757338239024) (lf 63227757764691) (lf 63227757764691)) (node (lf 909359) (lf 990885382684229668) (lf 909359) (lf 909359)) (lf 3293523)) (node (node (lf 1826959) (lf 119858310889516) (lf 1826959) (lf 1826959)) (node (lf 16577650887) (lf 8707529810309797806088) (lf 16577650887) (lf 16577650887)) (node (lf 1135041812513980628) (lf 8560199068592405823526) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 7895891089861657165840))))) (node (node (node (node (node (lf 155653) (lf 6198808649475800924176) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 8855392013067104190508) (lf 2214797329) (lf 2214797329)) (node (lf 16711868629) (lf 801715503818375176) (lf 16711868629) (lf 16711868629)) (node (lf 974935) (lf 8560280133385698639910) (lf 974935) (lf 974935))) (node (node (lf 756683911430455428) (lf 9298140877041540218896) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 1827035) (lf 990868890009763852) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 9002947954557074407474) (lf 1056887) (lf 1056887))) (node (node (lf 82209907429036952849072136) (lf 9298113859841822457880) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001260044443) (lf 1004417075508805644) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642341) (lf 765693303735009300) (lf 66528037642341) (lf 66528037642341)) (lf 3211559)) (node (node (lf 10330320810210796666888) (lf 6420241649148895789096) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 63228026183699) (lf 1004417078058942514) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040911023) (lf 107756703318052) (lf 16040911023) (lf 16040911023)) (lf 3490135))) (node (node (node (lf 4630585349) (lf 92368640737296) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 1425454) (lf 26940786663461) (lf 26940786663461)) (node (lf 51133398278219) (lf 9002758780282980319240) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130805) (lf 8707755008982864412714) (lf 16712130805) (lf 16712130805))) (node (node (lf 11476885643) (lf 9150287705672744402968) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 119860995244116) (lf 62125695688745) (lf 62125695688745)) (node (lf 942183) (lf 909804095509233676) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 9003056050843736145988) (lf 8657969249) (lf 8657969249))) (node (node (lf 5570453523) (lf 7822176177757792567324) (lf 5570453523) (lf 5570453523)) (node (lf 1459221260487139332) (lf 1004423673115541524) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1117020816129425576) (lf 7674647256766074994708) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309873)) (node (node (lf 3959660571) (lf 8264979106917989695528) (lf 3959660571) (lf 3959660571)) (node (lf 1089988771796639890) (lf 1004418178912763974) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507057856721) (lf 936856480001851428) (lf 132507057856721) (lf 132507057856721)) (lf 3342691))) (node (node (node (lf 1543577607) (lf 95667175669776) (lf 1543577607) (lf 1543577607)) (node (lf 32438747504683) (lf 9298140893534214635566) (lf 32438747504683) (lf 32438747504683)) (node (lf 9224371956933029675162) (lf 7674728314962298044424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 990899676335603760) (lf 16980599027) (lf 16980599027))) (node (node (lf 95118293049483) (lf 6862972505321892069400) (lf 95118293049483) (lf 95118293049483)) (node (lf 12483715218) (lf 136355548954736) (lf 12483715218) (lf 12483715218)) (node (lf 7315693637) (lf 8560181039900245147660) (lf 7315693637) (lf 7315693637)) (lf 3178765)) (node (node (lf 46731190542357) (lf 8264925057125391384604) (lf 46731190542357) (lf 46731190542357)) (node (lf 7181262859) (lf 134155384815652) (lf 7181262859) (lf 7181262859)) (node (lf 16846250155) (lf 8117504222524730900500) (lf 16846250155) (lf 16846250155)) (lf 3350935)) (node (node (lf 51129237069837) (lf 138549740404776) (lf 51129237069837) (lf 51129237069837)) (node (lf 14295916741) (lf 1062972121699680338) (lf 14295916741) (lf 14295916741)) (node (lf 16443662547) (lf 1044950569250865188) (lf 16443662547) (lf 16443662547)) (lf 3252619))) (node (node (node (lf 1122313) (lf 119856431841296) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 138550948364346) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709890978005) (lf 666609713886167052) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025499227619436) (lf 1098992666072973360) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 9731956871) (lf 117657945423896) (lf 9731956871) (lf 9731956871)) (node (lf 1384601) (lf 1004410478170505224) (lf 1384601) (lf 1384601)) (node (lf 7047274535) (lf 81367081975828) (lf 7047274535) (lf 7047274535)) (lf 3391773)) (node (node (lf 954848893111279748) (lf 117658213859356) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 62128917192721) (lf 1004423674591936554) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135039063399416036) (lf 909818389160312868) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342667)) (node (node (lf 14832345229) (lf 8264979109117012951084) (lf 14832345229) (lf 14832345229)) (node (lf 134705007206549) (lf 8707493781512778776584) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028083) (lf 1044926379994775590) (lf 139104933028083) (lf 139104933028083)) (lf 3408255)))) (node (node (node (node (lf 1161938600137375748) (lf 85771570872336) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10773348923201055662084) (lf 8265123224305089069100) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 16711868569) (lf 945830694041714696) (lf 16711868569) (lf 16711868569)) (node (lf 16577880279) (lf 882798990016774186) (lf 16577880279) (lf 16577880279))) (node (node (lf 1138699) (lf 9150666003643397701648) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 119861129461846) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555735073) (lf 7674593209172499939340) (lf 53332555735073) (lf 53332555735073)) (node (lf 2056439) (lf 8707908135768241799218) (lf 2056439) (lf 2056439))) (node (node (lf 114908697043081) (lf 9298140881439586730008) (lf 114908697043081) (lf 114908697043081)) (node (lf 2072763) (lf 1062972117002059788) (lf 2072763) (lf 2072763)) (node (lf 13282160193960349040680) (lf 801722100888240148) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162411)) (node (node (lf 1261025489527668744) (lf 7895981175048344272936) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12470512453668972421138) (lf 1062972119552196658) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 62129856913489) (lf 115454224236580) (lf 62129856913489) (lf 62129856913489)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 6420241635954756255760) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 123156980039726) (lf 57727649128487) (lf 57727649128487)) (node (lf 51133398212635) (lf 9002776794681489833992) (lf 51133398212635) (lf 51133398212635)) (node (lf 2040055) (lf 9003056036550084984874) (lf 2040055) (lf 2040055))) (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 138552693194836) (lf 62125695672337) (lf 62125695672337)) (node (lf 1925349) (lf 1062926485121531916) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 8707908146763358076998) (lf 3219847) (lf 3219847))) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (node (lf 15302434948) (lf 122606686879780) (lf 15302434948) (lf 15302434948)) (node (lf 7315742795) (lf 9002812830075578630164) (lf 7315742795) (lf 7315742795)) (lf 3424565)) (node (node (lf 85232590957988797898440714) (lf 117659019165736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 51132995625029) (lf 1004417079669555274) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507124957392) (lf 1062957271447273508) (lf 132507124957392) (lf 132507124957392)) (lf 3309929))) (node (node (node (lf 4764917767) (lf 9150368766067990708240) (lf 4764917767) (lf 4764917767)) (node (lf 102816082665643) (lf 9298239972726016966702) (lf 102816082665643) (lf 102816082665643)) (node (lf 53332555817045) (lf 8117504215927661133832) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 936857579513495600) (lf 16846315739) (lf 16846315739))) (node (node (lf 6346382602072256233604) (lf 8855220865286147522584) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3422855189) (lf 9298140914424935563348) (lf 3422855189) (lf 3422855189)) (node (lf 6778560549) (lf 7748569336651822268428) (lf 6778560549) (lf 6778560549)) (lf 3326221)) (node (node (lf 5704491029) (lf 102265050841116) (lf 5704491029) (lf 5704491029)) (node (lf 15705137290) (lf 1004410480183771174) (lf 15705137290) (lf 15705137290)) (node (lf 68727060930605) (lf 8117513229723985657876) (lf 68727060930605) (lf 68727060930605)) (lf 3227973)) (node (node (lf 10477894764999764770828) (lf 8855419032465845207080) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 134705007206611) (lf 1099000919389798492) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315731) (lf 1062970465587003428) (lf 16846315731) (lf 16846315731)) (lf 3449251))) (node (node (node (lf 9739988966106397196292) (lf 138548129792016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 9150566947541339553850) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510733455517) (lf 7748299120674179547148) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245805) (lf 1098993765584617520) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 783705509597364358) (lf 136349643374616) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16644374680) (lf 1004423672310235144) (lf 16644374680) (lf 16644374680)) (node (lf 16577798375) (lf 936830091722522644) (lf 16577798375) (lf 16577798375)) (lf 3359007)) (node (node (lf 188435) (lf 136349911810076) (lf 188435) (lf 188435)) (node (lf 15034097808) (lf 122608700391472) (lf 15034097808) (lf 15034097808)) (node (lf 1135037413930598572) (lf 1062940778772611108) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539279)) (node (node (lf 270351) (lf 116559775957036) (lf 270351) (lf 270351)) (node (lf 65426781003847) (lf 6272559592575707807752) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028053) (lf 8560090982201348735014) (lf 139104933028053) (lf 139104933028053)) (lf 5756068777307456864272)))) (node (node (node (node (lf 1138823) (lf 8043483056850111528976) (lf 1138823) (lf 1138823)) (node (lf 96218610196615) (lf 9150666019036560490540) (lf 96218610196615) (lf 96218610196615)) (node (lf 16711950489) (lf 1098953083654012936) (lf 16711950489) (lf 16711950489)) (node (lf 66528440393833) (lf 990885382684278826) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2885902347) (lf 6420169582758764707864) (lf 2885902347) (lf 2885902347)) (node (lf 96218677297294) (lf 138553095848026) (lf 96218677297294) (lf 96218677297294)) (node (lf 12987084341976316379168) (lf 7231889365801174908940) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 2023647) (lf 9002920942854914785348) (lf 2023647) (lf 2023647))) (node (node (lf 114358941237384) (lf 9150666008041444212760) (lf 114358941237384) (lf 114358941237384)) (node (lf 2072749) (lf 1004396185324437524) (lf 2072749) (lf 2072749)) (node (lf 136905372803303) (lf 936830091722620948) (lf 136905372803303) (lf 136905372803303)) (lf 3375405)) (node (node (lf 10268893321) (lf 9150359772062875484200) (lf 10268893321) (lf 10268893321)) (node (lf 133605361361107) (lf 1004417079266902084) (lf 133605361361107) (lf 133605361361107)) (node (lf 70926084153393) (lf 134148203610148) (lf 70926084153393) (lf 70926084153393)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 7822194185559232315408) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 116559910174766) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003542139091) (lf 936823494652854280) (lf 138003542139091) (lf 138003542139091)) (node (lf 2040041) (lf 990889780730806320) (lf 2040041) (lf 2040041))) (node (node (lf 80999653353768227677749252) (lf 9150341748868272947224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 138552827412566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1990891) (lf 8707664920497642422284) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 9003074068540780544074) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 8855211860285916020764) (lf 14161240211) (lf 14161240211)) (node (lf 5839052807) (lf 122608700391460) (lf 5839052807) (lf 5839052807)) (node (lf 7181262891) (lf 9002893894868871446548) (lf 7181262891) (lf 7181262891)) (lf 3424567)) (node (node (lf 14698127515) (lf 136350717116456) (lf 14698127515) (lf 14698127515)) (node (lf 46734814781461) (lf 1062972121162809418) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 1044946171204288548) (lf 7852679219) (lf 7852679219)) (lf 3342701))) (node (node (node (lf 11208302727) (lf 7822257235954015617040) (lf 11208302727) (lf 11208302727)) (node (lf 837765199746654346) (lf 123157785346106) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51133398294557) (lf 8117513223126915891208) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 936859778536783920) (lf 16846119099) (lf 16846119099))) (node (node (lf 774704907278172292) (lf 102264782405656) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 169328146415636) (lf 9298240000213807661152) (lf 169328146415636) (lf 169328146415636)) (node (lf 16443613413) (lf 8560235083095773691916) (lf 16443613413) (lf 16443613413)) (lf 3326229)) (node (node (lf 86321931657349) (lf 116558702215196) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449698375) (lf 1004418176765280294) (lf 7449698375) (lf 7449698375)) (node (lf 13429788193594314407980) (lf 9003001981259928535060) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162439)) (node (node (lf 10478164982626875768844) (lf 9150666016837537234984) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14832804037) (lf 5460866824533992112136) (lf 14832804037) (lf 14832804037)) (node (lf 2007157) (lf 1099008059235991588) (lf 2007157) (lf 2007157)) (lf 3219847))) (node (node (node (lf 9740061028098951421956) (lf 123154966773776) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11068262641749675245580) (lf 9298239979323086733370) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 139103053717661) (lf 747674506507878412) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599021) (lf 1062977062656868400) (lf 16980599021) (lf 16980599021))) (node (node (lf 26939175854089) (lf 119856968712216) (lf 26939175854089) (lf 26939175854089)) (node (lf 1414197357163462682) (lf 122604942032908) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 16040911015) (lf 1062930883167944724) (lf 16040911015) (lf 16040911015)) (lf 3490079)) (node (node (lf 10268893319) (lf 9298113862040845713436) (lf 10268893319) (lf 10268893319)) (node (lf 131956429430928) (lf 122609640030256) (lf 131956429430928) (lf 131956429430928)) (node (lf 7584210991) (lf 882798990016725028) (lf 7584210991) (lf 7584210991)) (lf 3162451)) (node (node (lf 1269903) (lf 138550008840236) (lf 1269903) (lf 1269903)) (node (lf 14430134471) (lf 7674512142180183867400) (lf 14430134471) (lf 14430134471)) (node (lf 1135043461982863588) (lf 8560172046994641551398) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 83572547584016)))) (node (node (node (node (lf 1089541) (lf 9297861653864642740240) (lf 1089541) (lf 1089541)) (node (lf 1035923583082487942) (lf 102266258800686) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 136353804877976) (lf 7674593206973476683784) (lf 136353804877976) (lf 136353804877976)) (node (lf 1693423836756623476) (lf 8707664936990316838954) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10403029131) (lf 7822122132363240767512) (lf 10403029131) (lf 10403029131)) (node (lf 26941189365801) (lf 136355548954736) (lf 26941189365801) (lf 26941189365801)) (node (lf 843877) (lf 8707628891700623392780) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 9002956971651933814852) (lf 8658067569) (lf 8658067569))) (node (node (lf 3422724115) (lf 6420223628153316507676) (lf 3422724115) (lf 3422724115)) (node (lf 178127595274309) (lf 1004411578487455764) (lf 178127595274309) (lf 178127595274309)) (node (lf 136905372803241) (lf 1062930883168043028) (lf 136905372803241) (lf 136905372803241)) (lf 3522863)) (node (node (lf 10268876937) (lf 8264925063722461151272) (lf 10268876937) (lf 10268876937)) (node (lf 133605092909203) (lf 1062972120760156228) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279995991730552880) (lf 936846584397053988) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3195235))) (node (node (node (lf 13221666949) (lf 8855211853688846254096) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 131953073193006) (lf 128104447402121) (lf 128104447402121)) (node (lf 138003407855819) (lf 1062924286098276360) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 891820483057057840) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887652997285959254020) (lf 8043555118842196099096) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 483379) (lf 138553095848026) (lf 483379) (lf 483379)) (node (lf 7852597349) (lf 8117450174931155845132) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 9003056058540317540434) (lf 3211529) (lf 3211529))) (node (node (lf 1677893651) (lf 95667980976156) (lf 1677893651) (lf 1677893651)) (node (lf 15436669062) (lf 122609640030244) (lf 15436669062) (lf 15436669062)) (node (lf 15906726059) (lf 7674755343157132083220) (lf 15906726059) (lf 15906726059)) (lf 3391803)) (node (node (lf 14698111115) (lf 119858042454056) (lf 14698111115) (lf 14698111115)) (node (lf 64327672045589) (lf 1062972121565462608) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332403) (lf 1044949469739221028) (lf 8255332403) (lf 8255332403)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 9150422809263519252496) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422538) (lf 119859250413626) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 68725987057693) (lf 9003056017858387312648) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 945870276460675120) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 139279) (lf 9150422813661565763608) (lf 139279) (lf 139279)) (node (lf 170427658059798) (lf 122604673597448) (lf 170427658059798) (lf 170427658059798)) (node (lf 1892455) (lf 9003056020057410568204) (lf 1892455) (lf 1892455)) (lf 3473689)) (node (node (lf 7822122132367603810436) (lf 131951865233436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1712209) (lf 1099000915765919782) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 765703198936973348) (lf 132507057873069) (lf 132507057873069)) (lf 3162443)) (node (node (lf 10537361549) (lf 8855220876281263800364) (lf 10537361549) (lf 10537361549)) (node (lf 14295802005) (lf 7231754255613330292744) (lf 14295802005) (lf 14295802005)) (node (lf 8121131109) (lf 891803990382477350) (lf 8121131109) (lf 8121131109)) (lf 3441021))) (node (node (node (lf 92918464454789) (lf 9150539902853831098384) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906218155) (lf 1835104) (lf 15906218155) (lf 15906218155)) (node (lf 1135030266232520860) (lf 882782497342259212) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980549853) (lf 9002902918560800620594) (lf 16980549853) (lf 16980549853))) (node (node (lf 44533509398541) (lf 138548666662936) (lf 44533509398541) (lf 44533509398541)) (node (lf 16845856947) (lf 1004400582834143244) (lf 16845856947) (lf 16845856947)) (node (lf 9076870068535266164902) (lf 7231871355800711905300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941)) (node (node (lf 963853893275631750) (lf 9298167905236374257692) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 63228026200147) (lf 134155384815664) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194347) (lf 1044928579017981988) (lf 16175194347) (lf 16175194347)) (lf 3342675)) (node (node (lf 122056126677134) (lf 123156845821996) (lf 122056126677134) (lf 122056126677134)) (node (lf 14430036119) (lf 9002677715489687502856) (lf 14430036119) (lf 14430036119)) (node (lf 1135043461982748884) (lf 8560226090190170095654) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 8264825971336519286800))))) (node (node (node (node (node (lf 90119) (lf 6346382602065745772560) (lf 90119) (lf 90119)) (node (lf 6509830169) (lf 9150539918246993887276) (lf 6509830169) (lf 6509830169)) (node (lf 14430150809) (lf 882780298319003656) (lf 14430150809) (lf 14430150809)) (node (lf 16712130803) (lf 8707908129171172032550) (lf 16712130803) (lf 16712130803))) (node (node (lf 756688309476966532) (lf 8855446040869469945872) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189349415) (lf 131955623329876) (lf 26941189349415) (lf 26941189349415)) (node (lf 1827031) (lf 1044912086343516172) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 9002956961756329164850) (lf 1007735) (lf 1007735))) (node (node (lf 79724190736521) (lf 9150548914451132366872) (lf 79724190736521) (lf 79724190736521)) (node (lf 1126002723126591642) (lf 1004418175020449804) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66528037642281) (lf 6567806583544469602324) (lf 66528037642281) (lf 66528037642281)) (lf 3227943)) (node (node (lf 1261025489527685140) (lf 6862963506918730334248) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12470512453668972429395) (lf 1004418177570586674) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1080995317913796782) (lf 108856349163556) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3539287))) (node (node (node (lf 1409392645) (lf 92368640737296) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 116559910174766) (lf 22542605918217) (lf 22542605918217)) (node (lf 67626206978131) (lf 765686706665242632) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130805) (lf 8560226092389193351210) (lf 16712130805) (lf 16712130805))) (node (node (lf 13624369291) (lf 9297861658262689251352) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 123159530176596) (lf 62125695688721) (lf 62125695688721)) (node (lf 942187) (lf 936825693676109836) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 9003074065242245660740) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 8855193845887406506012) (lf 10134659219) (lf 10134659219)) (node (lf 125908377182341) (lf 1044957719029415956) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117024664621465768) (lf 7748434233061047418900) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3326257)) (node (node (lf 6107144219) (lf 8855274917277769089064) (lf 6107144219) (lf 6107144219)) (node (lf 1089990970819895442) (lf 1004423676470984774) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1085498367919587536) (lf 945863679390810148) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 95667175669776) (lf 2617319431) (lf 2617319431)) (node (lf 58827026554891) (lf 8855446057362144362542) (lf 58827026554891) (lf 58827026554891)) (node (lf 9224371956933029609626) (lf 9002893888271801679880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 1044942872669356080) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321394720901) (lf 95667712540696) (lf 86321394720901) (lf 86321394720901)) (node (lf 16241868979) (lf 138554572243056) (lf 16241868979) (lf 16241868979)) (node (lf 7315693605) (lf 8707754992490189996044) (lf 7315693605) (lf 7315693605)) (lf 3195149)) (node (node (lf 1677893637) (lf 8855220867485170778140) (lf 1677893637) (lf 1677893637)) (node (lf 1486246157188947978) (lf 1004396186532397094) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 15772246187) (lf 8560226080294565445652) (lf 15772246187) (lf 15772246187)) (lf 3547567)) (node (node (lf 51129505521685) (lf 8265096200508301541416) (lf 51129505521685) (lf 51129505521685)) (node (lf 16443416787) (lf 1099000918718709842) (lf 16443416787) (lf 16443416787)) (node (lf 16443662515) (lf 1062964968028782628) (lf 16443662515) (lf 16443662515)) (lf 3375481))) (node (node (node (lf 13745036271623) (lf 123154966773776) (lf 13745036271623) (lf 13745036271623)) (node (lf 24741897609229) (lf 8855392020763685584954) (lf 24741897609229) (lf 24741897609229)) (node (lf 139103322218715) (lf 6567707499954620760076) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619420) (lf 990907372917112880) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 11745239183) (lf 119856968712216) (lf 11745239183) (lf 11745239183)) (node (lf 2039977) (lf 1004411577682149384) (lf 2039977) (lf 2039977)) (node (lf 7986798631) (lf 882786895388770324) (lf 7986798631) (lf 7986798631)) (lf 3440925)) (node (node (lf 1237015) (lf 119857237147676) (lf 1237015) (lf 1237015)) (node (lf 1513271053890756624) (lf 1044957720505810986) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 9298240007368016167084) (lf 936839987327189028) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359055)) (node (node (lf 990878240020267148) (lf 8855274919476792344620) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 134704470204565) (lf 9002641686692668473352) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 1062940778772693030) (lf 136905641320661) (lf 136905641320661)) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 85771570872336) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 9298140892434703007788) (lf 1368103) (lf 1368103)) (node (lf 16711950549) (lf 990866690986508296) (lf 16711950549) (lf 16711950549)) (node (lf 16577781975) (lf 891806189405732906) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885787659) (lf 9298239956233342550032) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 131955757547606) (lf 131403384971431) (lf 131403384971431)) (node (lf 1585337444088905808) (lf 8560036924712169029644) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 2056431) (lf 9003056040948131495986) (lf 2056431) (lf 2056431))) (node (node (lf 79724123619464) (lf 8855446045267516456984) (lf 79724123619464) (lf 79724123619464)) (node (lf 12550774941) (lf 1099000914021089292) (lf 12550774941) (lf 12550774941)) (node (lf 13282196222757368004648) (lf 882786895388868628) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195179)) (node (node (lf 84122774184073) (lf 8043555127638289121320) (lf 84122774184073) (lf 84122774184073)) (node (lf 120410953392339) (lf 1099000916571226162) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695761) (lf 120952453464100) (lf 62129722695761) (lf 62129722695761)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 6862963493724590800912) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 131953073193006) (lf 57727112241161) (lf 57727112241161)) (node (lf 67626072694859) (lf 801715503818473480) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712114409) (lf 9003074050948594499626) (lf 16712114409) (lf 16712114409))) (node (node (lf 15944059559947) (lf 92369177608216) (lf 15944059559947) (lf 15944059559947)) (node (lf 62125695639569) (lf 119861129461846) (lf 62125695639569) (lf 62125695639569)) (node (lf 1990885) (lf 1098955282677366796) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 9003074066341757288518) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 94568469331996) (lf 12013723795) (lf 12013723795)) (node (lf 125358554259588) (lf 122606955348004) (lf 125358554259588) (lf 125358554259588)) (node (lf 7315742763) (lf 7748515297854340235284) (lf 7315742763) (lf 7315742763)) (lf 3522869)) (node (node (lf 10537361555) (lf 119858042454056) (lf 10537361555) (lf 10537361555)) (node (lf 64327672045651) (lf 1004418179181199434) (lf 64327672045651) (lf 64327672045651)) (node (lf 132506990739664) (lf 1098986069003108388) (lf 132506990739664) (lf 132506990739664)) (lf 3342697))) (node (node (node (lf 4765048839) (lf 9297942718657935556624) (lf 4765048839) (lf 4765048839)) (node (lf 102815948431499) (lf 1523770) (lf 102815948431499) (lf 102815948431499)) (node (lf 68725987057755) (lf 8560226073697495678984) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 945864778902454320) (lf 16846315707) (lf 16846315707))) (node (node (lf 702640716170477700) (lf 9150368770466037219352) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852154917) (lf 9150666041026793046100) (lf 7852154917) (lf 7852154917)) (node (lf 15906709733) (lf 8560226075896518934540) (lf 15906709733) (lf 15906709733)) (lf 3375377)) (node (node (lf 83418980732527781374738436) (lf 102265050841116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 128657491845258) (lf 1004411579695415334) (lf 128657491845258) (lf 128657491845258)) (node (lf 13429788193594314408036) (lf 9002956945263654748180) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260741)) (node (node (lf 10478164982626875818004) (lf 8855446054063609479208) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 121510330785941) (lf 1062977070374420584) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315699) (lf 1098999263142838308) (lf 16846315699) (lf 16846315699)) (lf 3506553))) (node (node (node (lf 9740061023700435124228) (lf 116557896908816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926672416805) (lf 8855446063959214129210) (lf 59926672416805) (lf 59926672416805)) (node (lf 139103322218709) (lf 8117234002149041668108) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067245789) (lf 1044956066809086000) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1062972116733624328) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 945837291111481364) (lf 15638257863) (lf 15638257863)) (lf 3408159)) (node (node (lf 5838659603) (lf 138548935098396) (lf 5838659603) (lf 5838659603)) (node (lf 16107839632) (lf 122608834625584) (lf 16107839632) (lf 16107839632)) (node (lf 1135039063399366828) (lf 1098969576328445988) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211601)) (node (node (lf 221207) (lf 123156845821996) (lf 221207) (lf 221207)) (node (lf 47834326425623) (lf 666607514862911496) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641205973) (lf 9002812839971183280166) (lf 136905641205973) (lf 136905641205973)) (lf 6346364587667236257808)))) (node (node (node (node (lf 1204359) (lf 8264843985735028801552) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 9298239971626505338924) (lf 127005338443943) (lf 127005338443943)) (node (lf 136354475983060) (lf 747672308155727880) (lf 136354475983060) (lf 136354475983060)) (node (lf 70926621122665) (lf 1044928579018031146) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5033385995) (lf 6862891440528599253016) (lf 5033385995) (lf 5033385995)) (node (lf 130853629149350) (lf 131956428636256) (lf 130853629149350) (lf 130853629149350)) (node (lf 1585337444088807456) (lf 7305676342096147333132) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 1958111) (lf 8707800059272789360708) (lf 1958111) (lf 1958111))) (node (node (lf 114358941221000) (lf 9298239960631389061144) (lf 114358941221000) (lf 114358941221000)) (node (lf 2072733) (lf 122605479002132) (lf 2072733) (lf 2072733)) (node (lf 132506789404841) (lf 945837291111579668) (lf 132506789404841) (lf 132506789404841)) (lf 3391789)) (node (node (lf 10268893321) (lf 9297933724652820332584) (lf 10268893321) (lf 10268893321)) (node (lf 120410819158163) (lf 1004418178778546244) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129454063665) (lf 882803388063301668) (lf 62129454063665) (lf 62129454063665)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 7895981161854204739600) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 117659421818926) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510733439131) (lf 945830694041813000) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 1044932977064558640) (lf 2056315) (lf 2056315))) (node (node (lf 9887580933094851559428) (lf 6420241640352802766872) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11216124826914795094032) (lf 123159932829786) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 133056612319460) (lf 9002812825677532119052) (lf 133056612319460) (lf 133056612319460)) (node (lf 3318163) (lf 8560280156475442823248) (lf 3318163) (lf 3318163))) (node (node (lf 14161436819) (lf 9150359765465805717532) (lf 14161436819) (lf 14161436819)) (node (lf 1468229559387742214) (lf 122608834625572) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040960235) (lf 7453376399873705295892) (lf 16040960235) (lf 16040960235)) (lf 3506487)) (node (node (lf 12550627475) (lf 138549740404776) (lf 12550627475) (lf 12550627475)) (node (lf 64327135158293) (lf 1099000918181838922) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 1062960569982205988) (lf 7986896979) (lf 7986896979)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 8043618164838932889616) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064430763) (lf 131953878499386) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 68725718605853) (lf 8560235080896750436360) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 1044946171204288560) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 774704907479523460) (lf 7822257240352062128152) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 169332575715364) (lf 9298276037806919712880) (lf 169332575715364) (lf 169332575715364)) (node (lf 15906676933) (lf 9002956940865608237068) (lf 15906676933) (lf 15906676933)) (lf 3375385)) (node (node (lf 117108525703317) (lf 117658213859356) (lf 117108525703317) (lf 117108525703317)) (node (lf 1504262754050588686) (lf 1004423674323501094) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 13429788191944845590572) (lf 8707908119275567382548) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211591)) (node (node (lf 86322065875085) (lf 9298239969427482083368) (lf 86322065875085) (lf 86322065875085)) (node (lf 16443482325) (lf 630578717038575624) (lf 16443482325) (lf 16443482325)) (node (lf 8121131123) (lf 765703199339659302) (lf 8121131123) (lf 8121131123)) (lf 3375485))) (node (node (node (lf 84122371432583) (lf 131951059927056) (lf 84122371432583) (lf 84122371432583)) (node (lf 11068532859376786292748) (lf 1736788) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1135030266232520916) (lf 765688905285795852) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599005) (lf 1099005860212703280) (lf 16980599005) (lf 16980599005))) (node (node (lf 18143082815497) (lf 123155503644696) (lf 18143082815497) (lf 18143082815497)) (node (lf 1414197357163397146) (lf 1004393985764278284) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 16577781959) (lf 1098959680723779604) (lf 16577781959) (lf 16577781959)) (lf 3522847)) (node (node (lf 14429659287) (lf 8855401011470265925660) (lf 14429659287) (lf 14429659287)) (node (lf 1728595) (lf 122610311200816) (lf 1728595) (lf 1728595)) (node (lf 909419) (lf 891806189405683748) (lf 909419) (lf 909419)) (lf 3227987)) (node (node (lf 1826971) (lf 116559775957036) (lf 1826971) (lf 1826971)) (node (lf 16577650899) (lf 8117233999950018412552) (lf 16577650899) (lf 16577650899)) (node (lf 1135043461982863572) (lf 9002893904764476096550) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 83572547584016)))) (node (node (node (node (lf 872488965) (lf 6346436645261274316816) (lf 872488965) (lf 872488965)) (node (lf 126455112851590) (lf 8855274920576303972398) (lf 126455112851590) (lf 126455112851590)) (node (lf 136354475983000) (lf 8117315064743311228936) (lf 136354475983000) (lf 136354475983000)) (node (lf 1693419988264583272) (lf 9002812842170206535722) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11476770955) (lf 8043483061248158040088) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365777) (lf 138554572243056) (lf 26941189365777) (lf 26941189365777)) (node (lf 876645) (lf 9002776796880513089548) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 8707854102468317904964) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570207763) (lf 6862945485923151052828) (lf 5570207763) (lf 5570207763)) (node (lf 178126521409540) (lf 1004413777510744084) (lf 178126521409540) (lf 178126521409540)) (node (lf 1117024664621465828) (lf 1098959680723877908) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178801)) (node (node (lf 1253525) (lf 8855220874082240544808) (lf 1253525) (lf 1253525)) (node (lf 133605361344659) (lf 1099000917779185732) (lf 133605361344659) (lf 133605361344659)) (node (lf 132507192107241) (lf 1044932977064558628) (lf 132507192107241) (lf 132507192107241)) (lf 3228003))) (node (node (node (lf 882786900221427845) (lf 9150359758868735950864) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15637749897) (lf 136351119769646) (lf 15637749897) (lf 15637749897)) (node (lf 138003407855771) (lf 1098953083654111240) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255266907) (lf 909834881834975280) (lf 8255266907) (lf 8255266907))) (node (node (lf 9887652997286160605188) (lf 8264916047727113371672) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3959840787) (lf 131956428636256) (lf 3959840787) (lf 3959840787)) (node (lf 7047258181) (lf 8707745985290935238668) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 9003074078436385194076) (lf 3227913) (lf 3227913))) (node (node (lf 1946329107) (lf 95667980976156) (lf 1946329107) (lf 1946329107)) (node (lf 126458200121478) (lf 122610311200804) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040943819) (lf 8117477200926966628372) (lf 16040943819) (lf 16040943819)) (lf 3440955)) (node (node (lf 14698373275) (lf 123156577386536) (lf 14698373275) (lf 14698373275)) (node (lf 64327135043605) (lf 1099000918584492112) (lf 64327135043605) (lf 64327135043605)) (node (lf 7718199347) (lf 1062963868517138468) (lf 7718199347) (lf 7718199347)) (lf 3506545))) (node (node (node (lf 13355901063) (lf 9297996761853464100880) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 123157785346106) (lf 1417261) (lf 1417261)) (node (lf 68725718556701) (lf 9003074032256896827400) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558109) (lf 990906273405468720) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 122891) (lf 9297996766251510611992) (lf 122891) (lf 122891)) (node (lf 170432221560870) (lf 1004393985495842824) (lf 170432221560870) (lf 170432221560870)) (node (lf 7449944167) (lf 9003074034455920082956) (lf 7449944167) (lf 7449944167)) (lf 3490073)) (node (node (lf 954848893111279762) (lf 136349911810076) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7584096337) (lf 122606955397162) (lf 7584096337) (lf 7584096337)) (node (lf 139104396091621) (lf 91262686642212) (lf 139104396091621) (lf 139104396091621)) (lf 3244363)) (node (node (lf 14832345243) (lf 102266124582956) (lf 14832345243) (lf 14832345243)) (node (lf 16443416725) (lf 7674476113383164837896) (lf 16443416725) (lf 16443416725)) (node (lf 8121131093) (lf 909818389160394790) (lf 8121131093) (lf 8121131093)) (lf 3539325))) (node (node (node (lf 92919001391241) (lf 9298113855443775946768) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125901) (lf 1966192) (lf 130303739125901) (lf 130303739125901)) (node (lf 1135028616763703452) (lf 891789696731217932) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980484317) (lf 9002920932959310135346) (lf 16980484317) (lf 16980484317))) (node (node (lf 44533509398537) (lf 8043735262827291246616) (lf 44533509398537) (lf 44533509398537)) (node (lf 12550758555) (lf 1004410478438940684) (lf 12550758555) (lf 12550758555)) (node (lf 1908841) (lf 7748380189865518874644) (lf 1908841) (lf 1908841)) (lf 3309861)) (node (node (lf 1253401) (lf 9150666010240467468316) (lf 1253401) (lf 1253401)) (node (lf 50033483997203) (lf 1004410480989077554) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194343) (lf 1062942977795899428) (lf 16175194343) (lf 16175194343)) (lf 3490133)) (node (node (lf 2214830105) (lf 131952938975276) (lf 2214830105) (lf 2214830105)) (node (lf 16577650839) (lf 747672307484622856) (lf 16577650839) (lf 16577650839)) (node (lf 2023543) (lf 8707800042780114944038) (lf 2023543) (lf 2023543)) (lf 8855121781696298680336))))))
set_option maxRecDepth 524288 in
private def p35093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bde3e986f68d4f1f4c35347758fa61dd2345c7eb0d151e963f2868a8f471fa434547a18fce1a2a3cfc7e10d1512a63d084a88f3b1e7c254479b8f3a12a237bc79b09511bd63d284a88de71e8c25441f18dea07c2378c6f303e11bb637b81f08dc31bc40f846b58dda07c20d6c6e10359003635a800c8d631ac400646af8d5e0032355c6ab00191a9e353800c8dcb080c24a878f0fb61b940d281cf0fb218f4333878d0fc61cec16882f482cb12140b24f8d89a63e327c9c2091f253eb629a8fac9efb17447be502780ae3caa7afc4851ebd409601d832c9dbb134c76e4ee9807a3ba2220c48508813b460518ed08803121c2004449890a1122222c4850889110e2428442888f1214223449b8906126a811c03b1dc13b8e01e8ee2a04313442fa501f8b0216b280ec11500b2087280dc0ad021d40660c390178f221b6e3e686daa02b086410f84f50531404e2c08298a0230a5407580e701011bbe37781f0a01f00bc191500d89a21484805c4b30be9402639b87858f2e1e1239ac7cd0e69401e02c81fc9bef16042d44cfd99fa37da802c3d902bd0cc626b8330a007156c2af84b6a0031a6414981fc9be3018427d833e99ff03ac074801a99fb33f467f83bf1be133f61db83b319f93ffe0738efc9d330edc74c4e9b877e0edc74d4ffd837a3fee07181fc9ff3133c2924ff78d46116c7f482030f32073c375c7470dd53f4e7e98da719ce0ec46d44ff5806e0cba7f9c4870906105a7f8c4f10a493fbe2bf857d096d3fb630c8feb8f221f2e3e687ca9fd3080c22d84929d77015401a80809d43355475083b51d753f8e34686809c0717447f14df79a06380c1da8df69fcf2cac5e383b5173d3f967258d1f076a39b27f1c13707493f862a384b69fbf14bc04784a904921e94389c7450e253f767ea8fd89fb7121c241841a9fb3015410f4fd7890a121c1d04fd589f213d434c4fd39fa633bc1d68cf09fa70eec1da8dc29fa3138c024850f00e23f3e3d686c18f161b027e6c035033a021a7e5c4ef06793f267298e5b06a239927e3c4f104353f162a380a904b53f0e34d85db0ccd3ed67da8fba9f8312fc2874fbf852e3ef62c28583096d3eee047824a9f7321844a980b313d53ea61358fa89f6f12fc1914fb58f521b127d9cab9158e113c55f4fb18d3a199a7d7c02b1f553eb604c824a9f5713141924fa9898a14bc047802b04961c3419247518f161d427d3c63307be067c0af8fa5862e17da7d1c4d50cf617d27d0c67d1f3f0f5c2fb4f9d8ea61b563a286d49f3712c425986569f3312b425786569f2f05340e74f9581ce044a7c9c6a506ca12527c8c4c506413e3e3d486f89f1b133c6d64c45988a164c6184f8b9ed61a627c4c487067d3e1e04c82489f0b27f42a68ac29f073e0c26584c71d4d3e0e6d684c31b5d3e06118822b1ac53dfe6c282271bb53df609b83a89ef70094190806d1ef31af43a54f77804a0c827bac0a106953dce243817b003606bc0fe471b8fc61c6a7b8cce5044e33e27b7c78f1edb1f6c3724f6b8c8e191632284b69ed311444fd4f6781ce045206bcd8b1bc2089c61a40d381a6004406b4f6581420d327b1c05b067d3d86050834e9ebf19341ca84448f2b1e5c3ca4f5d80721c2c00d4f5b8c8606ac17a46538ca63d662be86989eaf121432a86989eab00f41964f538ba204dc1644f5181ce043a7a7c4e9009e0cda7a6c0a5096209747a5c1b700353d261138f47841a3d160378f438df61af63ea86bc9e8316042d54f3f821a033a79ec64b0d313cee2aa8f398f661bf279bc7810fc61b5a79ac23504193cce33185569e63007c07d80b89e5f19fc2b54f2d846609841064f2b89560cf2794c4a90f621f4c3cd4f278a5a154a792c05300a23c8e17f81fc9e431c0c3d84f1f86423c762ab8f1b8e9a1ece3e287b28e1b3c6c386475d8eba3c6e3e987489e3316241b74f17839602f278ac75d0fa61be2789c01106593c4601582671e1f13341064f0d831e07f2785c4c9005e0efc1924f098b3e1a62783c1cb017d3c160b586011e07062c3108f018dbe1e5c3e74eff87be057a77ec58105350596324844482bf0594009815e9df73bec137826d17c93bee5eb82711825022e04f80cc8113022c00780889df3147c314c6290d313bde278823b0ab3017410f45558ab2127c2aa4ef58e1607f40c8815a9de714b42ab4ef18a8e02a41a64eef89461432385c129024e07f235cc6b90e151d663c587588eab1f4c3ae46a98d521d52776c0011dd7139410947a98fa61c323bcc17703f91ace35987788d5b1ab43d447578d5a1d5a774c3dd06553b9e3af87c50eed1c163ea87049dcb13442698dae9dc713643b14ee189a60cb23b1c3e7065d1ade35b87629dbf067c0ad4edd87ba0cba381c7d30e051b463c9856f8f7a1b420bdc17902f6006a2b5c56f095a15aa76dc48501ca006c1cb84450886150c1a64ed982ea05cc00d4ed78b56133c2d64ed58e761f8c3eb4e1982560b222fec07900fa006a2fbc5fd095e17da649cc9d192609cc70c4c9d84de09b41308c9c9da731e46c9826b1ae13b4614682549d9f37546ca827119153b36139826f195d3b2e25982209d1b3b2c71c85971d193b2e2c9858f1c6d3b2653f8a7d06ca2182763c05900ba07f2762c03b06613b0e7618ec5003e008c6304ec59d862fa40148bd49d870084013802d17ad) (ReplayFast.packedGroup 6 0x11c01280711ef20c7a897c1bf0caa1112864c69f219144b607180e5003544ae03d8077003544a60d2863d05e9449e302817105c544961859070a24705ac30083f0a2431cd439f47a58e7a1e927c3cf870cd51e6624b91190e731ce43cc511f878e10027aec09f1eb9447604f80d4a2370d7c4ae503b8406069c228903b092544660b4860305c5445e88b827304e2364288bccab04de321a88acdd11cea09b466d4f859f0a2afa49cc933141e114449c4933889e117449951138a9a19aa888c44f114d443e31d9048a21b081c0c5510b8c02187209ac16921fd04c609a813103f944261c7841ea20f00dc043510584e23732881c8fd08ba226a880c011002a021a87fc6a320eb081c83a50fda02a43ee007801501a943e60d981fc88d311a424d50f790d60d8c54e50bb82e242ea87ac09f21e714f412c50d984b2028c04f81129f2f171c2fc46f1855202cc63c46d1834e11547cb45278a4e12ac294410582e218140f8873705c1040e378810281eb0824368810481e7069410080f5039a03cc07c86e38dc21b6c0c240f58dce1b8c36d86b501ea0612372d0d903720b12344c6e50d122b12878c4d50be943be13e856aa1b33d4c86c82c68d130c2c34450ed8a8a096a344c65914c61a2422583130ad62804156854d057a38e41628013003206bc09580d103cd1a2632c868915820c4c2b58a01055a153473884710bee2aac2f08e788d131a241898a00a1d30dbc24d46e58dca21e23f5c1cf03de0612372cac50cb21b9418480d30ad61fac873c2ad140119a631d86688fd725b43f58a008dcb2b1437290e721d210444b6845f155543a6874896ca1d71b7c39b50e9840223ec531814302d20af431e81a5030e0bd439e86d8a0a7414c0ea50e78dca439c4b6820114c60af431e81a505ea1d043748f9708222aaa873c96d040223ec53190e58286438e15e90e18c7a069417a8fb7039d437e1678c3ea1bb2b0422e896c8dcb2b041b28a630d3a1b944b650db8d3e1b9286cc5cf0889435e01a8082a1ab3dfc041479386ae1da63b48792a1a706bc0a981e6a1a30af47ad50cf88b2081c86450c782e2431a866c2d90e561b62865c12b0589265615782ad132943262498f870ccd431e30282bd218b0b84861c7390d1543061d483e8a0931a7c82450bf8536085417650bd8b8e3e8a85dc60505c142e600b815aa16f17840a68d54a05f40bc0e6476d8dda1db285ac1b903f942ce37581d09f6f1ba43a047df834a18f43ef81d09f271b6c37047e7833e057a344c54d055a0d9434f8f931f6e1e4c34487e6a16300e406646e588ba1b92843d087068d42be16382c502663d7a856c0b921571b343a9400d801a1c42854c6ad0e95429e13f8f40a14b00ec19850a3806a3dfc00d50a1833600d47bf8080a13f07d408a509d806e0caa84dc5630b55426607181128d9f1b3c1ab5097989e302c1148c1c8da703743695095835e06c42fe5093818e3dca848c1af0362006a378c56f0de1405e24b90170319423e3068698a11b15ec1ab508b8b961a62145c57b0515422635686faa10f1adc3795085805602f2367c6cf0205420e22e869f09290bde0d2863d05ed420629e8256993309b464c4779890e1de283fc15502a2006a83ec24505ed41ee3a287a2a0f3126c0f28f94a0ef1e843c183f2a0eb125c80b818a9f6f1a947db8f92a0e700ec1955071852a0a6c2c1825aa0df0744836cf6d0f1e1242835c7010ea51b463688496a0d301f40648116a0cf195422450658b5e0a0408b50638ac212da830c0c90186006a82fc449088e0e3c240505d80fe043a82dcc811932098465350598072033a82ac64f20a9415e0728114a0ab06dc1618306a0a71b9c36d81868fbf19a4375c6eb0fbd41460b381fca09f0974141504d80aa0872825c2691bad41267db8494a08f13c410e504589ae0ca2821c1a1011111ce239849aa0833ce42ab47bf82ae079a2cdc7bf0b3540fe0df8655088d40f60738298a0773dbc0e8503981ce404a81bc4d10a4940d6019903381420352818c18d039e40be7b686d88f7f125c3ca87be8d9f1d9c367424d81ce0934809502d89a60ca2815c6b30e9d40a63e187a49ffb124c7dbc6691f0f1f0c3c74f81845e36427bfc05100a607f27acc00d0de53d2626785208f8307c43d146d38206166c36987c09e6736142648d949e5b1a7c22e84929e0f0ecc6874edb97d20edc60a47eb8a9a02cc65647e981d20a523f3c7bb0b351f962c082968fc71d0c3cc47e18e760bd23edc1370ba20b2a3ecc0e31db51f560118f488fa73e047bf47cd8d46124a3e2c0271e0d1ef62618f328f2f12147fe478b804a3eda323c6471eb11dfe29a8f868e8f130479646ed8e8e1bb23a1c7470e851ce63a387388e5f1d1c397471d8e8e1c72369c7470da507c63cb81f08ed71e5c3bf46e98f2e1ba23a2c7970ed51b7e3cb86de8e4f1d1439347018e8a1c02366c7450d991b0e3a286c2801b1e2c00647738f161dca365c78b0d951dee3c5877a8f771ef43dd47698f7a1da2396c7cd0e591e0e3e687828f871f6c3ec473d8fb61cf2395c7db0e551c5e3ed87168f3f1f8c3cf46b58fc61ad23c0c7e30f011d9e3f187668e771f8c39d47318fc61cc23dbc7b70f851e263db8788835b1f140d647718f8a1dc23afc7c50ebd1c8e3e287228d931f14364476f8faa1dba390c7d50e41)) (q (ReplayFast.packedGroup 6 0x1b2c05e81cb18b6480c6168535243f3eec17782c48a530b346218af11db6083462e82230a52167c84582c8885f024401b803d17fa30549008327003a004c0078273085e487605e81cb0b6f0f5462d45298a4614a425984eb05960bf4314442f8a5a131c13980910d8a1b3436587550f6a1bfc1a385530aae3b6c1068425085e162434e85731f62317411185230fae13743cf85b70de5485e16582ef05f2485a90dc25f04e6099c62f8c2d243314f49025217a3fa30b290ac52b0a6a2fb413e825b05f20b3c5f8521385f20b12908c38900120cda794cf29241d483629a808f04ce0d1c3b287130d9a1c0412480b9054608328fdc377089647ea905c53d04fa480c897825aa40b0be412d52038cfe47da900c327065147ee2208425154947de29e827d0ad947d629e8568a3871be41064edb8982083416682230452310c61282c90966087a754c53b069934f612c84b1043934de2a3834e999312ec8e1837fa1120832193c03b006e00f400e80130022003c25784d909ae0c9c2698a7706fe0edc66491f71db533260078011002600741bf83b71a6e34f466f83b709720ec464584ad095612bc66485bf059232da664ccd9046a3aa410686f90dfe1b0437d86ad23f6332419f83eb0dfa1ecc3ba811f071a108c16691f5196d47ee8e3920d19a547d61a79205199612649088cd29d53097c1348c9f04b60be48fd4d3d801e0044009801d06fe0ec41db8d371a7a37546e78ecf095a12e4754834d1b7147ce11b8d949d5314b475486cd0f6a48442a98dc1237f16248c0c49906d53aa60488c6b1e6203bc89f8dc09a7b003c0088013003a0dfc1db8d37095a12e42558d3d1d520d3475a4eb1859a3a42754c3b71d5209b473c4ea981220edc11a811f003a003c10686f90d4e012419e8eae9a7b003c0088013003a0dfc1db8d37046a12e4139820d0dfe1b043658d3c9a7f14b463591810aa534f61db83b1095a12ac1a68d3f1a7a3ac473980f918d534fe08b85af1a7e31ac72d859110d134fe07c80fb1cc934f6906920b18d60cf47544d37895e47ca635c09101710dfe25791f506fe48022c5c19903f90dfe25784ad097212ac2c5837f18d6481c25684b90956480c11a8273041a1bfc36086cb069a34dc8df8d3c9a6f0ebc69f920d067a34da906c04900de482e077913e9a731084305841898d70d346a0437f86fe356c67a8c6b0a6a342490486aa98d731ac37c85b30dee138c19e8d3898d708d490586ab859e34aa1bfcc6b19ee0ebc678837f0eca1d5436687b10a5a024435592110aae02f4676865903864572355c27119c90dfe2968091068e0de41bf833d19d2138c02486ab066d31ae2968091046a09cc10686f90dfe1bf43aa86cb0f660d1c79880b9017a154c2ab842308a603bc0e185890cb20dbc23f8d448b1712e42558c7118c231cc11a85b3241a1be437f86fb0d821ab419e8c6b09c6471c37b852d0b154846296920f8b1e154a906c235095e12e4167820d18ce09a49048c62a41708341338d0924130be41655207869a350a902c47708f20c441655203869a33aa900cbe917fa12bc16782c917e147fe1688da0a3fb14bc1358fba8d731ae437a51fb859a32da8fcc4e30a1d47de16682c9188547ce6e9801323e547d66ac8cf3059e0b2469451f3859a0b2474751f1895a12ac19e91ef802a0d325eec02900462f728f6c7230e0d47ae00c80d4a05740ac19251e9844a08328f3c01901a147963198fa0a3c700cc06a51e1824a16fc1c551df854e084a8eec6330bed476e31a851e8fcf0f643f351d98e06084a8ebc01501a145e60199178a3ab004c00c80cea3a70c9478d8552a3a319fc2b651a9899e46a28e7c28705654736139820ca39714bc3de51c9884a0d1a8e3c4e3009214341b1806ea38b3ce42a951c389c647062c7850ca37f3cc407d800700dd3bce05e84571de546f627191b8a37701bc7e7850ca373165c28651b789c614328dac2a70aa546ce1ed832ea363078406a51af8c5e147a8d6cf79064546ae01283231ef201ba8d4c5a50a3d1c363868320a34f12c42b6517d84ae45f412a51a5896215928d1c035033a020a8d0c16b2216467e7808186a33b1624286519b89aa19e42f95199809201c28cbc4b50be9465616382c50966005c11046cf811e02e22c5c4e300921bfc37d86c10d5a01c4037850d040a03742c8858b0d9d464e2a380a904b946462c8850ca31f1e143d1518d801e0cb28c5c013065d4626258834ca30f10944b35185823e16cc1c451838a563d927a1cf4304191d5e07081f08d571d5c355518181de3c628bfc4fb00c208828bec4b1002a08828bdc53b1ec145e60419177802a033a8bac0910dfe1b2c05e517387ea45c602b833ea2df1364194516d8b2215428b5c3d5066145a6269914a9dbb00f476e51678f6615428b2c4bb22c716442a951618b8e0b1a8afc08f0179457624c84808d931b2437e515b89a217e28acc09f04a9455e2718049066d45562718fc0a2a70fd48a8c4ef067d453e0928388a29b13641ed8ff4a29700dc196514980aa08628a3c63d0f3d4516018831d20d741ac106439d89660cf41ce8400a28714742d4508b8b9e422a8a0c603057a0b7a89fc49906d944f626c9024a2770da424d51398bd217c47de51378c02186289acfeb0c454236070908ca2671a4c2d44793841203743c98496a263) (ReplayFast.packedGroup 6 0x1d4c3d48701049208341518b789f3b171c165489f913e22f68c88bce913f04ec44f88bd17363e748fe83d5117d47f65e8854b015a1a440fb8bc903ce1a04331896e9f3b0f6c45f48bd804e047c1da8f9d1f5d227e24184850386072c5e4889f17a219f423e489f83962f240e183b7117a072c5e481c30906121423c8f1d113d22f624184850cb211f2449d1c91785169e1688b2683a3074432c88930906121423b847d03860eac1ec83d507860f5c5938b9b17862f440178f0b023e3e720e8c48311ee224c91588fd08ea226c101848511ea069c1d588bd0b4e2f3c225867d17a20f641ea8491164e2e6c3c6878f005e3eac39d8f6d05a21d240e88b8b1eb61ea446a91fd05f22d9a915d22b090e121447a88f106f22f0c7eb8e0323921714914cb8b164e0b445e848bf890a0d2c1a48011095a0cba2d3c69709060d742d388f706be23e245ec8fd0cfe224a44fc3d51735224e44988fd1792120c2428893113e22fc18988bc917f2f2424184851126227c45f8b4116f209b41308b0b16ce078417c8b27059a2e2a45fcb7924522f3c45f8b6704c22d02914c26f168122fe12f853d04b6027c91448bd8906121445e844f117d23fe5e8889d85a62d02449cb4111262c9c47f82cd171622741889160a45f184c20f48ff912623fc593489d91262c9c44e88ff85a62f4244ec893164e2f241668b8b12022f0c1d888ff0906121444e4901890e12147be48ff8bda2402449c3171dfe0c5c5a08bd111262c2c01c815b02560b3c5c54893862a0c5c5a08bc90906224c917845111fe22fa917c48511fe22f2449c8ff1125243622888f4921700f41ee81609203120c243841e91ff09b45bc489f913e23fc485845d121923fe22884571225227647f890108a2227278ec4851eea0d247789191161614ac5b38bcf04d6131478e8fae851703841454ab5890e1214557844f156948b6242848303c611e27cecf9d029d48ae2438a78a4532c2c1368b40a44f16a40fd84d72296409408752259dc62e6a911c6430f4a4342910c09f0a7a15ac186825aa43b007c07c826d1e8601d290dc33b0672003c255832c8da71d4c36186d32331485e1438212a42b0b3457e4edb9db62c2a905c67908ed472624384852391474e2e28fd6a39304b41d14edb9db62bd41198afa9db7472425f83210e921d2c3ba86ad1db6184c8e98af324162c3c1698af4a3bf14348ef806ea417121433d8fa31f4217dc25a85c50b8e2c241d58b0715fa478421283491605474e8e484bf06421d2c3568edb0906121c30987530d86482c20f46d38e961ab43a986c309c6471c024850d00de15cc15682050da52c068e98b00a417121c0bf819d15b246640388b01008e474e6f88af6a39300c457a5191890a444629d8348a15f120c242867f08ed3b9e02b833a9db712fc2439155160237c457b84e50a1d3b2e50189fd089e27ea604c69f0cd52fee14080d297e714b45f8c4c523a51f3622c85d90f9a2fb67f5861c913f227c88888a0894342a4286442f846e4642193c037007a004c0089201075610bc2d984a1064e2fa408f852907aa0b14607837705f244bc600834f1812109429a838b1dce1df23b2cecb05910c9e21782d3064d1c4e0278212864f10bc01b803d0a52004401e80370942486c193842f099616cc90083ab003a004c0078713041a1be43ba838b08460d3c5f9842524151c4e1118765043e1c4a3b2c4b305911c4e76d8bea864f10bc2508327006e00f400e80130022003c092811f17e242bc36286f90f620d3490d84cb041a0ddc5f9921717f62fb45fb921d084a1d9490a87132392173c2208a7a97db088c9018bed17de1d1c1128bf917d6487e278821ea42f14b46358553055e2fba857c011007a00dc250811f024a2fc49008755215e2fec90f834f17e614b490b521f80260ddc1ea912f058942be08f803d006e10bc90084a10eaa00440928bf12436002c857867f17ee48741a68bf2a43b48543be50af807a00dc3d48adb17e2132c2d983270026004400783770aca47dc1648bed0966172c2e78f0917f2487437b853517e60d3c1ea912f215d487625184e504922fac1428220a437097c133920517d915e61098579218b180c86252178efa482e1ea8bf6a3930b2c17782f917da099c7dd4edb844a2fba250c4a1085d1df604891c88943004c01e8037094214a629482cf05a22fa2294cbf105a63012250c4b5059110be1938037007a00740098011001e2ff460a8af1085e312c2508c5f04e6131c29486f9041a3b6c1118c5d069a12c429f8543243914a601b803d17fa047c60a92010756128462f842f1896004c00887a90eea0b346218529069e108c1c585b1242d14a625a8547059630b417791fc894300dc2178c4b182a00f45fe811f24020eac193801300220ddc29d834f084612843d487750716478425385b11886482c90d8c2d1f760bbc16544a1a402004401b842f189614ec1a78423182a00f45fe811f07560c9c00e8013001e0ddc37c82cd1886486c9058529185a127c250838b0efa1c4c90f521d8c5214928d4c4a7071516de2d28565096214e429b8629235110be0088037182a00f45fe82cd1886486c2178c5f01224804193801d0026003c9108529093e48743628755068e10942db521d803a00dc900803d17fa305400882cd1886486c048921ca443024437c86ff0f52))) (q (q (ReplayFast.packedGroup 6 0x2a8e9128bc092670f444998005179a2a8c1ee8b99097a0eac192874b0d5a1d4c36692430c262ec40488ef3090649145dd836d06d603bc2c480b90a16082c59f5245890614241af8a7ca487120c243923b833e107a906c48323561434802c0ef0b120dc2551c02b07ba2e62499c93300522cfa499c93317610cc601e8330926702445e6800523922f0425e8487090a3ba45b98b9915da0ecc7bb8aa3154a24cc3a44893833e224a779c48709ca138c5cdcb571be22e9a1e8c3d1230d24ce1c186a712662e9c0248b7315d924ce020848706751156241848508aa24ca5b9c483090e067420c4a0d967609b45b9493388b62ada1e8c0ad000a07dc1d583df164a2c7c0f38b9b1652401449983d1163612fc01583250e921d4c3808ef304fa2c5458b8747162124ce59280ad03ee079c591842512662c44260802904fa2c549068b169267120c2428a0d126619ec507523384662c5a802c3df2009489e58a8263162d4016588826d162d3c7621291e09de719ec3ba875507560c641e38b23084a1df48f0853516320be458a4bc98d5a14225cdc0910756001425d852d17922c8c1e88b1b00560c943a487530e9a1d5436687b3068e2f445cd4bc98a5a00143be87550f622f245e8c27316212f2629684bb22c62c5a5e1c5c7176704ac1654b9b81223bca2d3c4d50cf647da002c5a7000a120c243817f0c66107a5c5c4851ee9186630c87cb0f412b3633e8476913b04341b645a78b4e2e6c5668b41179222741e28bc3090a3dd45d98b67884a2c2a5a0c3d524512c9e34b848306da489c1b54b0b890a29ea566c5a717362b345d988bf07aa2f2458581f707ba2c9c0f381cb12a52b3658585a7173600140bf81f7090a2b345e48893078a0f745e18b2703ce109491d46b18d661ac2566c5a7173600140bf8483090e0f5420c43cb890e12141e583a31fae005c2598f88913b00140bf88938906121c20c45a797a2169c1d588928b4f169c0188b408b4f2f4444e85a69597081c3518493117b3fac3104777958611d44b445a7917a2c9c5e885a70eee176c5658bc9084a3c745d94acb83c600140bf9004917b2f442d385b30eee1324192874f0f6e178c45e8b270cb22f24241848507b211da45ec4250cc622f45d945a797a2121c24285a68eef2f4424384850eee169e5e18f7d171648942d348ff8f061b823bbcbd109920c943a787b70e921dd4002817f0b660e1c1c5811f164e1ddc5e488ff0bc6184c1ec8fda91ff2f2459380050906121447f83d9159523fe0b582070d3e1ef680c84928eef2f4426483250e921dd42d9838b023e048c002838702d647843a787770cb6001424184851522081c22e81870dae1cec17a8a53061625623bbc7b7099205fc241848703a348bc2f140058f7a2ecc0e8852d159a2e6c47f8bc924662f0c21283ad0eee2d9c5e885b30716002c00283470eba3eaa5b3cb6716811dde29687770d661d7c3a7834700063eaa5b3d243164e2b345cd88ff179248cc5e183ad0f7a2ecc21281d10a5a00c47d587490eaa1dd41a391e101322e2c5b385c702564822921cacd173623fc5e4923317860eb43de8bb3084a0744296802f023e3eac3a487550eea0d1c8f0838b01322e2c2d88b6724830be41635233890e12147be8b8b244a2c9c1668b40a44b0f248e448ffa44a48cc91283d711fd48f602b8f88a4670f645934893877e0ecc4498b26a44b12142419232959b120c2429225159a48ce23b831708f148a6241848503ca11e2566d22523fa2f0c8fd8bd103a2152c3de8bb30d2212145e48681075e10943318acca44b47f45e191fb17a21ef45d981d10a961a4424283d517921a042128663157947f61e28485090e0e8c7eb84af231547ee1ed91878c663fca5e7c4871dcd07468fd918703a20f6c5cd41d1a30e47ec1d583df164e00bc0e88325099a2d020e8d1fb230e0f1c5e187bd17660f5c5e4842507be2c9c08f81d108260eac5e787490eea0e2c2d88fa2a30f47ec8c38bc907b248cc5e851a78956469a8c3d18716162f3c8fe8b9b2417135c81251fd889647ec0e8831b033e2f442438485164e0fa47be82d1171547ee243848523f62f0c7be91c923a648a28fdcbcf23f642bc5e451fba3fa2f443de91faa3fb2f3c90591fd1791482e2418485241547f63de8bb3084a47f41d883ad244a2c9a8fec4851549461e5e787bd176612148fe92391792461c5cd923d23a62f0c91fc425075a2a9291ed23d078e2f0a91ed23907be2f243de8bb3084a074405681f70f7e1214593923b839625628c3c3db247213543de8bb3179202b424381f7090a0cbc7718013164e079c1d181cb230e2f0a91cc679113f0f5c44f523789ae48d61ea8328a3fb2f448fe9233913a2c9a8fec19f03a147ee1d78bb30d2247ea3dec7bd16f22f0a8e5c26b23952de6243848506960d2400c84b507511ef624287bd1eea2c2a3dec7bd1681227e241848508ed1ef601481d1113e2c9c8c88bcf04e6131c9188b67011e14bc5bc81c302ae078c05e8bc90d9a1ed42ab87bd0cb247745e84b79805246445e78273098e48c45b3808f0a5e47f436286cd0d961ea43da86ff0492154c10682a516f148c62428d37815234da8fec029113e2c9c8c88bcf04e61b3c8fe8ee9173547f6241848523fa0eac1d683b317922f44915c67d08f547f6047852f005209cc2638faf0e92) (ReplayFast.packedGroup 6 0x248c88005085a1bf43d9826d098200249188697090616a423d8b15165214bc907848d86d62c8223dc00508f612348e4842d0dfa1ecc37f875104da00a42608485117e0d24295916317962f145ce83ad0649123621686fd0f6609b4260848516f20d2c1a480150a5612c47c4916307561bfc3a88701005213045e28ba9064a138c5ce86f507ce16cc5e9447b8d2e16a400283d9085a1bf43d986ff0d9609b401484c1090612141a5847908ee0d2404681c30cb214ac05a80ef01fa0dc48b68bbc88eb04ac0ad442d805213041368233041910ae1b58bac816f120c24287530e9a1b342154009885a02dc916800888c32f243a5442d80120f6405b442b8f6602f42ab81c30cb211ea1f7c4e5008e08bc10943e589823cd21f0c4c104190f465d48df116b50f3e0f18483090a0f9491543cb8a7a096a1c3c3cf23910d6e27284e302232cb46f88b3681eb0ecc3c540b780122c7c07a811106b62c6c0158005097e0c843a687b30ea61b340488483090a0e1c23c8477215e070c32c8b29016e14b4802854e870f0d6c58d802b000a12fc190874b0d5a1d3c3db87530d9a02440b78483090a0eac1eb83c316562c8c2d983870a12178c2c4865906e211f407781c3016d0e1e58d802b097e0c843a486a9012205bc2428613070a2b6c024833720ee29ea1c2c483090e068420f435b964e04420b6c483090a0f84566411186a22c8207acb1f0012001458e80f502222c6c0b68b2909ae0746243918d067505b62438df116262f3c56d8047045e007c1e58b23012205bc25d852d02da1be48e68b1082db1a9c1c286f68223002458f80f5000a05bc25f802b02da0c843a890af165214b437985b11fae2c8c1be811082db001458e802b097e121c6f88b1302de0eac192874b0d5a05b45e78adb008e46ac90680fb164105b61168b1682232c7c002802b02222f445f941118b222c5a07acb1d0122112c0028483090a03d40e181d1163612fc0158111075611d41928ab7157a1d243a987550d9a0d1c05b852d0a660d84104904882232c740e88b1b000a04445e78ada822300ac25f8487163a37c4589809102de08bc023811106422cac3a4874b23a61c0c3aa86a70d5a2c8c1a3816d024a143c28685330d4215e20e8c091000a05bc241848507962c8c1ea8477215e19f45948b2b097614b42d9908681eb00142438b1d1be22c4c048816f090612145e78adb003e074458d8111097e0c84595874907ae1d5423d83470cf203d20e8c483090a0f5423c4111897a011c117801f01220c843a487530e961c0c3aa86c30d5a084c1a3806f0a1e143430180e10aea14cc07d861720f60d62004c3d100122c9458f811116562c941ad81d116562c9458d83b9090a0ddc1f48aa483a3121c24281d086b7121c242842503a32c8c7be812382462c620b7c48709ca138c5898df11639048e1678b108243257c2288a98822312148fe8b23084a29ea07bc487243503d62968b288013002406fc3dd1125002649983d1000a48941c384bf0056002406f8baf176e0eb42d983250e921bdc078c48709ca138c5a88df11741037e0158005097e4894243809102422f1c07a83b90f1603c43a487530e961aa438187550d861b34356834701ee10ac06f8111174a37c45aa84e5008e084c898850f0a1a180c2ba81690c2e10b2088c4e300920d540888336824300ac1d6877d0eba0c9207ac005097e48942418487178e2bac1dc819d179e0c945d2874b0d5a107c924861316aa45541168b74801324cc1e883870056001425f9225094600245d78bc7012214c429983b9064a1d243a9874f0d9a1edc3c480f515d62f3c5d28121009e49245aa4121a44a2f3c5d286a9175e02445e384a709461a9c19b811902de0d0c2308b3c81eb489407a80f916e9044628780710c2a185c8c7912281eb0ee4078802b097e0c943a986cd01ee1d2c35680b7038a2cf411a865f2356185430b80450f8103c625f804301e246ac06fc23516790026253893307a20e1c0158005097e0eb419287490ea61dd43668761176e03d457480df0716002c0048121024615dc08880f7039203c48d58235167107263b6835681ef00ac0e480f7016d044605681fb06ba03ec088886081bf48bc2bb84290c7e00ac25f83ad064a1d3c3db87530d9a1d243ba86a9094e113c2f186150c2e1e7c3d1878d0e8a037c1ad81d107de484206fc1ed01be2e4424b41d18e8a07c4246835681eb0f443b08bb712660e1c0158005097e0eb4192874f0f6e129c2418487033a03d4917844f03a148be2418a7ca423129c2519210a0ef0e0c19a86a6972300ac2288b9081eb00ac25f83ad064a1d3c3c487b70ea61b343a487750716002c08c819d006a01942418487245e03d25c8c361016d03d607a8b388f031a848d0465f897e08d428744618122120c2428065006a067407a8615156e23d487f818906a21b5c3c083f281eb178c32f815b038602f405b846104da0d8406e80f48ec32d9c49943878906121c5c983870c2648ea32dc48709ca138c5a68df117210e1e5cf9225172e00149258b7f02560e1c29a921316c1137e1198b6c870f0ebc21285b3097a1df43b086b70f6e1acc37985e3070e0e2c26f84e109c6196c32f816f20ed492e1678b348d633c7409286b0885b10b421587c0a49300d40cd92478472491602a8086a487121c5ae8df11755)) (q (ReplayFast.packedGroup 6 0x10c2608235029246647e886bb0d86184c35487af066e143430086a105a6050430e86a70f9e1dac1e0837b0dee0d147d08bb686b70d6c1d5918707a30f445e683b717810f461de83b1178d0d6e1d58487090a04468c583a281bf1d6437f4045808a024e2438110808b024c921835b01be2b9c02184ff0aee0f4416782d3126601122bbc023098210bc13787af0e020f921e8c48707a1024e27f80930eb90d6e2438b6f1be22d22049c093059a0112049c6330906121c2bb85c70c66121c1ad8df101250d6e2e38fa30982037c573804316922d6c217908906b5024e06f8ae7004608d42608b6f0126487425882c716021d8417782f917422d8c3a382611f1e3eb22bbc17f083d14c626c8ec4879f0cec007832e86b72d3c06f8ae7004608d426083e5239a097c1348b01168e027c17c825b059612c400b8f8881bf2f3c59b83cf17460d6c06f84ab09fe15dc077810d16022dbc004826d004e10b437f86cb0a6219ec8fb86cf16c515de5e783cf1746140e241836c879f2f3c5b7859706ba13fc34b85ad169e0d6c06f84b1090a2cdc11985030012155c5808615079e1d8458c8ba71742109411c89cc8a072f3c5a78b3700aa037c25981fb059a011411c84e1858e10a617c901487e70784858435b979e2cdc92182d301be12cc27f8557059e3864022416f8066027c79f40f18342021a021c4dd09ca138c0218ae701bf48f45af40938d2e07ec5a782c9058e005c17c82990441010e27184e509fe010c92180930012155c580835b033e00e4167804502562b32049c4e309ca010c5c89242808b121c5a0404389c6139406f865b004a138424e84a5090e18fc0b788ff07560f5c1e383231de62c643a4811f0eea0e241c58425085203c49188045030606041f987870dda010c35380930aed01165c084e509c623fc1e38b1907ae3bcc25283ab0c7e05bc08f80df0cb6009424e83230e921dd41c5842907121d4c36186d50c661384241814f08a2011428189109703139427188ff078e2c641eb8ef3094a0eac31f816f023e037c32d8025093a0c8c3a48775071610a41c487530d861b5431984e1090605fc0a781c3008a140c09048ff89c6139431f816f0c66037c32d802509c212742528483090e474c20d8b1902fe0ed408f83230e921d4c3ba86d50d860e241c5814f034e011411a835a808b01d40388201008a010c47f83f281bf13fc06f84dd162a138c2728b9124860f6c31984d90bf2171c5c082cd06b52e46169835a81bf037c2ab4b69834200dc9234b5f96262d3a5a0cb811be22d2a58cc48716aa37c45d24b15890e0ce2573c48715ce37c456f4b01890e2c02589c2391fb124ce2ab819f12652be638186ba95d308a411a8ade9267155c095893315a300e4566c1e102b524ce2ab80091db6242c57f4893896a12bc2b647d5813e48121adc48706b51f0609581e11dbd1db604f82588ebb155c31fc6330c7d1d6e119823515c11bce361875a8c7f067c1ef8fda8c2b0f4c8e44557801200145798b110c2a2ca42ab84c10c7e2c6c01883210e961ab43a9870109aa1db458a8747162d18fe1ed90a48aaf2cac2ab848500122bcc30a8b2922f62c7c0028b11098205bc3798b1b00621d7425684af0f820c8c3a4863f0ded1f061d583b31fae2c8a3aecb1100622cac2ab84c1064212148bd8b1f098205bc3a4874b0dee1ab429a876d16291bce5938b2b0aae002457986151652001458884c102de2c843798b1b09ae1d743cd86ad162e1e8e260823323711db6260816f0a7a09fc919919d0ad11d76242800915e61854594917b163e1a5c2958535162a09fc2d685688de7155c242917b163e13040b7803106421d2437b852b0c7f14d458a827f013e096c16782f916311856588875d0c7e2cac2ab800502de1304379875100122bcc30a8b21164e2c6c37ac031064118563ae816f1656155c3ce87b30f361ab42c785090a9e18543318b1b16822c9231fc0051622130437a84d90c7e2c6a3b0c4851ec11d76296852f163e48c458a46f59622002457980050dea2c6c01d91b28deb130431fc03106421d4c3809233041a185e1378b168c2b1e7437987b30ea2153c2ec831c8aaf121c24285b30b6a2c8c7be8b188a631a5c24185a906d50f8e2c88afa879b2be49188b0287070b24183433592022dd205bcbb5084a2f1205ac3c723a500260049191016e02d458840bd879a474a05bc383016a00240029231165e02dc59f80bd066a2cd205ec52f04d6023c25d802b0a622d149128b3d075a3ebc7d487490ea61d3417787750d9a1ecc5e180bd0aae2ccc22b91e0816f48c459783e3166a00ac25d83d9064214bc135808f005602da2bcd0a91f8115de5b18df1168d14c61dc91cb1e363eba23dc5df15a10e0e05a8b42866b0f7445f40b5801200142988577066a2ca41c180b516f22f121c1c48709ca138c1e840b5816a48c42ba84c1090a0e0c2958348816b023c91885750052130424286c50df208341f2822304522bbc5ad803503363aec07780b503860d2c00c815a87071ea437b8fbb0b7e16cc1778b8d17862f4a1c0c0470fa90cd62bb852f011e002491885310aea11ec0148005098202b4141848516f20d2c1a48b75002a12c47c48b6f09c6121c24289fb13f20e0c19a83811eb10f8e1f188be8aef0024918847b16bd15d6139826716d114c68c8800888f7) (q (ReplayFast.packedGroup 6 0x3bb419044a189420c825c6c4ad09562e325cec7c70c392e4e02387490ea61d2c38186c30d5a477a5c8c2a70a192e36147821d1703005412c4b7f854a27c25bdc4af0956087c00b82ca835f06bc09c47d983ea1f623cbc0230f2d2dce103901696df03ac85f4b6d84d63f7a5b5c4c51e3d05b6014816c96cf12ec8e047cd8d361f325b1c4bb241d10be25d842e96c3113c887479386c21e4a5afd11722292d7634e911296b71a7c8674b5988be42da3c4c1330f112d5601491cc96a712fc8074b5180560c9237ac4cd0de92bfe1358afe87cb008c1f24b27a0462c9a5a7c03117b92d361019082969709fc87a4345868a2d625a4c1f502252d1e07e80ff17ad2d066b78ce1077e358a596c4bf1eed2c6601d903296030d844df4aff811e14bc124443388660d3a57dc09f04f6014402a8f2520e209520b1c70b02c52bde01a819d02c12bbe27584ed0d312b9e2368ae695d7180c1704ae9813e026c14c4769892a1da41ac4ae7871e2b8e0da844495c31a4c34785d31fdd0e7602f833a82f3005c0bc839c95bf08fc0444ad989e60cf2566c05b03f9273607281fc92e70ee41df8d5092cb259416682d31d0925966a582cf1a4923fe47f82cf059a34ea47fcd2305a639f23e0c7c11d1e0b4c69447c1859e0b346ac4797844e3d0c03541759faa087c0ba90068f1307dc3c3d08b05951df6452814912e50b6615e82d88ed716b4120857f04411d866a28dbb05a63ae23aec09f04b51d6e34786808ddb1e5c895848521691b561b481128cb7080c0e7463f8d46442a30ac2d305a22cca2ddc487090a11445574577890e259226fc44f11f9118e13f80d08863078404f827b216110a624384850b8a0ea21adc7cb0c3905062e382c8822313fc3ae91fb022205045ce84d5166a19ec1668b7f0c66053e2e385f4828304448fd8b35098202d45cb814f008a010c214811f005a0d6c10686f908622d842318aff17162e4c04c814088c704448fd8043008a053c59a84c1085210c45b0802d016a2e5c1ad820d0df2047c04781418d4e01240a08ae4886300b405a8b9706b6083437c9231172614b437b85b10b7e49045bf4429808613fc2ab83df16e62b942bb8b6c86b709bc5b6416d84e633220a7c11123f6137c59a4111868a04441118633029e13fc31f855708c62cc411b838515b9053e2e382c9058e005c0b64111886200c40a784bf068a13fc319863f0aae044419187530e020b34214835b239a10b432d8ae3217a2bba1adcafd06b62b62214c431006212fc02284ff0c7e155c08883230ea61c04021874b0d5a143410687490852047c0a7804923561a9c15680b115f510c60a78af5008a010c25f84ff0012009c08883230e961ab4287850d0d42184c3a986c30e921dd43548429023e17541c28add0092466419b91ab0ae606040c183ed221603743e387d10dda1e7c21885bb071510a60a784bf016a13fc5838009004e044419187530e022cf42168b7487830dac5dc414f808a053c1e0802f022202d431984290c2a0e145754615897e0c8c3a586ad0ea61b0c0218049046e471c9068bb8885302d45ba43c189fe1d720a7c4ff0eba053c214861507822d0a30ac6150daa48e459f46d5890a45ec5b38b388c2b053c21486150eb5196e1ad8b6a8c2b0d141ad8462885300bc25f811106461d2c35680ad0086143c28686130b1210a40228043097e00bc08883230e961ab4287850d0d421d4c38083451686083416686d3171a0d6c577442989aa3e8c33d8281096a159a1e0c23316f5053e27f863f0aae00bc02284bf02220c8c3a586ad0e9e1e243a986d5023e18cc05680431f420f040a7817f0852143411182ec88c708cc1668b6a885312fc2c88b3116ee2e2c1c28b710eb64514212854d08c50f062a584ff0d2e16a401784bf06461d2c35687530d86050c214859116620e143ad83c08853010c24184850a122a5c54983d18d4640ea1e0d19915c10d1627f83450012155c57b8b2d007218fc5ae82cf0f822d2a1a2c045022210a45a684bf07820c8c3a986c307a218545ae865b165a0d1456f8ae92331196e30a8b5d07a205fc3198fda87a30f445ab83d716ba18561698b2c87a304442148b4d078212fc19187530d9a0f445aa848516ce2d44918834b23223dd45a3808d16b62bdc1358f1689c310948d4877c885313fc59383d116aa10a41ed8b5d0b6612f40228043090a2d4c1a88b5124622e2c5a38af7069246442958b5b04d63ca2214c04508522d4c45f835116a110a627f8b2687a3121c2428f7d169610a41e383d08853121c2428f7d1696474c1e8c2d116b90f060188b2c86f70cdc000832286b7015411c821f09660b1c0b6c1fb085105060fd82d3059a05045ae8b8f00aa08e410f84b309c105068a68b4d047218cc0d082ec822301141d58111028205b40a4837b068a0d6a1bdc3ab23a60eec1da91e517810d6e1d591d3005a13045cb8ae5076208d47e88b990c263e821a2c483090e18cc0d0841a82db0504088816d05a62e7a0b6c141022204ec2438485077e3f9c7be82cd171d05060888141166a0efc5a2414182820eac8e98b3c828304441da8b348223011408883ab095e3f5c26c83d1245242740a0411187563fd41d58045090e12141ad8ec5022205060a08aeb076e05b4578414182763b0c1d588bf0636050459e83b7230e2d120a0c0490896) (ReplayFast.packedGroup 6 0x3dfc01b80829b4b2f2401989850d2e00cc86a46d38b2a27ac90286d31b4906c60d881bb06311b4e25684ab0b0e0684085810d1b7e004401a86d314fd49261388c7c8da742f45c6912505561b4c923c8ad028624826d8cc7f04e236c257dcd6d04e231d2414d17b15f5208641482ad05420aac4105205895a16546d292051f2a48f60198dbe9f1f00cc88a4dbf81ce45ec8894da5a08616525d0cda504e231f45d08c749b4b36b46b68ba1845a2e82498cdbf04e232022cac4ad095616542c346af8c0624c22cac6af0b2a3d9c664823b1a46046c07384ad05ca3d443ae830b013e1a5c0fe84d306d603540078013007236940be4f598a9a2a0a6d2c49908060fe47e98a769aff27a4517c9b3053a28ba4f4c2a1055626622cac6af13d6165453f84ad0956161c2558241222e088c07784af095a039c1478f8f217a36946bf8f651b6e14d404c90af1b4237446d884e3009212e44f484d91dd2375436985b5004204747ac4bed837e0c1a38bc03b2229165625684ab0b0e27ac35785951f5a02fc08480ad095a1a5c91e8bed04862e343ae811b061a0c2c0fe816703322a7c4ae88eb03fe050c0c386d91eda1c5c39581d504f2198c16d4bed9f1e08dc5f68dd0a47b16544e04c1180c208725ffcbff045a30427bccf7900e9165625684ab0b0e1abc4f580bf247a12b42558d231a661d7404f830d06161654921c03b01a9165605682ab0b2a49062a689c48b2b1654609523da21e12ac5c691171f1e42f40568da50b2a00ec1b5832b2477103c20882ec8b2b12e426d91e51f4e1652357c6af13d543de34786970d263bdc80049c985d217bc459814913911b4e679859119e916561558dd11b5a36c46e68cf50b2a00941dd86d316a51abe1b786ae93d336b44f48db0a17b2d7c2c890879afe098c6444da58b222fb61328d7c968f03a484346af8d5e12b45f684d10c6a2d1c6d24f8f98263e361328c00968f3b2424d88691de62d1a6d2cdbf0f9a37041388c810eba0c3454f85db15392fb635784af095a12ac5f682411b4a3e342c34c7784e2099463b4f8d84820b941498ec910d242bc24d8b4701fe479479f8f298a5230526d2cdbf0f9a09c4147876d19012fb6357922c8f9b36fc1328d788d5f443c31a85270476443c26984d105560ab425c86af0b2643dc7c68c131baa35b42ef8f288d5f302c6d28d670d13011c6a2447b8d1e3e3a1abc5db17da125a0a3c207028d06b62ed847a828f180c3e6411b83ea42f414a40978d122b5a033c5db0d360374102861d0f9e1f1c36f874503e2451c3cf818703160d5c08d80970c76050c0a38067035a1aba425c1bf036a0c62414d23b10520a74425523b853e0aa44cf48cd8ffe0a7c466523980be0ff419f523390d20a7c517472f8e5e1a2a917c2fb059548b64d982a910d148a60bd841e8dcf1cb43734f63840e180c0b486a3245134ce6998f628fa31cbc3e8522b829a34b2914c4970f22355e36d87350f96355a8cec63d218d3d8e34b833f1ec600548ce4d5795d6061c168861c9a8f355c6a3518f857a2baa699c69707fa2b6400a80eb231d25ce69989731ab1355e2cb85931aad351e6a485911a8d4896073921d86d60452908c1490bbe35642c88d5aa41f1a6c2ed861c95f71a5c019808115f64042906c4ad240b12ac2c351fd99e608b467051fb9dee07f28f0c6a3040e125a8efc2bd1b4547362048a0aa39735bc67082d11ac11c3e390870ea3831a3c34b8175231a087a8dcc1e101a526160ee80cc905b261415282af10593cfe01c8f3e916f08fc66448a9916e0a9445451b382d241d28d4d1470f8d467602f918fa0e23c8c14a518d801e44528c5c2850b0d461e38487591e9d444e34b8d23230e021c0ca81fd014a444a8c3c697002a444c7bf517b8d1e1a5c7ee5113a226348a8b6c63309b5261640f82a71309443e8b68593221d45b66e885971b7d458e24c8680a2630f54839511780c20cf288ac09d03ba0352889c2ff20e1443e2c88dbc979300445e450f593120abc41850cf81f220ca85fc04923553eb625684ab1f5942f617f80a520e142de17f825a92631a8c49850b599ba03e462e500f8d1e403a3f7c7ef055e22a2857c69705920b1c17d812f03f942a60f1815ea10f027c14a5083a032125a83dc30d059541de4ca883ea0a7180c30e5033830e405e0f781cca01f177c2ed8a051f1e285a802c69b142e3fae18b80d29fbf1ea43bf4f178d1e176c78b8a169fb71a5c0f08fd78e16056a7e7c1f9021d3eb67b385869f533f3c0374f8f88de1a024f4c0491a89230e41f88c3143205a418b830d126e3b7c4f44c5199a203e46284a1994321a2441f4f89895a348c3ae809f0616035279fc1e102b63cd600c80cc9e53011c8d54f2582863c7e0ff90529e2f1a04779c1e501a53bb609883a89dbf050c0794931917a125a403c149126118861578806817f12b4255810f01ce161a05dc6030c41000e05f800301753b6e30190c29a8b00946a24ec580ae3f2a6a2c06f1a533de47bb49979fd6125a420c997055e21023dcc5990c421f2c3dc4d2588e20dca691c0e70529332631a852697bb0a3c2c34bd3813e0342358c0910d612f2600a808297871d443c54ba983ea043a3f4c4ad09563f142c387e906992be6012804707de2be40374ba5821a00cc0684ba380ae0cf25d0c4e50a1a1e9c3d687030ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x445404f882b1a45075625684ab018207740ea85868adf0dac7d642df8a522ff41668c4283d3212c22341d581ce20ac89241d39e2a0d1a0c8c1d303d20752080c02d04190206092819101020894080826f193a09b45c68c908203188441e80810462089411982df126a0404508856f05d2285435786030c3e1f1c39891270816282a2b7c83d0202284446081430ade285435787390d0a0624780861e8e730634357c5d5201d15be0a1820102d2061436b8731224e4732080c20101ba0d8408088c105d21abc50a4101828608040b481850dae1b7436d87310d6a15bc3c882e302021a140e2849485bf20b41188225046615c4185831713ce285c31e82df11820ba450a869b131d0b7e4f3863d107a081439c8a1105be0d8434f85d516b628142f7898714291ce639c8a150bb61a6c7828a0b080628140a4818c8e73103c5028169057a17840a490cd03090b7e41e8a1106c20b7c4f34621810222dc31082ab055e08c41128233095e1ce42ea84d10fde0ba483b89950d42180c186861b10821f3c41b879510760d7c5a64739855e0aac11982250c421fbc17490770d42180c39c883b106e272430d48378f8e1cc4893840b106d1ce630186a10d1e080c1af899310820c34340882f0896450439c84949327176c7f68b4c8fdf0abc15582250c4208c44c987ee9393176c2ef884108f620d24c9c1ff028605a40c286d70db21cc43e182dd224e0b8c16782bd106e1a1c417830d10823ec4225845708be20e441a838f225d22de04082ab055e08c41128233095e15c41858317105e210431e869d132622dc2688995905e1a3c34b82c7057a37b47ee8c4093270ba483b898f8c06430c8a048b781020aac18b88410d3a0abc1858231044a08cc25787ef116e263c83b85db1326063631187cf0dbe06260c681eb0311264e09d8149106a11c486982cb0a4e1f024c7c82f081e0b1c41a82bd0bc205246218def1d7634b245bc30b105a20ec1af88b6930f44d424b48b7905e0b7e25784ab0d2e0b7c70c81d921420af44158c18810320b445b8081100a264c1378c9d04da2e3408d82910d2e07f40cc89271166050c4c347eb840211745a6891b0f221e3c07c86db1eda1faa4c6c1ef039d020645b882d095e12b41858081132609bc64e826d04b600641658cb5059a261e7d38c7081030c2c26c84d1050a12b434b898b04de327413682ad16be32fc5c6829104b6046c648801103fa2be477d8195010122de4c5882384de3274136882305f2337c1678cb49053103c0af4823895e12b41378c9d04da096c66f8019059e0b2c65a4743829234b216fc4af058e0dcc4b24191824a02b441681910e8608cc11282311046175426888b70416263449a882905d2285430182df0c3d20a641489871181263625784ab061607744158d01059a0b1c6f648b789a2175411882250466064405682ab116e18844c782e920ee1a844c6498f90521fbc4c3c14317f122de26884ab03ba20ac4c38c2090571a3c34b86930ab24002411c74304620894119882d032202b4411820b105624d445b8a15200a3c5c4c6c60305be186a45bc83d04020ba441488c102d2050c0c28bfd0dae0b3c39882dc90570644257831703ba22dc50c8f171056261e0d08828916f077418582e9058e20a4294882a90471d0c1188225046612bc15582af1046034a16fc7cf0f8e1ba439882df05c60b340f59016904720b418b830b03ba210441190770bb620ac8bd85271c1120ae62e90f71849208e417819105d20b1c41482bd0a52310a3a1c82d032222dc3a1899304de098406985d5095a0c5c18589d70eba269c684863d13920b3417989d50e761a6c3ebc7d70cc91d0e45b85d5105a0644256874304de098415680d3062e0c2c415875d10461a74684863d059a199476a82f28e8722dc069881f0d1e15c418b830b1082261c34e863d0c6626542fb8603218e1a2c4c6874315ce43444c748b7905a064425688b715f6264a0c8c6971e7e0784858819101d202740fe4afb84de09844eec9dd05a60b3471787d51d2127766ad8d09059e1d7417c8d2a916f22dc069491b88ba2d347b781d4916f12b418581e10eba22dc13782611a120b4c71748b783c20c2c45b84af058e0dbc4b248b786c6207a402c989055a2092310c80505561882402c805055a246a416c821105a264c41e82a313b91fc619e80eb05291e6e0308ad8836f06dc2fe470594960a7c44646d39012050c3f8459598ee421a040c69722f6481404041258b2a22dc2ca89eb095e12b425586d3044608e45d080ef00f201fc03e8f8916be2bec1739255204e042c6d890af009e04948c587048ef731841688c7a8e0b3bac35bd1ed056d04964f58afb009e2d7c27284ad09560a8485e85911dd6368438487050ef61adc092858686870fac0be412599121a5c08d81fd097237341f5817b07f202a46e38db7024a16fc1c683430f35373634b841f083a05f424c83ab023204c47788dcd1b8e13846db5255895a12ac7ca8586a4a7013c7754f898da616545d0807d047212b42558f890b0d49468f284db249f0f54195524d85a2338a925cdb319d20b446cc4ba186de2e82924ca4d053e223a902c11b1efd261604e8984974316543698ba113d5369605080d081170c2c0454ba1a21e08e425c82e51b4a2d7c5d09232a1ab49246d64ba19b4a1a5c142811b1742) (ReplayFast.packedGroup 6 0x43a24c7c17f0ae220c44c7820502d21cdc4c386df030e019c0a1831712591e6660c8081099e090410782e70f323106873886a8f331e64156886706be3d8a3ccc6a1106227bc1b28798983302042678241041e0b9c0bf84d709aa1a5c90680bf1f5a0a3c1498215015a15ac33f8b8106d60c5c60c8c4108060fa41bb813102fa07f40d18c4917c6257a624c0bf015a2f8c4ab912320124462620c0bf010215ac1868317015a31044af8bf514b131160bf81430ef9310605f80810ad60c3418b80ad09aa308c4aa8c2582923092611cc2318530514612c5df0685308e5fa8a509833020405f856b061a0c5c056892d13be2fd60d28be297cb2f9411b823318152fae0b48aea97cb36f41188c4e97c705a4573c1430eb127763e187c88f33081c3cc48ff82d2061a460c7c119e51ee647f924a8eb307fc81781868687342c1308cf684271a843dc412588ce111a040c4af0d2e0494040821313d609bc13683430eb201e403f807d241a039c11f8239215e348c08d88eb118232d415e82cd11a631c41858ef49183043457382cd1d1a3a0a3acc12513d609841378213010212bc90680e705ca3d445c090af118209041478758918312b41728b8109a227721a1c17f024a27ac136826104de084c0778081044612ac1a1920d050a0adc38f87270e061ebc460823917462f8c64881d5198d2f8e11c807d01ce2f7e5a3912501a92e3601883249183039c11184ad097212ac7a88b8113ba1344120828f222e23047154a198092264e7d491b68eb338741668d088687020417389eb054205fc092826d04c209bc10980ef0102088c25784ab0d2e2e3490680e7215e264c03c82391746046c0fe8a19192232d466381d50e121d641668c710e160d0c7a74ba18e1605f250cc23900fa05fc0868b47143248a24c9c17f044612ac120820f051e445c4c98e2b1c3a3894011804900de1aec3549157059e0fac1668e2f1a120f7c20e4b8d82fe12b4268823f017e3eb408489dd170300e47ed4b5b9f26061a57dc13303f92be630181691e05062e780818a95cf1a5c0868f5d1a8d2866928849a942f13442698c46942b44242104a0b850e1dfa434c9ef05ca0b9c45c8f6313e51ade35b820c9057008c1f280491e89208e351818b1e021872109c125010220ac10984ad0956161c411826f193a09b41478a0b142a21a411f8efa90d303fc4344a0b992212b42558587050a088c25c8b5f04822e8c66392530e0626563d391b6907b1fbc1064823824a0204415821313e11fbe37e87230565084e3f784d11046084a3f7c21304da327413782e5095e12b425586970b0e0a3c1488241023642bc7bf8cb5107a020a109c7ef047e0dbc25c82230fde134c5a7820d0dfa1c8c37f87510df2084c4ca4a0587b242a2109c59309a613441728223095a12ac2c382850562084c07c8c4518a63eac78583ab07722fd48548c4c84270a145ef84d31972134466987750e06088c25784ab047632340238213094a13a46618fcb0672005c1f583f50592333465883b3229d26563f7823f0fde134c11184b9169e083437c86fd0e061c8c4ca8223095a12ac2c38285056208ec69980f918920754611499597ca285407f88308fdf088c25c89950fde28145aa86f90f521c0c1b785910b2612b4255858717460a147558aff1c4e0a3c0ea8dfc940b16448138cc505ca088c25684b909561a5c2c382850472323c08d804f09d23dfc10980830e0600748e147ef932a088c25c87ef19b600a410686f90e06409c7568223095a12ac2c382850472075470347ef941610b437f87510df21c0c014859705ca26541118831054e1fbc01b8083008201547758a048fdf0dbc25c83210fdd282e2cb8a14932b088c25684b90956090450b85930b22265437c86fd0f521c8c5058587050a0a3c1588aff01f230a250bc98706de31444184a1586de3342505c36f199d28161b78dfe93cf476437c49c9802e020a4cac20d16aa008c5f1482b824a20ac53f499398560a3c611482b895e20ac13785930b22034c185831703ba078477982c7095a1a3c1b78f650936259422384d11d963ada033c83113ea180c0b48066931f446445c482b895e12b44c7826101a60c2c0f0875d1a120b1c415498f86de034c18584af058e07844c38d49059a3a0a4c3c363106123068db8e24916f00c441b47ef9d2e165c7514713a2ce1bf235bcfdf0df1075627487128103049404081d5116e1fbc136826f193a2e346488225017e409c663804f09d203bc25684ab23161adc10948b78fde09b41378c9d24aa02fc08588b713d236fc03d82ec916f2e3425784ad05d242bc65a883d010e444c5c0483d806a0b3463847ef907a089411984ad017e12ac2c38dbf0022495401b803502161a3c34b8fdd1a4641c417c87ef0a4e34041668dec907b02fc25684b9095620f42c34841826648ba41ec0ef050a36fc158801d0e421bec1064837a0d61bd2416c0290d5e1b3a364c02900061abe364820c83ab020409286af04c209bc25684ab0d2e07542c380e70c42003c01c882d0eba0bfc0fe84ad13ba18cc0cc82ec905b12ac10f8d2290570b3470e47ef8c6a45b239cc1a7216619a2357c081024a12b4255898b044a08c42c381d5095a12ac357830d0eba1884691800f043d1abe0ea84ab063248f4310800f0072087c6918beb05f20b3460c462181aa)) (q (ReplayFast.packedGroup 6 0xd0c66282e7115927766e389dc996301cc1a18cb08ccf199c37581ce9b8f09bc6e3434380e6019c4e7913b13d6160425691e51c4e0b9c20790a91c520a741a189b89c5316047148e2b0416289c0a48cf69c5716044cd4e298b0217845134e2780e6019c4e7913b13d616042568cc509fe167c28d8d4923ca112c6e0ce2704de09942ed8dc09c4f176c4ee4dc19b823b3a4eec69b13ba188a662c06700e6273c89d83690b5e152c6628a809c4b069c5f14cc588960d6a1a1c5e102920d0c3b68cc49c47050c4af4669a05219a2377c73d0ddd273e4e788e09963160446449cf93d6273c6584da1853a26fa4e7c073139e0a7417389a8996329f46d089d500ce01cc4f585811bfe146c2d7854b0ed601946588a808ed70454072876a9bff0a744d44dcd84c209bc7144dc79d9e09946e0c76d1b0136866e088f706ba36841738dc10d3e15c447d86030bb618743e787c70f2a451c5a688d50616226a6e0c35d1b420b9c53e8db19ec62a026d0c9eb00e616044d4829d144936761e184489a9326d414e8a309a571db4676c2590146043a66dc1691971308611982251841333688a810e99731a7c83a4cb5a22e2e8c120435b8d360d6a648cc911b7a08946fe4c9da09a4072648c233045a359a620c237045608c46b54c2b84c230aa5cec2871c41277e2f8847a86b7176c301835a93bb27743354641848a0af470f40678c820b9c033887900ce1fdc033857113be0c2c18b88ab90f622ac42949df80e6019c4ef8581095a034c5ce855f061a095c2cacc9d0b292e7643d8b018d36176c0b48603101e07fc0a18a13a33e18724efc067106527660b4860319711f76301922286b719ac1ad87dc80cf019c14f89d493af02cc49f49d580e6273e2c08a24934f3d8c51f49358286246a454c6a3092d019e320806701fa0d8445488bb00e6146c1ae85af0abe135c26a84b9134e15c4069830b03ca126c49a49a7934e176c4fa49a78446322c45b8cc09157180c34d85db228e2e72179c73105e5019e45c864111560b9c03389f2926b24d45094067862e15c403349358d362794496c63d057a05a486242f38e760b7414382f2915719042b8892d02860b9c0b489f301e6277c186806691530b9c5004887a03212423f5c1430fd51fa6422829d1049190632080730b021fa4154829d108d1fa60398641104e160414f899a8c8301cc4c588330b020a8c4ed4621846233ca2b7d06d0cb502fe2448b0081031a8c2ed8cda80e712b4255858700e602fc1728621010101ce0408c4100e602fc1728641010227fc26a854b095e15bc4eb830d06e20b1c0cf8cb512c9190644389ce8adf0b9417489d50bb615c42b7893506160b1c32082a90416477c42d46418d36269c3018c908adf176c34d845d18121f743e59052826b0c342b540bf826a01cc47c407591520aac15088aa80e704d44ec82e505ce23ec350856f010234ac25684ab0b0e039c2b5867f09360d741868317095e27648578ced055a0b9409a84d7099e13542a5868f0ae2180c109889911a6140491188e700e608e408d87e9088d01ce30180e7044612e42558571048202fc107828f222e2e048a087b905be1cd402480750f4201cc2eb86410dee1aea2b7c9d91a5615bc6664d2b99da0ab44ec82e5026a1fd2676c9d905ca04d445c40758686052c0a680750d861d4c1918daf04c2388a66dc45d1f0e2d324ecc081095a12ac4ec8804999f2d1c8384ccd8ad6020249ac935124d275e4eb82a9111d331e0a1814912e1331667b826d18e5201e0a188069987180c2b8830b062e29bc56a8cb9857a18f434d90c315d532d61b08876996305a463e910c8faf18f48a385db0fad324631e91470fad2dce10384970f1e3db40a1908316e607bc07c81cc942336041318c8a926b24d41548818910f221c1548a10918308dc11888c0930f25942cb87c18f82230646089871ba525964b28dc119da0b446ce46f38092455c379806e85bf0b7c7944c8d82d62b9a644cc8d053e322450f4c8d90b632260b4918e98fb176c34d86d90dbe1f0c3e786650d0e18724eac9d50552223263dc819053e251a09ac13514fd15be18684ad0956161c2b7836b01ce08e492a875d052931de1318c7c988331dc2b54135988204d4402d0f505562012620c135010212b425589d98b0e188625684ab01ce15ac18b830d13b202fc310875d001e405469149d981ce1a3c34b8dbf1fba0044838498785a20b4c6cf486993d2262415289d8826b21a409a82e718811e6615082ad109904d6434879900ca02042b886a1026a31dc63d82ad130e019a63dc57110da180c2ed861d0f9e1f1c36f9147031221440a1830b101931de33f90e898a33cbc24d413580ca3b2462882ad026a27ba628c13510cd313e15082ad108921a63cc822302fe020426b84d5095e12b4255869700f201f411c88690b0e2e8c14280e71a46046c85781fd0ad60c5c1868ef504b600640be83eb08060fe43dc8c1919fa29da60cd18703a921a6173886915012f7e5a3836b1f2921a63cc8065047221a4150807d15f228b41b580e717be495257cc1690d4204d48868597131f1b7c3e780ba91870c5c2b548698d421e6403289ef10d2081c2cb8af88f3305fc1738c190f32230c156886a8f331e6460c8081099e090410786a1131e0ab430191190e621f1c30e85df0bb6218c4368c4988de) (q (ReplayFast.packedGroup 6 0xc342c08c490d420ab43bbc1690eee2be4405881115d6177c0a487330e560b62335c0670b0238bc75d86a113d60ab445a8fbd0c0621b42a685db0c3a1f1c3e487310f8644643358665041e112c31d811b1ebe219245ac2ad02be17dc9088811028622d257cc777057a202a473c603055a21ec35085db0c3a1f1c8a38852916b21fc0af85f70a9a176c6ad477783fe05a430181431b82061c42a86d7057a1dda372c6a113d60ab440b81ff028605a430181871f261b5c2ed873111160b8418682bd10b107ae57c81eb13d6160448a82ab116a355c24480670dca107c2c28b130b0212245ef8dfe8dcb16046848d5683d72be42c081eb11d5174e23583950dca174a0f5c35f00ce2be46ab89eb05560bb47de86a301ce161434b8b4700f201f45898d23023607f40f5817d11ca00646e39071224a1e441868899169a23ba0f5c6030d460a1434785710d260fac0bc817b03d6094430e82c511a617542ef92230ba6238c1c788e6a02f16049124d578b022be44758af913d60ab43fa4d09891248924e7c9cf08012d1e6ab8f6695f32a0457c8d0901ce1a8c10385810b061a5c6ab8f671f2a01940198dbf202e08e4691811b168e096c0fe9125061a059c88d910d0db61e44249845d153d2be66848d571ece019457c50178d2e019411c90ff023641426abc4890b020daa684c58109123b247b14c199eca11224eac26f04c2342224bc9d503de125a604c46d1c45125e0a28ff683db05a43018d5683d71f3c3ca849703da07ac60c48bd9152180445e478f840e1a7c22c84930f1e1f0c3c8872d02921784604826f05b5403e33d85fa983b30741188d66a01313ac29150058d1e16848b14fed8cf215b27f4d1d10b5d3f7e1cc85d29f8708241b084969f6305a416c82bd05e61ca27b6c6010d36176c7b64f1789663c5a375c3690ada3ec20e7c1cf0dd63f0a7edc16901e53ec629285ae9f5b0a1c6814f9382d2180c5094f8988d63d7a3dec69f0f793b5634f81431da93e1e0fc81149edb46a48854f5d83f2044a06fc3e501be455a333c45f0ccd3d1634d82031d591ef6103814908b21ef2794c5e90d013c5e25a85869e2b050c782c2bd030e43ac5754f03840e05a43508f630286165c4c7c98f030d3a0e2c48d5b0b223a0a780c63d089e432276ac45d13193b2e01c815a9d7714dc2b34eb78a821db24c6c1ff09261e443c786db1eda26340c34ead88ba176c039c07309253aae89681fc9d2f117c8704e839ab238be275851e9c5714dc2b44e2985ca1082713c4971b8e1e4260cc7cf0f8e1d14398835918320b8a711c39515c527e620189f89bff1a4c7de81790bf911ee89c847a9bd7484407386970e16078457b8f509b9b05a430181ff1b81371e3e586230baa442a6e0c1490bbe284a23cc43708f136861ca8440998b00e40ae49e58ba212da460c8c105bd1e0e01980868c4718140b8868f0d261e0c39a862293ab081c0a290191fd1273e1c884208d0b3d448e0811b0b15188e1f890bb06ee0aec2e9461f8c461a1430f4991888206f41a648b18cfa17da403c80513e11f366e687cc8fbb003c11047698d1e458a341c2090ed1186e1b685ae85af0af430182d70c361ca40f787768c370b5c394872b0e761f2417a86830c351cbe301872e8eef1cc4575406793d6019c14e89d480cf019c2f8c2e513510d0e35185db0685124615e8dea8687123c039c7910f1e1f2c3e1861d0d0e3f0a033c77700ce0d0c4ef849111ee1ddc1a1868f00ce17c4186868108d601cc40384910b0215c4464829d115e0b9c47d88d511ea1a8c3ee406780e6019c1a188b106d2273c2d748b180e6201c24885811322232c14e89e5116126460398777061a0c5c40384910b02231c14e899093cb0b9c210499191c6226446988ad029a06941738ff711d90d0e248834300e6157c47e4807892222ea2b7c0a304b112461a1806700e615bc2488369132201cc033849106d2201a49bcaa10bbe2a2a248c56f068601cc24889371323146417385af0abe370249bc49100e6201e3bb855f0b5e146c176477786862a0a32dd0eb05c112462b7807306860d742d088070eee0b9c2f784911b4227f2248c2070d1e370418b830d0d02112c248878f1eda37fc32d477793ca15bc25780730b020d744038991062e0c342d0868f0be21a0449b84ad04ae0d0c52f8777048a050c16383d9057a341a4f2c07306ba201c4c883170b421a3c2f886810896081c0b48f631c46221a49bc9fd0896389c0a18f63126d196e49789e10286069432d499186860d7466249839ec6260a403c0730b420d742b78581095e12ac3478dc7062e0c340af842105ce17ac10d82c70d02112c403829d137e081c0b48887029226e2403c8071c4e26444f282bd042233ea713c20702d2221a6e3c56f068610841738dc193ea0a744db4cc595363d8c550456f80e615bc4e7c51b0a320bb22b7c34300e6160466280730b02019c1a189cf06ba16841b4856e9963081c0b48cb08adf1a3c51d8a41040e0c5c18685f1127e28743408143034a112c2b749cf868601cc2c089cf198b16bc2af8a40939f01cc2c0834300ce0d741b485a1084218cc4e74cb18286221a4e7c68f147628d45208207029205a4340844b110d0d0e03380730b0212b44f589cf2276112c1a18cb1053a331427f84d10b3e146428d8dc1116933164f58cb1053a) (ReplayFast.packedGroup 6 0x7ac0af86b5184a250235aca35185227aa154c16500e644ec0f4857d06d215fc4f580670d1e19041548471127d0aa62b690d90b2a0794154464182ca01cc1b4857d00ce15b42d7913b089615fc375823f022e02b40a1849382d23c7a154c47f0ada0c6442583070b2a279460c41eb88de44ea0b2c16513d607ac14f87f683d707a4464816583d605944f582a903d6059416dc1e9147d0aa614f88788513116c44341eb83d207ac4f58879053e28fa0f5c1eb13d60a7c18b830d101e07fc0a1829f02d2061c36b873115d60af442941eb82ca07a44238317061a05a449e814301e628720b2c9eb02ca0a7c0f5886c83db177c32041eb93d6059414f857116020c2c45541c5908a0aa44cc416583d22892039c1c500e60c340b283170fa227ac033895b028607ac0ff81691fde03840c386d70d6a068c0d38a6b1f1210820e2c6a303d201cc0f6830d02ca0c5c3e889eb05da07144a681691ec60af41ae8beb0e6e1cc436f87c7221a02ec03284ff0ed509e60b48f0483db01cc3e881ed01c20c5c4f5829f102e07fc1868859048a06940b482bd03e21d0417841ed80e60c5c4f587d1053e0714406416580e60c5c4f587d10e5e0c340b2897b14de09140d282bd17d6448417841658d46081c18683170ae21b9430181ed0e7e1e44249844b038a254412282bd24462fac17889790e6e068c3c2816506ee0e3c8918976838b081c35181ed0f22124c225871902d2180c0a182db030e175436b875b0e62152c88c8beb050e0a2416786e1038a09e2372c6a3040e180c0b48dc112e207ac533407380e619741858a9b0bb61a6c301861d0f8e1cc45f582bd14bd197654d895b092f1a6c37241cf8c76115c0d381ce85b7050c0ff861d14261f3c3e481ef0dd21cac0e6826d05b501ce24b87d10e5e07a4411865d06322a0c2bf857d040e019c3478073089e108425b8c0914f519760f4872f104615f42bf878f13d615c4185896f0d46081c32e40738bb61a8c039478f8d46081c4f5829f00ce1a3c2b888150f1e207442f84b70c0605a49118dc1110a302443f478f8d46081c14f878f0bb61f5c03986a3040e112c227860303da1e8431e885510ae388c25b47d7901618f430187d6902b1a8c103829f0ae20c2c40e84b70f1e0384408860302d207b43c887a10dc2124c31d81a308963d7c40a48238d4627ac2b888b510460c2c56385710d46081c30181ed0f4218f453048238d46081c4c0865d8bb63d8c301816903da3e4c1ae861d10461c643c887a10f8e0194249865d0e62045c88c8beb015a0a1c1668278916b27ac14f85711032223c185885b0c7a3b6c64444978e5e019c24b892d03860c64351820702863ab44c6844b08a23fbc55688b5157924b635182071d5a2b1a3e8c1e914761f4418b81e9127e07a43978067147a125c3518143131a112c2288a35125a3fba473c8e719c524b62be868f14723d7c1ca899091cf099467a47d183d228ec0f4872f0fa228f403384211482081c2bf857d0d1e176c49f830b096e302450e8f0114711f4639781e911ce070c0f48067063228ec0ff86a3092e1f447a28fef028626342258451116a2912473ca471daa2932440c1690c06081c2ed8f6301fe208a3ebc1ed0f411f4652186a31d59125e35184968f87150412b472f83d227ac373c2a114491b662a688fc83d307a447046b991c6053444c4501834a177c0a682d90dce073223dc5df029a0b643e8905283d307a454041eb834a0af40a1816903fe061c5f186d904da1cac16a41e983d607a423d85010b020c5c18585710d72100c54f869b14ae467454746b98b0215c456381ad0d36180c30e87c7228e2982335ca57153e18f416c869b0e5d19960b48665040a216c4478f6d110119960c38f930db21a6c39582d914e914062c08169198511ee33280670b0238bc0f4866b0a0238ac176847b0b0225740b48319050a03bc11182b70e3e1c0c03385811c56039c2c289eb0d2e07fc0a181870dae1cc488c820f03aa348c1208d330236094403e8ef501aa174c674450183d216046638501061a25ac0ff85810c0605a40c386d70e620b8415e8a608cd719942c081e913d625740b4814306de126c2258f1f016621da332c1eb0b0207a454b46398d36239a2e9c26f04da31c2280c0671d7627ac66381ad02be17dc109ccf704de356a0f4c66b03d2019c2c083171d7607ac4f5830b062e160471786a105561614142868f0ae2174c3b49079080611c41ae8f590672180c0b482130a02141435c85db0c7218741e387c70f922b8c39887c305c2199415e863b14a51ae6347857114b63ef49118e23152918e60b486030bb6187475787c70e621e7c17091190b7a18e435c81d48ed329544968a9a8ba70c5c2fb8f590c060c2c18b86a10ae237ac54587d714a107a60f480670b0238bc0f5830d0d42160403387690ba638ac23d45d38d1e15c43498a551f7a44e430192230ba62a423b4c6a10b02019c0af8af91c56254c0b486030d4207fc0a18a131a8e17543b44af992b6373454248e783fe05142ec8f9283d3019c2c0866b05da38bc4f5868f150615340f448b5872a44ba0f4c6a10bb631f4301861d0f8e1f2439887c3223219945ae820f0c76112c69182411de201940f4818902862562372c60302d207fc0a185db142519ae4f585710cd60c5c18588e68cd707ac37289eb0cd6)))) (q (q (ReplayFast.packedGroup 6 0x221c8304845908a26463358493055201cc0b2c07d06d21da411f85af05020592422c66b092644ec154807f083a1194039844b00ca0c244b681ff108a050c818492d847e16ba3b4c51b0ac216ba249c2a9092601fc4704493855201e43358ad900fe01cc3b485610b420a047ae84928ed30aa403c866b0b1201f403f806501de088c039825f0d1e15c418a8309057208fc39085af0df60d74086810b0506273c778898d116a264400c816702fa0b1482f892d21fe2a6c34d8768925b11f44af8587028624b46a98c6f19e212ec5aa466b80e619ac9068537062a1592525c3e90841291e0a1863d1f6128be31e82f30f8d25fe26a8564910f1a5c0978afa8cd70aa403e807f00e6221c1898309047e0a0c4c881f9139e19ac470492d9aa2372c1668e888cd701cc18482831322059c18a831300ca15c478b920d0bea28bc4bf892d0bb619ac0a1895c925b2604526892d14e925fe4bf8a4b125a29ca517c0730506263400c82c50f8216445358a2e92f725ec24b8ad4839f07fc0e74a458c02176c8a387c7226d24b60d281ff028624b24c8c697131a22d47fd492d81c21b8a0dbc1bb036d22d6052898c910f0aa403980c3021a22d4523807f020e032c03e89cf047e0c2418a80ad0ae217f40dc892d0936112c8f2847f0806294c4438169132124b60dc81a3015a24b44748a6d148a2a365638f4512d529b66a38a6b8286254a496c47d125a443c6a382cd1d1a161c74048b58552041c34b81fd02ce01fc03980cb00fa273c11f810d06120c5406180ad0ae217f40bd812f083e126c20e844b23ca11945298887932222d44434a5392ca1f042cb8a9c948f04cc2fe4587a1ba2b22154c2a90a6e01cc14081170b42161a522cbe312f528a651484489487375451cd1ff19e924b6569891512fe3b5456b477d925a1df2517ce830d5633d2514c447072e1202509c0e500c527960118f4693bb01743c749cf8d2e3f5a474c6eb11d1264644288ec931b150412e497989a238ba4bac0cb021d1b86279833885530aa4370811501ca215c4b8c78f0481255e18a80728dc30aa417280730d2e215c37085870482150414181090262418402e81fd0346032c05688e117c6254a479c3e908391b864ab82a90dc23c5c24c82e500e6161c2568541050603240618109204a2e04479841d07d20c542fa4959857a237a4abc2a910ae13cc65a492d988a0534481491b8bbe176c48248f38d2605ec20046e180e61b8406482e50842107c154869310ae0dac1208f870f3610041c98869a25a0452370c2a900e60a0c2a08586855301cc43480c30192032c056857f05ca0c5418482a90b5e04547c3851b03ea016c249913b1f423e1c249913b0dc21074232841d089615f42bf8571096e190415d862311e625b44228be291e7221c0b588b58c023c944b0894d12b21a6c9114887951a38944ab488591de23947b688d28c47235447a88f31eb6188c39f42a98afe0da42d18241196a1e3c02e82a88dd723b437588ee90d3045c2d1836905ca21a408742a98842107c34982a890d3108420f857f0d2607e402d82a9939e0aa420083c509b63fba2c3c58710ae13d412048578d1e1a5c5778e2f095a161a422c1a7034a29b2411c4c51a891e3e34786970f1d205629f834c8ed7027404d81fc817f02fc4134685a24a034a039c76b00e61a144f58581100b201491647e98d2e1f0c2b78f2285f704cc17d82c480b7016c19e46858ed601cc1e8c9eb038b071414f87e880e701cc0d0807307a21dac34b88150b0a039c34248158ed627ac6bf876b00ce15fc2be8369227614947f447d79856304a1e8c76b07a201cc40a807b1b7e1f5a40ac3d10b1248943ebc76b10d11f462a082588f9308ac6b682651ab90f461e881a100e50f461e8922513d61dac51743d180ce1dac2bf85250b0201cc4f58d4903421f240bb858100ce15f44f5868f0d2634ac3eb8401102a208c033858113d616842ca80ad02121de40ee87d11fde0f441cc8a7a8faf15fc19e800f002a039466686e08f9306842c080670afa27ac3478d2b0f9220543eb88238b5e045408b81f5015a208c3e883d10ada28947b2867f053a111c4d74823862e15b23ebc58113d6019c34b835d0b421654084819903fa07747f787d70fa120564d8829d14591f5e35182031c4d1f46490829d12791f264d6829d14511e8605281fc8f1f3f5411047858406246a3b5c2e500e51cbe0eb80d480e701cc47046eb9e8a2262372c53f1ec901ce039872f14fd124e34986e485b704b40ad42a9a23e107a039c073150107b62be856c83d3124c4af407385b60c5c03941658daa2d2407186e080e70b6c2bf816500ce01cc1b4913b0cfe16bc292816500e644ec16d81eb00ce27ac0f4830d0f8619fc1b48595015a16bc33e815f0afa15fc1548693047e107408a81f901ca2b6420089e5184625340f689548dcb107c4e78fee8dc31a5c3498fef02f605e4755464187ae0f0c57042db8dc219042be816503d227ac033807306d244ec2b6844b08e247944b785db05b51b86320857d13d605940f4806700e60da489d90d92152479437286e1184a25d2372d13b03ca15b42ca46e1a2764794225857d06d227ac03385db0ada0b6e2d784ff13b9073e0a181ce85531cbc0f48a3d05520b6a35ac69f13190aa60b2857d03d227ac0398369227643648f282a9062e) (ReplayFast.packedGroup 6 0x13347254883876a3722426c88118762134601488191023e046af4881846a089c6f2485d90ba3f9242fcd131a32343c91f8d1690bb0edc1df8e4290b3004c8f5484d846a08a460b4849987a300c1348c26908b0d7c542482d9cc609a4709481d840641ba40dc05b02291e5e02387969033108420b81770801204e4099096902f11bc24d4813902608bc11a8d66902736f41138dfc90170a3c3e848099eee00947bc48038092011c6ee480184e6410209bc5d1026d1fee26585d68fe713147c147cb8092011c6fc47a5926209bc668826d12611e7e6c58273194d1e4e2c78a7e8f23364470b82691ce91d9e2ca89ea8e5b38341348d848e37361c1348e0e8dd71c6c14546d188a22a9235acd4d076634c2335c4cd116d199610188a88c7f3c1c68b459b8d4a166a2ebc267105914ce2108393083d0bde5a687e305ed0d660dc8a2886af3d6c7db86d083df1cb416c41e98c061a8c1ab41658d46265c31f41058a7e0d2204bc2e5012d03ce57581ef05e902ee2358680812f01cc18989570a66025c05d80f300e60c240b281e90bae19ac23d889901b604143328571110a15fc2be8571096e100c0af85f715c20e6423f8b5906b2235a082c665114e237c1008959034a0414484840302be17dc482891b2455199645288dd0402199415e81a508060414483466b8dd6233a2ebc5610bad14ce079816500e615c43f6880110060c241ac87f281e701cc18480f30a6619ac2b8869b0c06205c4a6466b81e62582299c95f01e701cc29980f3092e177618485dc88f70b1400c847a8bbb1ffc53240f380e60c24299814302d203cc53142f382d218f415e818505e61b5a299c073061205942b88533103620744ec880a8a6701cc18481650a6615c445545d78afe146c14188b5131a19745e482408a6707fc426889110ba03840b481a5057a07c43a091288553100c51b40bb80e602ec15489110612244c450857111b20d6631e869b0c060af43d242a9817625a405d82a906b2125c560435980e625f40a1816901e60c2453842a9817601cc0b288890612204a05dc2a90cd602ec540869f1f861e443e58603241d02ee33580970b122464468836101b6088c2b886a31f861e343b383590f221f2c3c9860301761e7c30e84e30a66175c2ee86f7132919ae0b287f685530aa4540888105520d844c18a810d462dcc154c165055221ec7a2880e8553059440d88910552050c35a409780e60c4c04b418b82d6062c885409782ca01cc2b88309062a1fec04b866b0c06202445188db122e0af431e869b0f49202615386ea8cd715c4301866b101226044a8869b102f0af431e90c317d5202610281430ffe29d434d86391102176c5338a6f2342100c53447ff82863f6a335c1690c0608142b886a1054e1ffc4a58dc1110219ac4a0840312891ffe153849702d23b7c511409790321ffc15380968fff05a45108edf12911fee2b887fb10121ffc3f687f310061a8430182bd0c7a1e963d29128901315c440448139116216440b888f109120260b487fb0c06204c404881d1016483c15e8a2e9027125c0ff81691e2a217a3fdc819111a206c42e889103fe050c15e863d0d3a438474b90c7055221f4201888288f70b1400b847a8fc300cc06747df8a961f7a161c46f13be0b0c7f745938b2e164c76041e985ca01cc18981e88dd7225446886eb11891df63e3920e83d305940f484930f1e45e4120477783fe439236fd12711c9197634b89dd200e0882320c6a3117911ee0768886857747547654137826e0e9a0f5c033010507a6056816500e60aec28d85a305ca0c4c0f5865d0936112c18483150c82100c0f4844b015a1b7c44c88e308f6234a36fc603040a05a4792896112aa1a6c6e041e98efa07a4332c77d114a240c48c88dd04020af474b4641883a475416286408cbb01cc18a866500e60c4c474865d06c23d8a332c0730626257c4768aa1153208040a181690d3e0d8484146238bb6177c43f41eb80e60c4c3fa831503d51406238849a88f7080428042bb80e60c4c4bc823b09fe02b40b280730ae2188c15d82e5062a09ec184847b0dbe1994451891711b61bae301920f034a18f415e87e10f8d199637586650806057c0d68cc71f5a342a332c66512a226044bb869b148919960b4814315ce19940d285db14e91bae4a3849714991b7e1538a248cd724ec4a5919d128511ee40c8097054e25245fa8a2085770b94056816500e615c418a8309108a19ac20182bb0ffe1fb43f987f90d4211ea15dc2bb0d421dda335c8450cd61ffc3fd88030fe61a84522466b85761a8405d87cf0dd21b7c335881d10262914405466b83fe050c819462382ca01cc31182e5062a243c375866b12f60a9c4a2849714911bae3758f6306ca2a32487ca9d054e28c2311c16500e60b9418a81eb0c45223e2ed8a46908b206440d8bf510b9206648a88cf054e20023fecf4300e119ae465890f054e1ff2311c7f511d60a9c46341eb83d621b2249c00f22ed0d6e22081c085770aec44642c38d1e3ca215dc819092e223a154c8891122117440d41eb960221aa0b2c073062619ac249807305520594154807f0cd601cc24981eb227610741eb846500fa0da43b480790c823fbc1ad82bb0daa44b4161862286b7294c32041eb932219ac24982a9108a44ec03f841d03d6112c1b4892d0a960d6c5414a53820e)) (q (ReplayFast.packedGroup 6 0xfe41ff84430d3219d47cc91f68133120c35b806b0b0216b41b48499031a37dc1428099002a00640748ae90532336477880a5199607f40cc817d08060fe48228cd7088648fc66040998b120acc754813d01310ace12f828119ba2f9c2608660827b0c2c186903f17f633645418a7b08ae254a04cc589079602649058cdd17ce327c26082b281330f2c2c4809902790ace1308660827b38b462e8ea504c204f204cc3cb0b1208cc3638c2d1896026429a826104921c3c15946c789820f2c2c4866104c2327c5fd80d103c2004c6858787059a387a0c6cdf70b020a142c4818d19162fec574828101a20c2c009878714d90ade074825a831b374c60a8dcf046e03e415b871f0e4a1d543ba8751165a36bc82283c51dd20eac6e48cf7023e13846dc84d711420cb209ec4cd0cc101ae0c686b70b02120c2c48a471e820da45468eaf00d6375409e8a7518bd04f62c082850b121334330825f04da337c57480d301a20c2c0f080130f0e3ac46ad406b850a3a9c8b4902309a61c2466f8a371eaa012400f80f91de2356c75a8dd5012208c413682b30e3e1c9435386c1027a01aa0c6c6b7050a16242a58f4106d206343638a6f098e09bc50b4a6f8a9636bc8b490230e123b3c53946c7831a1adc2c082850b12097c5378ee51b5e28dc8b490231eaa3bc43848c8b1d8636e407c82b598d60ad439086c694df097c0c6854b1e820da435b82850b12131c50bc66114ea1c2650b8c4720460ca41968be7064e0f1462c4661804629c20c6c54b1e820da427f86b70b020a142c48a6f151e0c5418483130e1218d453a8ad3098a2b540188a7118b623845408a8312a6050c330818c95a71314208819f15a600945388dcf152a33da56aca4f05ae2a02569cc5b17fa2a561dd8a76951f1adc2a58f4106d2160453789ea951b3f2c277805b00c23bf253ac1a115bd29ce8678c8a94e308c441e4a6f84be09c4132826f1b02322c57480d301a20c2c009875d096a0b2c536cda314d30af45274357857a0d5a526c1ff04021fda51bc2970532016411d921e8e13152c51b46b78d6e28dc35b8df70e121344269851b0a323d041b48a6914da102c5264a6d883a067c535c8df14ed29a62088a4d95be30fc517c8e110c201a44d447098d6e37dc2c084830e1218c453387718bea17e4338869915de100c30847098d6e37dc2c082851cf21dc4111823f05ca450c11d85171b2a30fc5b78de9067a131c0118e5303aa1c2438187510df2083476690230dea392a3b8c6b71e820da43b89043187d1dc635b8f4106d237dc2c0848309fe21844d4806911c20ba45228525150237a414b8aef044e0c0416b8a4e8e230d9c3b8874c8d6f16041428483148e16b41b48a2f052e0a6402c80e91d52293435b867b14ce17d41738711043d299e2e185c10d3129264308953149e238410081a502d207c415e873705b91c4625985f5081e17ea35bca4d1cee396c70d8d950d6e392c524825f05021dfc65787110f521d4437c8b2d1e2230fc532c22320851ade6ca84c12296482c7aa8c3f195e3b0c11a82670d6d29265248d9494a7068411c8088949300c42608589149227ac19083170e9615b435684b10416016c8db8e52949b12ac25c84af09aa158426b805b1cee396c70d8d951c96394c29a803109c62924190830b0e92293c16386f7058238ea517c581148e16b41b48a2f095612e426a84d71cee365472580310a7a09f42c489eb06421d2c3568a490616096c1058015236e0cf47294a4997f62922517c581148e16b413e836923ee0c5c517867b14933ee46574a478b02133c2d2849b0c6a29149018296948b08ec7f84a3789323d02517c3150b02034c574891906d23d9a304c15302b233fa1f8d03906d2429c5114145828a061c79b83f08c0f182430384b6945349346b94a2381ce1b52510c3390dc2277e27b869893bb2bbc28f49739be21b8414d48e991d23a6c4b949d98b8a0e824cbce411cbe0eec68a48e991d23a924cac4b300b5237e46f8e451ce60efc68c49938776390a4c8c4ab0962159a4c1ce691c8e0ed468d49819c8a399c1da8d1892fb00f4195497b8a860d224bbc5390acd256634785a892af1a3c4a585a892a31a3c2d5494b8a2e146c7b54111822200124a3c23b1991250e118892c927701242c884bb046e264a498c52d04de4592482c4eb235d0a3e14789048ddb3b6437648b58b2a22d245ec5411179223e266888e8fe7152c3f941258c9204920bcc60d02f124b62638b54923713ec60845b7899e16da48cc033021a11cc06a4917821a16ba48ac013002e021a45aced3116a324c1338cac922700dc92748db9922236a488c4cf0ad1243e01b916a9213135c8a5490789e62e8a482c0551115240e3478693080207cc22248ed876e32ea474cebd076a3562441cf951115217642e888319ed21761d983bf19dd18fe42e863f1fc922a645489b291bf237c68f83b91a1d237e1de83bb1c95237654382a5144d236e6c58e610452378246cc5a3022d235e2d0811691a313d410d48a180223aa2426c8a11099233e1b58116918b0f1419748bd89ea2f7245aced304d2324a144c203028a0a22455cc3d046a364a454c35f137d229e1dc8324914b0d7c53f48a1988230845ff48998992374a447c4c5097e3742446c4c1098e1334751488b89ea0872444ce79077e3472442cf330996) (q (ReplayFast.packedGroup 6 0x2a8e26391c51259227600c801102b520de272850c8ec718bc81b41638e1600d40b1816103b63c322d3c963155a117455341d183a22cfa047c08f0d4d0746241889d154620dc00285a703a22e9c5e78aed008a13045ff876316130d8c1c041d1913a07445c58bb109060d44551c36b177522de24381bc8ec707443b18b9917162ec42d380430a1a1ebc38083e515da2f3c5d38351164e2eea44ec1d10ec62e6401d8bdf106f1d8c5cc902303a11d8e3b18aed099a169c5fa88b68ec7133401885a70ec62ffc41b476383a2120c44e81d1090a1d8c7ba8bb08ec72eec7628351174d140e02a921e83a32c240e88aed16ee2e643b180290b4e2a8c5ff82230a0603bc5b28b570a46133c2688bcb179a3ebc3a982d3059e1b345928b89000600d40cd812b0386056a5abcaa316ae2ffa5b2c0ef161207ec2c48b65179616940894b659f5e2fcc3a98bb10d9a48c43678b648a07140c2418a2317752dde0e88aed154645a45ff4b5789e22ddc1128b5695472c240e88aed15462e645cd914d05a62f325cdd16900112a8e0e88aed161200a42d384cd041a1bfc3a88b510ec7120c34a83ab0ec62f348e98bc1076a0024762862f10311d8e1df83b315462c920e8cb090052169c2438485173607445e684cb0ec62ec49188b65011e2fd410686f90dfe1d446048b9906461a9c1d583b302320e8c5e04c09890a0d241a584ad1e251d8e0e88bcd09962c243b18bf584622dda3b1c091173600a42d3820d18221be45cc86a717ea2c9476e800883a32c2401485a716ee08c407c81d1174e20ac00284d118122ec40488c11173202e45cd86c50d4e2fd4592803d0ec530462d3866a981312149188b650bae131c8888bca83a308c42d381d10cd62e620e8c4d903a12e6e243804700922e6a2d3cc091826169c6088c1396ca09845bb4c11979a0b4c12f8b2516ee09b4584809f007246c2604cbcb04de2dda5fac11f023a2fd25ffc00504662dda5facb8912022f025efc697056a16a25eec5b30715279e4f38d2d0766349a4f3c3bf076a3a1a493c36d00d60dba3bec4c1046a0f9484491f88bdf279c10641ef9166050c49340f3857a180c31e877d0e621cec0794103857a44a40a681ef0e7d036e06d81028bcf17bc2f384b69787161434c4b819fde16b20dec4ef067106e60de81b8849700cc1254b7389a2147a5aec4d10be505760ed815c837306e400d4651837e419a326c64d0ca212da5aac6490d012d36276860d096d2d1e29c853b08812c06258856895f7005c0ae4af982560582575c25f01a5092e050801a83530eac81640958f52025412581a90d4d2b8e296834695a713348f44a49803e01ba511c86106c229f2508c20b13712466233849a85c717fc34982e3041e0a6a384c55d20c50fc681c836914460fc47a08ed71ece2ba448c853d0ad91b1e0308aea8c13019c76b4529942209b41308c9e8567004c8f3413d9d8e0882035c4830b121604363806b0e1237dc2d6836915a6088c17282e716de2b8c15983130616469c49b833d1492126409e83cb053207d457c870f0806182438783ab234e0fa42e486110d3214e42b684b90f821ee429491b70f5a2f0c547ca8f05a60b3c6904af9a4163ba40f34a4996262f241e582968567160438485ad0932160438485ad1bee0da456982e505660c2413e8a49052d0ace2c087091bee2b8c56982e70d8e01ac24191a706320acc84582fd0d32184456ac4030e1d0ace2c087091bee16b41598ae306320da45fd86c700d640fc7dc8953150629ec22b8ad495c7160456982e50e1237dc2d6836909060c3418b83150cfe156c09e82b707962926107829901b2292256acc85059e32ca569c5810e1237dc2418ad5061a0c5433f86750ab604f434c82b709f22b4a56ac6c700d62b5417484110e1d2b562c08ad506121c246fb827d052e16b414c831306d22b8a575c4fb06792b8e06c820f14912b563848df70b02469c24188a115a60a5c8fb8aab095e1a6431682ed08161842569c21f0ab203ac0fe829905fe0f2a555c30121d92a3e67382d11b2d0ade2c08efd056e0a5a523c4b1095a149249bd08b058d1c3e49b85e10e1d1c2638485810932291c2d54a73a3f63bf251bca8f052d228600a80e9043e3bf2384c6350d8e01ac4508a370a3612ac24d85a50b0229cc77b8709151f0a64075821e8e1329cc3638483051a07f4052870894e71b1c2c084831dfa0a5c07487098e122a0a537c27b01a528de24d85a50c6a16045228a6f146d29c624b892e94df120c3638efd01d21c240358a6d91422a0a50bc2d31a3122862ed8a808b9317342e486988fdf183434c85cd08011dc61d78da68e4b0ecc6e1470f8bb62aaa384c30d062a3f8c323825a8d8f16042418a670d8e18c426887708d8f120c2c08a671bee1ade3198fa28cc30a0477942b589ae0cb2159cea91de20266074829880d701ac6fb85810b5a0da435b82850906162424c813d1d5202640d08089044608e4173829716de09f41e581eb01060c3481f8301003a00dc8fb8699095612e4257861108060fdc0c682b31b9e36e46d7923f1b910ace136883c831b332c66c8cc1247e335a04cc58100d616b46fb8483093204f475483690d6e0a142c4818d013202b4014826d05663acc85a82b4856709b421682330fdd04f62c08015003203a414c8ef1014a09440fe819902fa) (ReplayFast.packedGroup 6 0x79a2a3c0a90a8e09626e1c63d1b8537ee06080c71db1118e04f84629af3012407f8fa92379327e277832d001e0cf264cc26f0cd52e9e08f838a93bf0fec67947998c9a0c140e0472f813a1cba289cf650ca1144625b86470a3d1276289849d0a2113ce27989de8e53069415e82d50e521cc439d8ba68e0b1e643824c819902098464c4c819af2098c64041059bf63b3a04ccef10696041404c4c6398c60b4c64f477b8ef6322a2e6c5cd086a0ea26ffc6630aa932fe136826f197d37f679385551d2a198c7494dfb84da09bc66f4df99732360a6fac4c51ef537b634785ac99b30eb466c40bb8c9202ea569c03115a5241626889049bd700c478744738b9a11ca44cc4cd113135361ed916e964b120c5924c41813e35323f4c5410fd1201612f8804926b07fc49a48819882220232ec4f50cb937664168d8a9ba30b3471a4dcb898a153a6e3c02b22bd370e0d286669b7f364c1698d1c9b7b0fec19f4ba7974e0b826dac2e90bed204e111881280ef36d403b912b20c242626dac117022a03948304dad88e2079a6d3c2e905ce02226cbc6250d312a462d08a6692b72a6c4ad8457152135b626684bf1b2135ae7328d679a2a35961698d8a9ac700dc0424d578892110c32484809aa7133c2b24813843e204a6a8c6351099353613d8aaa991f00946474d49840a3e4a6a3c3ff0c2134ce10390829a6332242d44d2981963d42683cce31a0e0b3c6854d0986d216aa680c3830631097612e828299e707dc34c4cd9806213348158f1c9967008c26391c50419323e694807087e316041f84c7584f640f262dc5db1f912dfe18a856896af18f418f459b8ae6166a378c20b0de12d462c089270b552bb666c8c5b01f239ca333c14d0bc2199a505c5af200a16a24e5c4ab0966145457646738ce61a620b1c6c702c5271e26a8d08887710ec0e0416382c6015c56c829b01ce410a474c5c9074d058e0b190428fb719d44c846ed8cea469a0b1c1a102c60bb2366c2a1123913de4d080f3136d0976184825c881b0da42d6437d80f61bb20b1c63502c50d1e4ed8b7f1315058e0b189a8863f1174101904885831514180825c82c71034086891b00ae23741a382c102c60c7c65a434784be09b4131827105d2334488090f31aba08b46be431f80ae0cf425881a122020d32160c01d0052009c043819b23f9058e48d840d09ee0b0465d816309ba2e8a160c0570342441a0b1c10d11ba0244085805701de2f3c05c86cd0ea60b0418f8347044a133419283ab0c6638241dc83bf1c0a058c680434780ae043446e831f15b22f3c1a38fab16a2334425c88990a7a189c34c866d0ac90d1e7e6863319e60efc6e9431f845a08cc25f834706490b0604880ef01721b343a986c5063e0b041168233068f3f343198ce1077e35ba160c7550f5202444748225099a376429a8fbb0dee0d1c17782c106fa37b43ed8e0091d335f45058d6a89ef103402b8ad901de246c5e7858906d23b1427b8ee7067a409c8a585a905d21a640438675003a00d48d3825f062618cc20283f5090223a45ab88f1155a258c76a8aa691d30ae439086fb11d223c44e389251daa272a474cfd307c223a24c3c9b9138a2d6449148dd91ba089465948dd991e08cc63a440d881a241c76285ac887b10f41f4440d80ae3f3448d8ec51dce0cf41fa8405095612cc7fa840d122a101431982c9130e1f041168cfd11b9261e4c389b296af23a41168cfc951f2a3c5ab4d2b8a6e14e434c4d2789564692690c4cd228934267de84b70a7a0a62451ccc7029a228a67fc5370a7a40f2447c815111d33c6256919699df2aac34c488f9de20a5a446c7b30aa9182e446888f1b5a12ec6d5436586ca436a27bc4f70c160cfa674c02b0641339e3d190890859337601590ac99a3334411682331ad933466e882251c0d33361ac847c9997019c75d4c598a7a3162661c27d21e532ee65d8d63045a36aa65dc233044a37d265accb5046608946fd4cb59b6a08b46b24cb3845a321a656c0e30699324e01584bf09ca1282648c0730b5932262c0809698b30f2c12b80a30535312e073829a988f480419544958406114424a4c4589e2156213fc53d04fe1d72418c989106201a445c4c2d9c760b3468f45798af22cb25abcb571b5d30ae48f80f3125530a615e90d1224242ea612c4b3095e147a611c21f1f8e016414c4c21884634da60cd1f1065a003c00891890679304e26992348e73115c39c4c11802200cc827482b846a20aa604c28715fd04460888a6697ff121c8474bf5896612bc2924bdf87ee18425e6c49903cd2f2e1d5815f11bd2f062578564977706941784bb1875a13345a84ba78d0e0bd25d0c36d0b592e661688d94971726447a44ae1962218545a242d7857a382c70e826f14520b5a4abc67512ad17ee25584b30bf51e8612a80a30f4111ce21a83a087470e8c24d8471062641e45c5847303ca479418582ed022608fc07182550e1e2e6404b85290b5a27fc50089f7117615ac90843a38936102417389150c6a18cc23883a3220242741899079171611cc0f2830b058a09545bb856b0b5a2b840338b9b8c7e29da5ccccaf1c36365468f826713ee052445d4b8b83c6126a5c4c53b069d2dde45a89ea96cb2e840fe4b57951e39ec1668d34913312fc44c4521896212b42904b3f896212b428f4b258b021a62576cfef0b51)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce2418485013202cc55b40b5816a02642418485222200242988619024226fc243844b03ee3df40b28e6703cd05962418487083e04ec28e8932816702cc09183c902ca10945db82cf170505965e382cf170d0486241848501322adc4fe820b01672ce42128b3d12020f2409140098132120c00488f70166120c04c89fd05ca26fc105819f162102ce04c8483001223dc2429111156e27f424382e5137e082c30a8b391efa1094741400989060264004831712d10026243848301322ac40b58485156e27f405a8143034e2b9c00485a503f6120c05680b3022621d204cc44b0d22121404c833108aa14c42dd83550242259c0a1816503561a020b2c2070baa17b40b28abb091646820d5c44b016a0cc422a85310b76121404c83550242259c0d5816b03f60c3452e81a507c60d844398113015a2b9a1f1c3310a62121405a84550b7602641aa844b061a444409089670356050c5908bad07920f745dc8b95167633648658b848357050c0b58691090a0d740b28681061a169452e8009034a2b9a0b2c5d50bda059455d4121816a02641988531090a0d542dd845107c624bc103816b0d2e07ec186894f0c8606ac09085a90cf610ac49f90130796004400c815b058a048a215c0e10dde41f2090c35d0b7614c422a844b0d22120c27f85a50c821a042f6812087c71a5c0fd85ad07c6044c08a90fb047e1e0a1f1c92f101e034c1b08a0d16090d56486889a86630c5c585844f15050266198842b05ca0f8c2b9869703f6121449789230af624fc04c829b0416083c59c835501250cc6300848509be16741988b350bd2185c59e919124623dd41d68b43165e2bd413589f68bd3121c24291c912022764570433188aa112c3488485117e0cc459c868123a63b8c59e8b8f162116762ce844d13f6082c4de459d942227da1f1c4850b3a17a41f1433183ee429419881e68c030bac7f9459d88560f8a2ccc48314460db459d442b889607dc0ab87bf016a1214172831706162dd42bb820b166205fc0fd81a1085603bc08a8b2715ba2cd411b822b000a024c2d280491bea2d0a2bbc9c5089e26f2215c4830566288c1b682c516762c841668b84810b005404243e38ae615dc22a8531082625b430086a3090a259c1869223129d02d621581c308aa14c405a83e30ae7114458543e389062afc2b9841315821a842438ab10c02121455b9223061a297a05ac48709060f8c55888f702d610ac0e18abf0ae627f429880b5027616643508ac1061a297c17389bf04161ca22ccc48311ee07fc2438483156205ac2428ab7034e2afc0fd81870eb21b74056800901661eec27f88750b320d7408945998b3a09c42cc43e38856070c05a813b090a1b442dd8451157223d435283e2885710ac4a946198906121426f8ab71586114c5534617890a2cf459a923f167110ae241842b090a2adc2438ab1061630a452f442b8856120c24283171f6510ae352835f085517a618b84df89be11642268abc89bf2ab42278aa4885702d42428317156a04ec1f1819f09be23d21f1c16b1a6502d622581f7016a079c1f18952884f08e46254165840e05921f1c44b03ee02d40f383e3090a1b44215848303960dac58243e3889607dc05a81e70a6210ac2418485156e25a40e583e3222219ec5818b0f084a2c1c48082d115f90f8e215844b03ee02d40f3848312d2072c55f85730a6211543488681161a17b456086a1084e0f8c0024427890e120c558844b03ee079c22a85310bda2b0430085d5090a2adc27f83c70c32109c583453189061214246c95b07830f044b7844f12cd10ae22581f7016a079c2418485085602d45798557090627f40e384cf0ad214f491341c797a22ca205ac4831c6a02d45948b11038e185c4fe41c7838e0c5c05a8483090a10ae368848c838f38d405a8b29090612147d98f8506be123205ac1c7016a240430a43c188a2117455e41c7838e12147ba86911c6a112c2988bb507821a0459c85e908562164166907b170510ae0e384851eea38d45da8317078312147ba84831f0a3ecc1af842a838f38d429883c1090612142128ab9156e27ec1af81c7157a15341b58bbc838f120c2428ab7090e2abc22586910d0217542f68abb062e259c0e3816487832f141e0869108961a0459e831710b20c347ce82cd170d0f0624184851f0a3ecc1af83c096eb27ec2278a028a6338d42428baf171e2f142988bc508961a443408bc70cc60ef45564531890a2e3c59e8b75077614c45cb4b7593ee09bc5ba4baf88aa12147ba8483175e0ec45528aa7089e0c5c5564e358ad60c5c71a4e83978e0b4c59e4b8f884a0ec455241238c2a048c59546158c2a2e3c1668b449c6b115471a844b10b212142438e5b0752399e90583e88da30d7c4b584511571115624284551cce116c3684e6792ce11344b14e5b896a12bc2b44e358cf615aa717c4d70ad101160238049008938b600791d6947312f42608b4488ab120c4b4848308aa2a9a2ddc5bb0aed10f61958329001e3caa21cc43908791da63b48fef170216ac28b87088d5728e416986aa95a304ac5684e27878a40b20a7c4d10c62053a712ce331cca0b3c6c54e2398f232841678cae9c3b0b940414e1785ce17d26e8cd191ba2363a707cc0321be30ba705c14318c9382668f8d0d059e3392703c4d5201d2b3602f8acc9c0b428c0f34e01a122) (ReplayFast.packedGroup 6 0x132c6ad4759894e14ac1c58423069d1abe07e80290d5e1d52097c12f02c91d560148c6a816f361c6af84e9016d1d3e6728c651a3a344c394c2730a5a2a8a0e9c52d03a5148e87982590fa212c42d585228e170b4c68a46ef8f9a376236ed05b015a32046c582671c251ace21582c8887f10fc67945b38c920702254c4510a4902de6ca8d891b26363c6c684c30a5a10942d9879d09521d7c35980b68d3306ec7a541d7846232620c7c039031e122c34c80cf03ae0f8a236c46d0fb11b4628e8df68d6f039c0b246b582d21b8a352c619046208cc62e4699891600e483f80ce8d2f069c0028ad88d2b13345c6405d80ba01640b24691897e138c8aa82ab0a1119f600c81608ce700d42e44669841636421d7c669075e353c1dc8d2e875f0eb41d78d348cd31ad46aa438785d2440455583868c8f16040738fff0c8e059426f85590b5212ac25883b70ca719d42b64647a072160417f80a50b320f2c12d8df70c56291a321c0a502c919064f586299eb229fa30ccd951cee08d461f4617869a0d2c2a184448c2b041c0908164800b001456644f3800a13ca300c0051c09144600285108bdb001454845e9800a365a2f1c005126d17260028fd68b77001469545b7800a23a22cec0050ce516660028cee8b1b00145b2458b800a162a2bac0050f4115ce0028bc28aaf00143f74531800a1e1a270c00513b9137e0028a72891700143b54487800a1722242c00514cd120e0028a20827b001409e4175800a05d222ac005139911460028aee889f001479e444d800a16da215c005211510a600290f88263001409843ed800a428a1f1c0051efd0f4e0029000879f001432343b7800a3f521c3c0051fb90e160028628868b00147c54335800a3c22123c0050ca507f60028ef883ef001477a41d1800a1c2a0d3c0050d31059600281fc824700142e48eec824300140eb8fd681ef0014566833c817b14f413e82570a8e40fa05ac5c7241102ce02a823d208d02c679c8f26812713a437b40718d961ecc69f40458df6010e35691b6801318d4522400580120744188833500120744091804500e22d1458883b70126184c31a8005147202c459d8043166a0f546234043808600240e88b530e961ab48df85088163010c08f83b7016602d459a8b530e921d3c3a587750f6e1ab45d383890bc614241f680b0816b00240e883d5117e0d4459c40b18d3a18ec004858d0b1e19a2049c335024601c45888b45076e011419980bd0012074424184870d2a206420f83d502fe06840fb8b3515ba132402483230ea61b0c03680ef0b3101c602283350246024c16984cb0aae0594058842903ee0f8c02483b306461d4c361812102fe069c0384093808a0ccc05e83350012074424184870d2a2cac016809307aa02c40028a3910321064309817f034210a411a8fd0816300240e883d50906121c31a841681270cd4595802d0246047c02280bd001207441f18fe7099a024c0b2842900920c8c3a486a7016a34848d5825f01de02c47798b0e816b0cd41c34093866a0014049823316f9024e19a83e3000a2cac05e8fe716a61d243a986c30e021d2c356809315e2010c7e086130709024e0228043099a0cd4595802d0246047c00481d10906121c024823500de0f9432f86a72332471c28680ef04be184c058817f07a6162420d8b0f1a4a034a022c0bd066a121c022842b1be222dc5e78345000a155c2148227008628e4169802d01ee0f8c7f3878b17262df2022c335024600240e88487168a02cc59b8093162222dc5e783b7023e001456e8a39045e011401080b50e921e2c59a8b1507aa12ac1e740b58d4e023402187030dee1a9c77580b5048e0a145a18cc3165d10ae19a8b1d05a62eaa214c33515e20b4c56d43e3866a2e7c1698b1a87a72c8419a8bbf05a62cea1e6c2730cd50e1e1188b7c817b00240e88377017a0e1c09143558c260bb219ac00903a219f444f400d801a3022198c00f21710c460f187e684d70f6457b41fb8eaa1dd427041f783ee00bc0128ada83ef2c6c0108ae4838f00d40ad41ab89e2148a0d3c231162d05960d081208247121424381231efa3a0c59141218906121c31a841e816f2b8c0058bdc816716cc2da80b3167902d6296852f167248c459740b392022cca04cc459089a283a004c00906260c542984009890a121c0598f7d0012120c04c8ab713fa05947ba80b7016a09bc19a842516e102ce0048483090a026455b89fd08961a4409086810c32069c0598f7502c9069e004869108960484340861916f202ca090c485090e04841e389d882430024241848501322adc4fe812102cb05940d392310aea2d0c1358b2e834f02dc13980b482430484241848501322adc7ba80b5034e10945c381e1059a2c8a0d3cb8303c20b3458f4165961a2bd45838269084a0f32090c483013200244fe848502ca04849188f751169059604c848312d2115400489fd07a610a442c81a702ca2bd20d3c1cb038d059690a8af28243120c2428099156e25a40d389fd0012121c55880b7016a082c13989bf05ca323447b40098132002426a812102ca07dc0d584b50cf615b20fbc69103ee0c448fb83068357120c4fe8a5f057a2ccc1058fa305ce26fa0b2c0090cf614c2090c0090b8e1ada05acb39084a2cf2004c4852222112c24381f7001214c430c80b31efa02d40ab8e670f7d)) (q (ReplayFast.packedGroup 6 0x191c4934b178b02181c0d34b15961e0ada588d101021d2c3e1db821e961b01ac5d04afd98ee35d23cccc7f04c635da066c0cd0b021e643d0c5ad00d61e82021c04304c22bd616682d31c3d010e57a82d1182a374c0218db295eb30146cc80431b3d2b5e56b8da9077a36ba56bc3bb077e373a3d0d03906d90996137826514e504d609a83bd07763a9c1378dae826b1e8409a8ebe956b0eec1d74a99875e0efc7504a5d81fa03fc5eb826117b127565478fd3075e0b344f349778a72193e32784b690ff2a6c43f8aa092bb2c4c7ff4799819a16042d6806b0f322ad249bcbff0c1e12da3cccaf50f3121fe7b188ee90fb34e41f483f7083d1e6606685810b5216b43cc830b04fe3d44493486d81e62a623ccc25f019a16042d48acd04820a340b282e700d60b943cc88658c46069a406c80d10da3d14435485590fe21f4079885490c70b7c3e08a190f7121463fa8865040e219a3e3cfd3075e09b41da897719811e9624c8403159d18e63fa880d10d6218c31c886c8f3319d418083188dbf121c1f4461d8c9a3f7a1dac3b5077e335a128c1310749085e6348c73076631b20d8c30d0795048e279833c8223094417f8ed902c9033608880cd04be0b9c172807316de048c11c811b0c3a020c01a85d3041e085c18b8dad0361085e10b814312ba0ab4406461d84be01cc49b8296842f1fd415688ea82470b9c0888851048203344ea8595051a0b94173825f00e62dbc088878b02460f6c1ea8105042e187400c80a51471187612f8aab0d022b5c2ed8a5c842f0b943c58403041f0dcc76487a48247033408882e513aa1e2c1d582410b2a0a3477d8b5f042e083c173825f00e62dbc111860b15fa2b5c02186030c3a107c36f87990e6200fc09187c708de483c52e461d85ca1874008801904a202942e486b30632059491c83ff0f721e2633881a68c3b100c1728aab0b3211ac1ff83fb03a2059417f87890f72175430e49d585ce04444ea885186160c5c56b8a5d01e6295c1568850961725740a188ea8dbf446436f446b87ee0ffc0b282ff063207047e2846b088106c62fb81ad0209048e1738123090a18442cc81a70ce206c2091c3e909b6121c0918fe1160f19340dc84468f333bfc2e487e70b1a07441e484db00220bfc0e087991f8a11023c5c7f902be174a021c0490f1646ac3a582ad0085275612f811101a5239e4ea88e6960b0acc068817d09152c0e2a181a695bb1aac16982710ef5109e56e841e8223044412f842695fb32fc86a42538a6604e2088c241042a085c12f82e71ea201cc574903d0b32094c921811084a7039c18590930eba12d43084111848208547a880e704be0b9c039903d15d22aac2cc82e51ece085c10780cd244a216412981110c22100c54b425389b6094c18c84991fc52a5e2fb85f9061a12b43ae461d952e18743e38afd0e6245044694a978d421a8c54b4afd8f8e1cc488c425384a60bfc25b816517fe05f22e9c5d318c209c467a46f39d82317c3798eae826b0efc1de8e9e819b033412f823905ce01cc09a8aee884f0b9c039842695eb085c58941fb83f61d22579c67515752bc630881a695df316414b4ae58a7a12da571cbff083d283e00c817c938f35f41318c8692ef0ef465e40cd85ce25dc066824104be01cc507903d138e0a62570c26104da318a52fc7c105be35e43dc4a0f89ae297a4bbc0cd0482085410b825f141e0b9c0398977138f0a341b789c695af21ac1568a9c938f097c36e8c511d9125de17382e505322b344e381651e5e2b3c1ff83f90b32069c12880a90cea25dc2218f98959f059420e858d02fa224609883e88c470ffc20f41ad912206b443e82ad159d06b631182ad035922462f085df11220ab456b4add84b605ec53341b1836209440f3831895b707440ec8a3895b30a642c58acd85fe02941e54a6785fe0592525c3ff02f9283e7a880cd84be033426b8a67141d033612f82e505ce01cc5748acd0cc23cfc1b7849b1d920334525830d0cf6178c4b24a4b8ace33c44b28f531495033625784d512ca0b241638013061603323fcc7f9055a228e66388a311e12b36910903c957b19d40d34abb8c5a069a55cc0a511e92196436886716c2219255bc23709412ad67ff836c8d63011c3584ab19db21ada557c33b17460ff47a681648c8b19142b64aad832605922cec5bb0b3a15b2053c0a71d512a9e27c821e954b11f4240864d1b392a46523825a94e7338c6c082d11ae5299e67f8e2e94bf14f412f856894bb21b41568a9e938f12144e34a3982fa0592510c4d51fd90d16303834494230c3413f4a0f941a38ac5744a0d807603424fdc485096d2776110813d036643ea045c25f0eda12c404f825510420904110800f0115273625584b31701128625f84a0937b0884120444f843a13e422791a692cf011c27291ba92b7133c8fa493780662f4a499cb010a3d24361db822092032f2447ac19702c920461c285a88f6f1edc6fc47f98ff205240a687ec8ff31fe40a188108d9f3ed436748e99b2a3b3473c436186c220ca3cfc7a50f3e398a45fcc85220a363a45bc67508a1227e32684408fdf1a4c2d547cd8a5a46d23dfc1c102c91eee17f82828f6f0b4c61647a184de09946bd471b8e3639423cecd8f1c2a09a47384787880a100434686930b5613821b0c36113dd1dae26386c88d5f09b4357475f898e) (q (ReplayFast.packedGroup 6 0x174c0a186cd03dd1f7624580d485331214878418d90b62374119822d04c63572021c299019a010c17381c48087010c0c6825f00e616a20c6c18d053203340e24639802a283a2f6cdbd0b750d6e2438bff11e50636021818d0cea097c1738073062e0c3433f80cd06b609020c6c2e704be010c0f6818d0bda43c20c6c25f234e03340c684d7065a1f74120418d8086097c0f685a1019a22040d391a7031a18e48fb856d096a18444668403128125de14f8a2692830334120851303ba1c3c29448b3827a090231cc18d0616010c12f81ed0b42033444081a7234e0b9425684af04ae1844120851303ba07640ef852915aa21f20c6c25f1166010c0f688cd05ca16840668881034e15b429d91a7096a184412f83190532034c066840307ee44fc328870f0c72063414f89d6919b097c02181ed05320db2459c25f0532034c02181ed0b42033444081a7234e12bc30882410a262b34294870f08060db21adc3b70a26400c1108487002a005c754835a9103469c29c856d048204f4181884b1f3121b657e826104da3252431c30104ad0e9624383a490b7271c130826d1935113e0cf81e68533113c7e780430532033412f85950faf1fa42d4444f80860a642d7844f03ba0aac06687d70b5215fc2ac88428faf090432e85a88f0b21b452a454d9b62238214cc54d019a043c0718cc30f0a0a644d44785819a15345d48fcf08aa097c12082210dda144a2a6c44f019a097c0ee854d062e469c09e88428a9b113c0ee80c7019a097c120813d0a9a469a227c043019a097c3eb844f0b521e147e787e90ecd1e1612f80430b5201cc0668eb721f609bc445888105d22c7492388e6889f1f5c021878511ae043c072844f0cea218a227c0cd04be0c6422788428f0b1f5c021825f0f0a19d487d885b0b42218e0d38aa71085216e02180cd139a213e64e8843909a26a23c2c043019a1f5c056854b04be43ec8d3821d109a07b41ae8369136e24844d887850102491c17489b483db16b430481ec900b048c376833c8faf010c12f87d70fb50c1e18c91a712ee0c1a3ebc0430fae2ea412f80cd048204f48d389570a251f5e12f80430fae1f6e2d482e700e51f5e12f90fb019a09043d0867512191e8612091a704410ab607982ad10b60a7c50f42ad855a0a844214043819a010c62792328d0b492415682a1109d010e0668d7f0086033434246d38da623340a18c7a8da70ab415086d28e730a844638f0314611bce33a81228d0b043c0728ba904be09041108111116a1f6c1db4043808600ec066825f204a4454255813d048235fa33bc3c11475164e0a18940870f0e1c54f8a5701e62a721c3c2a11466286c045c0f31461010e066825f070e2084111824122fe022c1728f3f0ad208841db85930cea19c40214593870e03344108223048245fc04582e704be0b9479f85690442264425584b30bea010e473860b04be034c1598ef306160b1409a8043151d15a6007898500b90e1e1c380cd1afd0e760b283fd073901d603a88b28733017410c4387819a097c111824105ce45fc172807307320c3418b917d0bc643ec42c8b1d044212ac25884f9076e15a41c386710c92182c47381350b26160c0be836b08062a1c1508a268b2709bc473802114be1bba2c2c5330b050e66066824104be0b9c1728223073204242b585850632030406381dd03ca059409e805d02f612ac25985f5159d1616314825f00e603348bf80ef061627742c290fb10b22c7425584b3076e09bc47386b30bea0c0c010816502fa0fac35586f28b0b310417f851287330334120917f04be0b9c03982e5044603bc7c3909f022a122c09e8513022212ac259899104de17d430586ef0b0a0c642f181e111ce00841cc88628b0b097c18582fd163a035400e8a5e8b070aac24581c08a9b19d488a8513876e04f21ccd10f05a6164a137c7d704de3e321c3c677034d0aae0848164822315bc258813c819b03341558111208640f4691858516250aae088838705560444066825f100a0c5c0738d2321fa3d42155c11105560e1e2c087a0855703344028111019a097c073903d1a463d44349868f00e6161466582e90ab20f4c80a81dd0662239c92382ab16150a6610589c7046e2f5c1318c008237097c08d867500b30a5c14c8059161d046e4c88ccb146d044612f811b05d201cc58a85a9019a201412f811b05d201cc1cc80cd01ce01ec088829b1fb212c455c825a8513176c082411b8732033412f811b0616022488080e704b644942588fd88237097c0668399162a144c044891501ce044c1ae8b1f070e046c1f1816502ce05f4202827108120a22138c8dd04e23342144c8ad124226c414489aa8a270e6412f809f23c50e662898b1504be0e6417480730b5203344028c41013e097c1cc82e900e603340738ab116420a6a1ccc3990a273d440668b151bee20121cfc00506750e6662080cd07320a4455d82ec87332c6c12f8399013e1a121ccc25f1636046c04f80ad019a039c7ff829b224a333c0b2884d00ce160c1868fbd136622b44db89210d3a15340ff8739135e144c1cc839f21f605f258dc28d1882033412f8b1b164343ec5874b1f819a0bb258dc30b03ba1d740b284b10ab12ac60ee80c715612c56066825f0a7a2c6c33a830d0796005458a91f500ce069c5538c58963b21647654b1b84be03342b585810b5a) (ReplayFast.packedGroup 6 0xa741868bf510b20b24523876d015a13fc2c581a303e644542c180390c92114467987631fc6112c40e891d123e07b4494429d85d2010c5fa825f10b20b24523876d04de3f1c18c87990e7226fc23e829d0cee1d1239cc2e900862fd412f885905920c643cc847d00e6072413780ad07821d142c591150072239c09a87388e8b08c41158d688e730ba40218bf504be01cc2c581a3060611446798611103a101c492472f8c6a0bb2366c5bb1221199604f8eb70b31190645b8f48809b18ac02683848c3f03342c9c25f0541152667e8a9917390e1e0218635019a0bb2033c06720110dee0f08b1c85af3e3c84f42a1899e291c29288b70ad909163b684ad0a450336172804304be0b9c0398245054208fc7e7837b019a0c5c185856b0aea22d2066c37b048a010c066825f05ce01cc15082d686f70914021823f022e0d74173834186d20c1e2a68a7c85af010c12f8b3f08d6165412c856f00221722122c2e5019a078412f8b1c819b0334173804304be091459f846b0086097c1738073054208fc67688b485433d4411e8c4a848b033412f82e70086146c11f8f51022e3f3c08785a501c616542e982590aea0be425a830d0bea2b7408240cd85ca097c1738073008608ec62580cd08d6091418b830b070d091612280cd04be0b9c03980430476312c87d885906f6239c150840302fa122c16b830d102e091c05d81c105550b5e02180cd05ce097c039823b18960dec47382a107562164359902321f608fc11180ef03923f2c12f8641060d0a8645182a105ae164c47842d78292053444a4245819a097c17380730086091418b81e50616072481182d6860f2a3c34886ab099a375216bcb3f084221f41f481a7142a121c32b4261899213343f98dd4848f134433884e0848b010c17380cd04be01cc11d8c4b14fa254c39c8a7e8393134424285f4819b097c1738073008608fc28b851b019a0c5c06081e503ba031c811913b039216942b68f87096a115413041c984be0b9c03980cd03ca44ec06381dd018216ac20f818182f60aaa066c0430a36097c17380730476312c11f80cd06d244ec684909f169619fc18340cd84be0b9c03980cd06320604905867b0cfe19d4366418180860b9c210841f04be01cc06685e3063208ec6259159047e146c05685ab04de239c1ae88591296069c3118b4d0556160c2a481a301760d042ea818111f6010c27f861f0f9e1e543a281c90cca423446541c9808613fc44b81ed1129060602184ff030606045738245129215ec07081c8848b187c3e7879523c21d5c4a241ed848a0b5a066c043047e146c12f82e700e608ec625830d083e1084397851b0a2e16ac08488590d6607b412387990d1a0332397c5a51696427c183c8590d660c1a0fec4ad03f91b9e1d586908dc715bc2ca41919ede0642348c7b9151e42fc16f43cf896e18441e782470631194e3bc86108c9f0aac294c0390e5d11ae267893286f72cfc3b642718eda1bba130c4210036400c299829907d1091e0d382470c9d07b6620809f08d6069a066cf750a922d32026c5bb0ca5010e02181a104be0134021803303da1e0c88a83e2809b07b4066804d038907be5338574809b09840264075832e23d417f8574809b01340f68043019a097c48a91010b2a096412a84b105fe4134138837b00ea0c2c1f681ee86f7097c02181ed2202033402685950fa216a2026c04d04c30684021418da1e62b340718164809b07b4066804302c644046618d7f13d2098442d84e306f6003c00e803710da01342d68883031a1282026c1ed008603348808cc310b60dec01b886d097e00d400e81631afe27a413084e3122a01941ae83690b4214a420f842107d60eac19187490e961aa435683370d221434026829d145a43fc46345298c66098e359826286f707b4066804302c644046618d7f13d2098442d84e3122a01949228087225a063402083e30daa266445681a313622424070820710da12fc8db87a70f5a1aa43a8833707d605ac20c86e307562d4a0f6c04304be0dec0f685290066261447a809b01a114a6019894083db1b9c1bd8043019a097c0f685a90a521d9a0f6c1ed06f6010c066825f0cf62204173807305ca0c5c18685e304c60cc48d141ed86f61b9c02180cd04be07b42ca85a90a5315f43e187d10ade0bfc48041ed8dce097c0f6825f019a010c1bd88810a522014130452984be0334021837b11021b9c4e3885b121221b425f85a10b12088c8db87ad0ea20a64294870f07560c724e3c04306f6369a402c04300ae097c4024881a1e62b3429e856f12010dee12f82e700e6010c373837b021a16b23edc07f0b5a0da42d4807d056a042c440437b84be0dec3ed86e686f7097c1738073008601fc37380cd06f6218c8798acd01c6233636a886590ca05920dbc07d00fe16b40858369083e23340db80ab02ca44443118f5686f7216c12f82e700e6010c03e807900fe1b9c2c482230b5a0da415a841f084221b41f58805075612fc13084e3236e1e9c3d686a90ea20dea4d7c3f90ca1264620f8f5d022644b45d1853308011b9e53f80cd0dcd218e2a28862928326141f181ea91e703040f2849b2126107a466c1b702f605923ccc65517d9098e2948ae10ef6098c514426d828607fc0d286b484c31e64130826d192d22060d3867310f91b3643e81a68acf1354678856683df)))) (q (q (ReplayFast.packedGroup 6 0x340205bc57f04be44540b2920b008619ec33f8317179621644e78a77038a05f2039c2e5016e01cc08b83690b4a235c5d480672072097c120811b234e04f208dc675076e046a039c079016e010c11f80731bda06dc36a913b0b5a048c33f91e50a6e32b45418c5b150106de039823f00fa06262d686930afe2642039c36900ce02dc2d089090216108420f825f06ba08fc032854b04ca06dc14c8319212a01cc46681652222059c21c813b04ee0a240c490ff18fa2b0a144c8fd01e6235213bc8fb158232e4564426592ae19ec33f83170fb5071633f900307220fa20c6c2210dda243205bc067116902ae26e84e509c60cf46ee407380fa01e484a80ab1ee5019e021825f0486019c2a58acd00e602b45a58c4104ee0fc438c8735016e3d9c2c080e70556069c0b382e2816f2d2c073809f0a7a097c03f807d084d01ce033825f00e63d4405b411b95c6400a05bcfcf031901ce12f806700e614f411c8fff0ade02dc08940cd805e339205bc53d04be15bc36a8863159a1684432407380fe41747e780e70319019e0338fff0b0208ec2d4406784be019c75b876d0cca45642d584b1096a0bfc6a382aa80cf0b9412f85470b12088c02180670b5216bc2a087d10f860d741b4856f00220c2c2e4874f0a9a23dc0a1896880cf0b9412f854710c6146c28b823f11b208ec7e78ba9021e34240d384210aea03dc2b783ab05f20c2c18684b5079e417c678847d07ee010c47480b7059e32841398e388087097c021806700e6133c066826510420714715811a84cb097c02180cd00e60b9c235425b861a42020e2c0730086097c4ad80cd838a03340338089008608fc06641c580e6010c12f82e5054103360e280cd00e6010c2d286dd14ba019c43041c580e6010c267825f04b62b3426f80a3038a0f2a12dc07304be010c2679081038b0c348fb40cd80e6010c2cf806704be07145748a0d07e60994066825b15b203ac90f8aef06162fea12dc5a504ca198424d825b0b3e133c14490130fca03ac90f425b89da13c412d42898a7a310425b8bff026a106a12dc25b0ae5071612f804300ce01cc14481c4853718d47fc428985ca3cfc132c5a50cc2126c28e82e50842482c28b859f099e04d425b85bb1f4621f212dcc410fc903360668569243d07e60fc8ef70535084e3b181c9041f19c422841ad948e2fd42b7865301d3029485b4073808618d402180730a4e099403381c500e7010c31a8072819b0e14620829680e70b9410780430512097c0d6859500e608ec14d80e9155611442cc80cd00ce2cfc270825b095e0c2c30884030f1506b610780430512097c039823b052e31042288ae90b32019c06683f3167e13843ae84af09a20c2c186861108061fe40d68212841f0334033829f041d0ab617c82c7096a1d7214fc25f00ce0a24039804304760a6c07483f3052e033459f83731d921d7417c830d03922592144c2e704be019c066829f05ca16541448317061a15d412a81f303f200440fb86d30ba50a26033870504be01cc021868503920a2214fc067019a1c1412f82e51e7e0a7c47386d3062e0c2c1568684853f097c0338f3f0e0a1db48ac84ad096a0c2c18685f50da61a142ed8212819b0334132c06716a1098e2038611026b121436f40cd808608fc17280cd04be010c28e8073026a1654431830b034e09542ba80150032292a09ac13504be010c28e80730b56126406685950a8e218c28d8517034e098c20e8611096a121424382590ade227c0088019065a17241ad426384be01cc0d3840317fe0fdc0af83290bf21f1c53b41358086147420f825f019a16542a388631df601cc03381350b56069c1ae862307ee15d4186865110fe203434f829f01f228ac81d893c826b019c13140cd84be010c28e80730a36145c03382e52046033479f80d31de60acc0ee8317061607248ac88e7026a09941ad897710a90d6e20183e9090e0ea2132c64d088a069c1ad8bde819b010c12f851d00e616ac811835d05ca019c06681e503c20c5c18581c922b2107c2f1842107d20e3c1c3826510a20a7c4d38a2c870f019c3fa829f118d098e433829f1459033612f80d300cf010c12f80cd04c6019c0f6c6410c561b32033c1ed01ce010c12f8523019a098c0338503053507b60f6804304be16541c38263019a218c03383848a4707b47a881ed070e010c12f810f0c56038c2ca87d10b310e1e0218263019a149a131c263019a097c323426380860e1c26785a50b3e187c17480cd03da045c12f8b490086245488085230c620fb4131461f8086187c1c3c38705d20e1c02181ed019a097c37185a3070a218c2ca46e3822e16ac88087d10ecd0e1e0f680cd0086097c0398387148e2fd43ab86e302161654431825705fe069c22886528dc707b412f86e3021d1d5e0f6825f0dc6044a1c3c25f03da03340218a470b2a09642b78b1083db010c066838705d207b429347399db20aaa320c641171507b6066825f0c8e07b233bc4b720aa44b20f6c1ed00860e1c066825f05430ba4150429d924226d4137cf45136d07b61c3825f05d201cc2d581090b16077412f838705d201cc2d580cd008634240848a470eda3f1c086826f0e72162c88a803917ea408c1ae84ff10b20b2414e830d0cee26944ce81ed13a11ce611887c88cef03341c3825f05d201cc68485ab06ba010c811810d0212) (ReplayFast.packedGroup 6 0xb5e21a8476809b01344f54167890a456a05bc649034d01d64db89b108ba2482039c1b90885019e23e840f08fd0136039804d00ea019c05b855b0abe19d45798b1711a2210c033807300ea02dc2ad86750abe2c5c57988d10b4215fc12f830d04ae0b5a05bc25f00e60ba4026807500ce469c44980b702ce0c6420d83690c8e086c213c84d124222b44db8ed51361106e80f85ad1bda045408b909f0afa15bc42c838282cf02dc12f8075234e01cc174804d00ce0c2c0b383690c8e086c4268341080a0d6e4db8999134226c44d6869f0af646721a0c8ad136e26c44d581690f79059e0268067203e213a05bc25f00ea224c8d3807305d2019c021895d02ce0c641a083690b42042c4849101122a02dc3398cc30d661e6423e88df14ee1014860434184be01d48d3807312ba0ba4033910119860d020b3c25f00ea01cc44982e900ce0d6c1ae83690b42042c4848915016e059c202817503b2077c42590c082cf097c449830b00ca010c57b862d157610642dd8657036a05940b383f90c7e23c453e8cb915150d6e12f8075234e25741859081068301342d6825f00ea469c033807312ba413416bc2e900860b5c8808ba30dba20541d4834085ff1a7c7fe40b789aa02dc2f4417587c628e2039c07504be01cc8d3835b009a019c323821b108501ce1ad82ff00ea19d4026806704be191c0ba8073108505d65d4817510850f3e491845b13710f2e24285f2875326a41088a24863b12fc230831c872300bc630438f8c1e13f21c3cd9504ce386a16bc25f021a0b5a1bece651a2a0b44719435b83420bfe03382ec809b01d417f859f099e097c026434f9b0a392c1678e308683377c1a88ddc86471f4c61842ff80ea019c2c940b38086328c6c282671c1901d603a80b30b5d017e02f8177067d0b8e021904b1abd0a7e3888ce884ef00c427282290941046e2608023023509161178966823708d450c40b380ea097c08d8f4101660b8c75b890704ed02ce08d8245016601d47a0825f0236010c1718eb71b0e36241a886ee848b028440a82e28167046c81182451d8a01d47a08067123602cc02180ef053d0b8e03a85aa848b02cc122811b00ea010c72885ab06a21b9472c4245816601d40218e6281670b8c03a80b31e82046c03380ef1f960054020800f0a2a0ce4762891b04d2146412f8043048a309c6eb8405044e0cbc4118e0c85c709a412f811b00ea010c2d58f411d6e1c6c37783510dca384214fce49187a379c26682270d11084e021882c8167046c8118067023602cc14f8213148e01d4021895108a23d946c483510e363b1440d40b38166084c81c806709e201d464e40b385c602cc109806701de2fd402181c51bce13340238227136a46ac1d585df22b639e2171c21304ca068408d807504be0b5e03382a18f060b5c1f140b3842640e40338075016613c464e40b38b12046c0338a47042640e414f80b3054203bc13480431bae0714023822710450a861098264816709a402180ef020e02cc6eb81c500623e443a4874b0d521dbc1b384891d8a1c6c1a88f4f1c220fac050834f06fa107a14fc21300ea1bba0e2c0430389084e0338a4704be046c03a8f410ed905f62a281a6823701d412f8f5d116a3d043f485aa80eb019c03a810d023637dc2d488d11085046e31a811a82473f2c8c680f680eb22d403a812302f906b626c832c82fb097c7e78df70fad048e033811b1396097c0918aab1142218a091c5a3070901d608d89cb00ce097c0858fd91ffe218c03a91010fa2204208dc11b00ce16240be81ad12b2084c81c826500861e44084825f01de01cc176884d036e162c87d91150246007401d871b0c162862109c1ad226605f4033825f0c8e19920d6c06702fa097c17681b721f63f2c0be829f0b46097c033804306d20bb40db88590d66084c186879908fa06b2109c17d00ce0bb40db825f0632046c0be829f04ca019c81c8fc70086200c811871b06d2168c176817f04be03bc18b88590542027488a8529038200741098649017601b44428681082e1aec361843707d61aa43a9863f1e9e0c8c6ed42a18212162a14fc067148e097c323876c838b07147244265808621220dbc0c1018e077439c41ad891a1e720c0c4ed0c2105f603388b502fa150452385a882fb22d408d806704be191c676411b82160434033825f116a046c18082ff02ca05f432385a90fa20654880417d80ce097c2d18a4708a2069c7ec8fff04b206b4880411b821a22d4085806704be046c033825f0c8e1f0c2d4411b948e03a412b82b7188a059205bc6750a7215b2033c2e705ca019a039c90d231a144a033c0b700ce40e40be824100e6427c6f6851280e702dc0be824100e6019c81c825f06d206042d0811b234e06dc87d87a0830302dc0be824100e60da4033903904be107c0c090fb0f1e16a20c0c0c103ba031c0c0417d853e01cc90580b704ca427c28d806704be0a842b684b50a7216ec7d1817d03ca078424d887c85430a7c2cf8073241602dc132851701de088c021825f0cf619fc442830d062e206c58e8bcb0bc61a4214fc0b704ca01cc03382779f0e427c22a89510dde010c2d581230afa1c6c7b283511c2239641348d8884cb0d741a041c580861cb20dbc1dd027902de12f806700e608fc08685af1bda041c03e8079222a16b429b80b70ada12bc479817d90b2)) (q (ReplayFast.packedGroup 6 0x2fe05f89be86b33614724827319450bf60218ce51a3a09cc632429f9b0e36241a88d8a853b343c6c282cd1c610a267258d8505a6343a042c033019e0044042424f95062a044a988e1039e29ea126c5a319e506ee1ad8a7c80cf0ec455a8e9c809b0a2447d4019803206ec1c1403f809a0c540268309007e0da40268067050216bc31a81899502293c0798a82807f00fc02681890c6a0bf20c4c24f00ce093448b804d05ca0b9c1848188849f019c1268917009a00fc13d9039049e0ba418485a911a221344e989d101e62692127c03f00ce093448b804d04f640e417689cb0436093a126c04d0502019e1268369022e09dc03385ae84ef0684136c23f0e5d019e126913b23ca0da408b81a100ca1b5406c83f1009a16242ae856123ee243c0339069047e08e4206857f0cee17cc1738097010e2a0413b85db14b609b447742779cee36546f482771c95021e14e895e80cf093489d8369022e243c02686d501c63aa42b091f723ca06840728b49007e162407782ed0626184c31a840f0812019c2068ded010e3f3477384491fde007470185b10f821ee4547896509c6226414f85090ef61e9c3d78c630dee1c0429a874719490bf618481f6849f21344df424d807e29f20fbc785153500fe0268315007d038625a8545014b06040d34077a2fe090201fc03f0912013405280cb0186032414080e100ee0b941848421083e062428b823b2046093c08485a30b9207240fb82fd0556284c12642fd891248a2127c04d0a360b9420f84211f0e04542c9878701ca14cc830424d8372006c23e889083ef3f2c1fa80f707f6005c1f4843b19e5062620f804d0192030c06585af22660904363817b080228542c240e1847e245a052c03f05ca00fc052823f022e01342d282831de20d7446c8ba904763ffc28e84ff0912107c18983090836069c82f85ff07820d0c5658288814b02940c4803f1ea203842d44189814a3f3c03b803f0912013446b82410d8e0b942b0855d083e155c2b487090d1a100450a83091f35029603b803f0912013403f823900f201f47ff841f031216bc4ac91330506042c7788aaf049a0064052816507f2093c22483130b5211f41e082c503ee025c6e8424d80fa17f40bd81310801062601f807f00ee122420f8421047201f403c804d0aba158448483130612062408585a10b9215a4126847d026a195a126c68d037219341ce84fc831301f403f818881c32ea432e824080ef0b9c01fc04d062a00fc22380e1009a109c1e780ad0196030c064827b1db240e47e3807706ba0934155429d929a03cc4b0424d834612241ac829d049a0bf214ec3c1053a0f221acc48108fa0a7620381b9037a284a03bc03f009a0f3c13d90391f8e111c0708281084e291c7b280cb091201dc4a88ccd06b20f04126829c879f109c01f8447148e013408b810f1ea21694071825c86b72a0c52790db12a50d0e550895f21b62962126c4551872378c1138d8e807f0384213803f009a093406180c91db2101c223804d0192032c056827b0502174c81c895906ba0aac0d185a909062344509884d03720f0417ec81d12560d0c494424d884e038401f8407009a3d445d4839909122134184835a807f109c2238489009a105c01f8329208a0cac839843d050612bc4ac913300262ea42f988191de2417c1d341379d422a6474c83ae807f04dc01f82fd04990f2624483c885fb013413d903911a216a2126c03f0b5e03840cc81370556068c244804d01961204084835d2266111c20b84271ffe21341e7824d07ea02b40cf827b103a249448e8db50a91093650988190262418209bc03f226625642448447082e109c026810f17523d4407183990be6120418485a90d2e205440c905f026e0f04126403f8912111c0708427009a0a040cf8199021e01347a88ba90732157465688d7082e00fc89681790e12183c27e81a707ea04e41898d5705fa3e6a223c2e901c1109e0d080e185da18d4070441b809a0a0c08780e3058109361d48491149d03861268df70b52234407085f30912109a17fc17b07ea018a13fc1310b6d0936070804d05fe40e412680e704fe043a1e4c5a708b2116c4b742ff809a15742b08607088e16842d2854b01c217cc1ae82811752069c31b810f195a0e6442682ff08960f041e784430fb20f241e2803e81c318d4070431f85820a0a070c44700ca0d7402685f30612106c2d48df70afa304404383e303460c7c881820719b629044b780e102861ad218fc31f0d3e123c3c6861f0c7a1cec30f82bd05e9187e34f91b311a5106e02685f3088e24540e3835d0912152c2ae85a10ac224248fb86072072069c8a486370c660bfc1e0864d09fa3b9c0b184050836169a17fc2ff063f23f4658896e85ff0bfc18f82071135111e22386350ba7419402644478c6a44042f98489009a16bc6f685ad0a9615842bf8fef102a0a045a4844720be0f0430f444789122a9420c84470ba6187e54188e1040e0bfc31d8a7a8a93152431f45f3862601322e9c44b1b420f022cac55f20063dac5ff45939f963b1482b457b821605922b4c937034d15364f98a7113e914c609d87b68a53221c1624523917227cc7b189ee8a331604468450385fa0b1a25fc05d0439128633a83b68543043415044779a2a11861698e6488ab1d1460f8225181d10de0d3843585fa14c220dc8df0c7e) (q (ReplayFast.packedGroup 6 0x3d4c29846cd97ee03e46374685821e039434246b593020ec44c9464b804a00bc5f441db83b6192a093cecb0576049c09482aa83cf46040f3469781f2322a346cd950cd6392a14ac6c71f7e265414a4689833e2be2204ce411cc230d42048de08d0b349c10e467d97ca362c7308235186919de896810e83b7076c0b24665802219f232bc2050f01194e44c84cb09823a9230ac6530c2a195a32ec92308be271232bc7711b5d194e6e787251b51192e0078afa8c2b0ee41d68dc88b670b1c78b85e28a87150c7b243b58c2a154a10cc21b076e192c10d821907320edc00a80170b65085e10b83b511da3302328c407030119361078762800b00140b280a300350fee1fd81bc8c87028c321464980263cd2323c56f03dd05e60bc80f7067a00540e0464186720cec25891ee8c77252c340460587ae181231bc0d1002a2c12307c60f1f5518ae01f88268c4700fc430417d82fa1d7230fc52f17e1185678d83208413082410187ec8c1f3c6c6e546078916033a302c48516b917fe4d18923138a436c4df459b8e2608322bdcbdb064e30da2bcc3b7097d155e09782c889eb00fc1b6427f84fe059223cc451096d116e2788c2288ab30f4601827317b501b6012806c88831b6447c441983a23312204c4e50af10ef602e9046875f039c2b74377825e0b2a1afd241138105761ec815c8683341c57a8a7285ef0f6424d42a186be166a0fdc14d0292226a00ec01d0f06014c04480330c2a07ec1508089003a00fc019924504f6404428441fb803a1e0c1f182ed0c6607ea150c01d05420222171c2e31bcd0a3e0ee8164845b12ac80541df819e0c4c0684175927e0a944b54145807e15aa00ec01d2202077a013c1d102c1007600e909d003a0224883805100a624548808037248a242401382ed078a0f54316835b06260a0c2ab85ff0d1e3bc4220413789ee26d200ec45519920072033c137075e0ef4033401d803a18cc176401d85ee007424c8089122a15ec0858027008614cc176840902ea08b44d58989115a26b418989d50c0a24841bb8144845b08b4316845b051e09fc4ea8a7685ef1154664857b084218cc2bd8915004e115417b9149068e0c5418482c5045a0d0217bc01d011215ec48a8d390832042c013835d0c0e090c1ad831506260c2416282f70f822a3c1a0822d04663f6427a885d07f211e217bca8b150a255417b8a50845b1f04119822d239515ee176840f0af5182e39182b08aaf155c141457b803a11541b54535859a0b4c6f7450994fe26a41528a24887f2714491810313450d266758db905a2366a013d101004d09ae29a8348804f009c0efc915038e09ac2844027804e24548a584af09b210fa013c02703bd158668783ad1a2d11e613f857a83bf158400e808914ee18fc46f849908320fe42bd81df08f1181e22d8d22887f0b24298427f887e09fa2b0c561004f18cc01346019a3639dc1688e368ac3009c044801d122a1014085817503f70bec298402783f642740fd801d08aa149c04480ef084212645358561091e391c68d8e6f0776009a2b0c67b0bed07ee2b0914d0ac20eac22a8527011203bc1eb81fb091e009e30580271c8e32ac5af8d1b1cde0c9485587c483f715841e383d7004e0eac22a85271d52123c7238cab1b22346c72b8e6f1cd21334192811f03f504ce0a0812f826604ba2b0c4550a4e123c2b045ff86121efa2f9c2f91169179e47180ab8286255200ec01d011202ac17645d38d6614c22e6c31506b515762a38309232514fe78b84848a6b14fc5814533858a0c241ad450983b21802279c52f1ae110ee12f85088157044c656853f0a862aea013c027005e00ac632401d815602245a483e31f2a1154664801d068e13cc4d440ab9352022448a8533006e1154664801d16920f8c7ca8503068e126c21d91e5015513ce46d843b8226038c7ca904d087612c412e443b9f2a2a9c441904d157a349a1f6c63319e225fa055c5cd01fa237200ec089220224540778b491f2a14cc1f683e3003a02ac72a8d1508760b042ae88db135110ee6538d8b0dba384c29a86cf059a0b4c1778e331f3a399218ecdbf1cf102ae04489150a6600dc5a483e322020fb47ca82ed0c2618cc8a482890ac202ac21d8ee709e6102420288450639173e232824e8ad30b34719443b853e10ec2b4437f89820dfa2e6c043197632d446e88990122337467445738c7e380c29845618ac236421e9c5730ab20f4a2dbcb7f0ac9161602188068ad334441a88d128ac3346c1698e768a6314c47044549806215222aecaa7051e069a2abc1a718960b021c8c02b07211526014802d18d113ce46f84f30c7d14ce89681128a13151c45a4503914a29f21cac395113d13ce8b984f307ea173227ec4c10d910d1e0218346804f328c0138d0e89230a8c1578a3c891f26a4540850714fd12266c282d31c9512062558b0088b701548a480e72029116625a8bc088ab00fc04444499a3636441668e368783130411983c0888f189c2dd85e688770b4c3198fc8820b0414474442780861e7220dc0430e35040e2f08102828b07fc0a2440d80861e42200c043239d0ab613d82ac87e303045584111851a044213ac04304e90ac602182b08573010c15c43cf8b9e140a1e4c2031e5905ae0218ad2828b05ac0a243c1808620f21c1c27315450da66728d0504ce31921adc04313d5) (ReplayFast.packedGroup 6 0x140a0bec49911bd02ae055885e82ab05a40b888e480f729dc4708953149e29ec0ff835680cf00fc2e581a1033e01ec0aa86330bee0c5c033415580ce055406582e500f641cc01f81e507e20d1c17488df02f9055608b819902aa1e940334155832e064c0aa419780ce00fc5d481e6813302644fe415580ce05440aa81970c9e19da0cbc067019619da0cac3ed183905f64f681951355055e263880112590496071831e80cf0ba4092806700f60c546da4067824a00fc03a817d00ce06640cf807b20e61adc01f82e50a4e0684092817f01de0c241cc85b3109a055a0bec1a1021e00fc071819900ce1adc1728527024a0a0c16085791085019e0fa8067025e049418482c480cf07d401f82e50a4e067c0d0812500f6065c0338f6709320c541848a770dda1b645ac89b680cf00fc0fa817d032e102c03d9073033e068484f849904c2019c53b426183ea04c20cbc1a1007e48720bec1f50f0d05360338690824b068417482e5007e149c0be909f1ece0b941cc8125109a2622092c17d213e3d9c0cc819f05ca049403d803f00861f7401d8261073221340a6840b093626ac0cb8572829b213403d803f029909861728203807e149a0a6c043029a080c49081a5061a26820bec12503320aac01f82e50a4e042487d89a9109a2a9c80a88bd02f906560218a89150e141c334414d935624840a68260824b049420a878c824b1e342058117093200fc1728527033e043c07280e701c62ea403d803f055a0c140ca856b1cb612047548125043a0e84426806713550c1603d810f01ce1e7442682a10ade12b425a85450bf21a044c342ada08a0ca425584ad043a15bc42682a1916a2622130c9b5124226ac7fb89b082fb33cc182817c84a31aac7488dd5059a356a0dbc2611f0504c609881b684070d7c49089b31362080c15041b784a23c5c1d241979f3e14fc2fc866f09564834578419580f600fc3bc41578ca6113a03fc12f085101ee03d8313032a065c03f8107051e01ea03fc19500fe01ec0ab803f0f2a2d247ae8dad0d6e140c2098527068e123c7304195807e104c1728527033206dc156807b0822032c20383ab02fe03bc0ee83f105560e7c28183470f0a39347208c35009201b60368025235901ee0d0807b007e0b9418a83090f2a3d9c84f83990822172c281870480f701ec0fa841301ce00fc17285cb07320d1c1d4407b86ee1edc0ca807b0fb91ede3ca8114889f2a3c40482de8853155c78b86b286ef0684156c4110f1906de0d082ad02ae0f6c01f844f019606dc6fd84112046482c81284ab095a12bc1bb80e7021215bc28186ef1ad62f944c4824113ba0b1a1bbc42906ed06de156844f02ae06641e281b7018e077409c8868836f0ab40db844e8f4b0424147444f855a0f545d4844e855b067c15647a193ca1e842638ebe8f43132c4f242ad83421e5484f8f67082600fc15682230a4e0e6442642ad8f2a068484f8f67022e0f1420883d507b60b9401f82ad0612140c2d98964855b482c58c89890886010c29883cf055a1a0424684268f3b2ea47a883988f2b10443c54791861217fa3c6c03f119d1e2e01f836a8f0f068408741bf9cf238e41688d1c800b06fc00287988577078415d4209949a08244b4432386461f4c603822518351e166b68d850982391a3bcc4d50ef11d1e5f78747187d1b3e36783e88f07185c221478183b2056a3bcce5b0bf11dc65038a0901e6278a0a3c8bb13fa280c500814713ed0f2e26a83ca8edf18c480645b798a6334c07c8e6482c300e40b0436980860da21acc04306b1092e249824a82bb04a40ae4541807e16da088c1f502210a462a082908ecf103c3d2412389de048a17fc00f05fd1d5e13d8a9681c31504070474f807e288a21ac68f08691cbe0128ab682a705640a9801a8cbb1cbc6f44209840e0822148c2910add169e32e85a68e9704bc1624425884a21ca3a3c2d318051d165eb8bd505a62f9a39cc0551ac51cd61e782fb0a251cbe67c82d31abd037e61a8d8b1c9a037c730407580ea1c24396c3150e4b0c24040471b83b20f8a38cc0f314ad1c4e00989c88ca7194c44c8daf097a36aa13fc3f907ee09fa388ce411a42362a125d1d504951c260d0801c8dbf2cfc2db433b9a4e22ca14ac29522fd03ae4b980eb06750a5614a86c709561fc2352cd951bd2089c61f46858806430203ac075062a354c31a8b3e8b970ba4294c2e50a4d13868658c2e87db08ac1128c0a87a719b4270407585020c5403a8f511752349c4598685108501d603a83150612020491d831506120c4c29486a507da213416385cb07a51a961748db50e1e1a946e991f318290fb618a831302be0fb43764529904a26cc4db8921134226ac34e82011b850a4e8ca85e3052614a2040c2e7031101d62a58281062a0c4c03a82e905ca02047a8811717520d741cc884d0dbd0206764807505ca0ba41898309062a152c0fb86df010e0d0c0408375153e2f942838e6080eb01d4140811706ba043c0728ba91ea20c4c18483151a4e22cc10e8705909a17fa03ac31306120c54764870500ea0dd433e4075915a26dc49080750eee2682382c2e710fe021c0fb8f4506850f4e17d83cf07a64652376c8c10a611b8e6f08e61045e30d2366c6cd1a311b7e4db89b51362020449046d9985624a236acba902791b4e24c806687530ea42478de48d9f))))) (q (q (q (ReplayFast.packedGroup 6 0x10c39784a307690eb68b48e7a81130684044419b898202240cd8d2d0786010c11983ad21120402044c3c301122b7c6d182391d1e0eb471d8def0f5e1c040b5842d1cf60fb69058cb687870f0c71d43e38086165c4f843c3807e01d41ad43ad875a37bc11c8708875b38ec27283ad0f463a121d6ce3b09ca08cc2608f190a190486028800f02420f8a1d4c05d243d0e9e01f8b0c835f010c4c4415182a206ba1d2c047044e094a1cdc4c70b350e5e0098017056638021c8c9db13fe0a9c419438f805245d412c437b8c663e5a1bbc331234626f21b1c067009a17221afc4d10cda156c2cf848508f1065651180d7832a035a0acc4f506d504e6033801d022901360ac833b027200d403382e71dfe01321abc67b0acd0cee03382ec82b300fc01a80390272045c033815f081e0daa09cc035007e0c5c0ac8313054215ac09c42a185ce17dc0264139807e00e41898159062e00d4007833b02720a84293884c85433d4401f90470bee0d1c3878618827300e401a8313061604e4150433b807200d4189830b0f3a04e445a8d5113150cbe77f83df1f490c7e033801c860b07443c0858c858315241c842ad80ce0b9c00e427184e21e7a130c06704d909761d6869484b300a4106425380461ff2128c49909ea46020feca7f06c621820dec3610e21068e1fa838e82f738dc61782351b05059662a832717c105565a3848c827b31e45ed8235195504e67e7810f01ce15d2098c35f131504a64448e48824b37cc6048e2082470a041bd40c983c2049a063c3dd02bd02ae173804c80f7019c414404d807e02ac04380ab00f63f3c5d48f5102ca038c0268313062e00fc59f830b04b222d45008a03016f03cc4f0404d80f602ac5d48fcf02ca038c7a8804d016e13fc09d803f167e096445a8067007e24bc4ff88bb140205a40ff86a1131d02de03d80ab17523f3c0b280e31ea200fc1418125061209744c684b103f902ae03d803f015602dc2408250816f01ec0558241016e2dda061c54504b102de088810e815700fc03a807b17523f3c0b280e51ea209841204087899e1b7a03dc04d0446019c0f0815f1d962c7444e8127025a04a4184831505ee01ec11d81e100ce2c74140825f1d9604a40968331113a00fc07785031f9628143c1848d018d01ee7b3806704820c7c2898f9b140a1e0a026c04d00f600fc04382e7062a3d441868b3f08d6095c5bb40a5a42e0a1c3058706810f013403d81171f9e2ea401f844d05ce3d44087878d167e038c12e8647116a2f342a680aa80f70294026823b044600fc1738c25167e030c18b830d0eba0b1c691807b010e140c4b24087807e30941638859204611ac0db806701de108420f83ab0176160c1fe869080f700fc612830d058e0c5c42c846b2046019c077812310ae021c40b891900f5021e0db84991fc602dc04340c3807e0b9c2358b3f00ce030c3c581151ece15bc28186ef0a45030e811803f05ce11ac0db8b3f044603bc09180c3022a126c7b3856f03ca215c18c88590d661e64373847e818700fc1738b3f1eca11ac61282230212155c0919023036e03bc06180c1224a1b9c09840c389320c6442c903f010f1a141d38086814b055413d828101860324026823b0446019c01f8635184a0c2416380a5083e05ec3c5909f022a094c89640a5807e309416383151a46032c06488570346427c7c38115093644b409c83c3027a02920d1cd23021200fc42b80c3019603240568067037a107413f817b0da60aac47881a317c6258a0dec03f184a0b1c0db80ef0756100c0de869082ab408c026413d873611fa052c48708e60292063cc4d1b761f2c3d0404d809a045c1568317055a01347b38241007e032c2b580ef018e0c1403b8154818f0ab40638241009a045484f805d1ece00fc065856b063e0c2c486813d1f3611b419742ad855a013416082410cea0edc18fd09f1ece22ca160c04d04820c7c7b3830505810c7e18a82ad855a013412083059ece1cd2156c03f055a08542b542ad809a0ab47b382c180ee3e1c07787dd00760552156c04d05ce09047c3909f20d2019c1848f67022a22cc02e890d225a3e6c09c83970736107210ac03f00e906662ab8530809b013401f819909020854128cf510daa090210ac04d0212066401f8e5b0aae15ac2e6853083330a045d48f51007e0c5419d414d887a100c90d40eb80ce00fc22040ab80ce22ea026c04d048201dc7a8825109f648e4075879b13be0aaa026c24101de01340558ec31ea2043c08888b50e6a066429840ab809a090407780ab029a1cd40aa40ab85ce090410a82ad0f16042403380ef02aa0bec7a9874b025e1acc18585330dca1b4c24c8767159e240c05588f082ab14c40218154855b013401d8109065a12bc2ab835b0a610136120804d17523d44087805d04c30494486404d8212097c07783090e9601340aac2df0a622a3c0128198810f1b4c348404d809a0b9c1ae8067060d013608483090e96032406580ad062a0b9c0339073065a12ac2568f6504c222cc0d18403010e0554573804c84c309ec12f8223050a14c407782b10e3e1c843d486fb05be1f041a083e50efe0d2209ec4ab09b61c5c09e414da04a00ec2559115027904c606080c7051e07940bd803f01de01fc098814c84a31a3c620903c83cf1f042c8825083330b7c3e087b9105624ec5214197807e) (ReplayFast.packedGroup 6 0xe56143851d04c6067c2104263807e133c28b837f050e16941ca8ae504c6078451186dd13d5098e14384cf0a2e0dfc090839507820cd4801851d0b3e098c810887c83030ffc0c043c1850e0f6c3a784cf065a004c2cf85a5075b1acc4b2439586fe0c5c449437f86260bfc2d28769050e133c05385a50b3e426c01f848d144607ba1afc2e5083d0bfe143851d1c510a1e2d2849a82ab145c26784b7200605520f7c6350b3e0bfc0f7828685ff167c143862f03910a1e75c8761050e36ec1678e191d010a1e242842b1d723a041678dba814f12cc7af80a7072909ee01283c284bb1b8c2044253a0b2026c04e8aad1139092602188bf195209cc738421187ba42720f7c4d506be0f4a0edc97909a217147f7413981ce04e20d4cbfd04a634ea0cdc2cd1941030e2bb89be8147028c14880c30709064e0f981ee831f276c108898a82df10ac2ab416b8a7638ba0a9c67907ae288444991a70a6e466c26a85e9024314e4322411f80ce064c30340bd808608c44f240b1808608c4335408989a246ba028c077050a0f02004c0511cf600246f780031d1e13946d1822900023a147748d2d005a38ec038c04306fe1e8a001c0091bde01c462180471b46089c0008e85000639ec26680891a89000e76e8002811303fc71d4071875a01460048def1b461bd43a9870102d638ea001c00304ee310a001c0091bde011c6d18227000634b40288e7b099a052464740518352000e71d80091bde368c02182250006348473d40038006002e2698c9e8007368c696802d00023a140048def1cfa13a40278e3b008608946908e7b22d2310c07f806f0d761c0c1a892171cfe3bc470f40019c7600246f78da3008608940018e91098e000437c816b020239ec7748d2c8003000473f80511b46000c74884c7001237bc11280430f521c0c3ba81d51cfa30647788e7b1c3e00c42978aff049232dc003800b1eea17bc2118641094a0fac1c683f51d0d00060388cb700a2368c0018e91098e00246f78225008602240b5820d1cf600048118e8f12623c84775408980e232dc02880031d2200246f78da3044a010c37c86ff0dfa1ea438187510f661dfc0ea89311c3e39f4747809f09de408c73d8ec51f96094419c8e8b04ba3a1c02d82fe80e3000c7488da3098e00246f78225008600a449686ff00e21bf2028cda300063a4426380091bde08940218051196e24b437f86fd0d961ecc0448e7f0f9a1d52044c0091bde0a1c70f82850ab901460048def050e387c14280511cfe09ec2a3405180063a440288e8f0b2200246f782871c3e368c0308e7b0852027c6d180031d22131c0048def044a010c1f28101188634b4086909d02de063c090815280c3131c02180b102d501460048def050e387c04f8051188609ec5d240519b4600246f790231cf605ac37e87b30dfe1d4401882871c3e0a140018e91098e08940218ef11cfe3c9c7d58589054e1e5c028810900c21db44c582e7167d01860bf83ab019610643a14051808609ec4194003801237bc0018051050a0a1c5a58e1e80a300246f780891886011c03085a5099e368c0288e7b0062133411280430bde13748ed408980c2368c0048def00a239ec0b586f90e06000c112810d0066118c70f828703aa3b1473e40619b4600246f780511cf63a3c030808918850186272816b0df61ab437c8703099a089402183ef17220e02028d20b0007368c65b8029001237bc112804300a2000c73d84cd02d6175c37f8e1f0d9602e4209808d111e330a001c0511b4600a40048def044a010c26b89091dd248d462190451a5a3a2c02383c503963a1c27e8003023e3a3c362808f0b4a387c029c27d23e901466d180091bde03e462189091cf605ac37f8751044a010c69083ab01de018474389e7176206748d18e8b00a2014c0ed40619b4600246f780f91886242473d816b0dfe1b2c2668225008601846e39085071e387c0468e7f0a7a2e244478433017901866d180091bde03e462189091cf608940218d210756070c0308d2d07763a2c33f915c80c300d40ce82da801300247478e3b07da16447488061080e32dc07c8c430336368a203ce3b00123a3c1f685911d2201842c480ef00ea230c06943ed80123a3c6d184c11c7608cc20384411d22018471d8909188603e41f644419b4600247478e3b0086110473e83fd1886113403080ef00aa08e46b14441889a306473f844f0882310a227ce3b0472058a226cda31c76002474782330982101e0218e7b1bd61bec35691b7080d01866d18e3b00123a3c11984c100860184621844d1d2216442358e7b1bd61bec35691b71cfa113c0b1446b80c22da4621444f80c208e4621444d80c2310c22689091cf511360048e8f1c76368c11980430cd511066d180091d1e38ec02183e508531bf43d9893080c3019403080091b463a3c71d8043105639f41f286fd0e4608cc158c2b1050a01da030cda300123a3c71d8043105639f41f286fd0e4608cc48d8285056100260308e7b09a6002211ec6fd0e460ae2030ce3b047a32dc13b8c4301f2368c11880431bd61bfc36084291cfa01847e5442980922922209ccb71b461d5473f423d847a38ec6d182310086408c3358e7a880f1b1c73e423d988608f402a803301e10ff62608235008a0f92129c4c1046a012412943f18d963cc20a2c6610cfe05121e1c5910976)) (q (ReplayFast.packedGroup 6 0x340a02ac0551a96015c6a18d5919ee1304048405180aa352c02b8d431ab233dc260805101231abc68f4057803e2ff401b89091ab607bc6ac8cf70302356402a8d4b0b1e007c5fe8cf704e600dc496816d07061be437e8d3b094e14bc3ba87b300ae342c2aa80a9003604640488ff5095645c48b983eb1a9e0e34229838881230eac1e287591a9d015600f8bfd1ab200a44848d5b00aa0dbc038ccf7125a1bf439180ef1a3e164415c4055803e2ff4111831f00a10116048892d008a074a028c01f17fa33dc6ac822304521ce468140458a5a09cc1c7845702ad007e68f801f18e635649058d5b0b22010c67b83fd1a761b1c038401f9ab2010c00f80f9008a350c04880b90d961bfc1f28cf6808b356407c8043183234ec4158cf680831bf422f888c805300a45fe8d1f008a31cc07c80411ab6162467b8231047a250a022ccf7008a34d402a8d432046347c021802917fa1624028405580522ff468f8231008601043af8023041a1bf43d98d5b0b123c9a028cd5907fa306469d40459a3e00a40588bfc8083347c020822300522ff411582371a063564278829a8083347c02281af008231cc67b8d1f008600a45fe920b1a6a06c46f58d4b0dfe16943a88b2d1ab1011604c8cf71ab2347c021802917fa0f9437f8751008231cc596920b1a690106020802917fa347c07c862a808300a45fe8d1f0082097c2c480991ab233dc1fe83e51a761bf439180f90561010667b802917fa01046ac801f007e162468f804301f20ff440f80511a750106056803f014e169468f8d4b008603f440f402982d6015c69d8045121206f467b82771ab205ac02a8d030452015c69d84e3008213042c48d5b047231cc014838304e617bc297852d050a068a11cc1bd02d600fc71641bd99ee09dc6ac816b00aa340c02b8d3b008a162412f89091ab608a426088370f5e1eac38087b304b23c9c2a98c732306350a0b5c16b1a76011401b80f1007e38720d1cd0b0a8e350a0b5c2771ab233dc2608d1f0086068c0b58c731a6a00a421686ff0dfa1b2c3d98239121206f46ad423984ee24242d741a39a3e058c13b890702d634d490591431a6105ae01f816b18e606840f54135826a19aa0b5c26319ee09dc6ac81a31a9606c40b58d1e8347098c143831b19ee09dc6ac8d1f008610b469086fb0d5a08e41d5890704c609dc6ac8cf70982162468184e50342142c3098421083a0cf40d186d2850f058c68f426384ee35640c08cf683df493c6aa404599ee34d413b8d590b12347c01884c1008608cc02283e083630d740d88d5b03ae07bc5fe421780aa03c20ebccf703ae347a0f7c2770b5d06c612f803f19ee347c266803103622ff407f80bd04622094024820d013234ec37e87230561071e0e382771ab20f8c68f41c784be33dc0d8c2771ab20604335416b898213fc1ae80430b2e339c21686af09461bfc37e86fb1a861d443d986ad19d22d8c24e8d351ab6184c648816a835313042c78eef070506061198d1e80e333dc681813500e231cc0d88d352416356c11784e500460f8437d86ad085e347a038cd03026a06a4011822f07c21bf43d986ff0d9601c426081811ab606f41e68d34837b306469f8d42835308bc272804700460f8437c86a900ca34ec0d4877d07fa0cdc32b882a8303008c681822f026a0f8437c8703008e13940c08d1f242e09f468541819a0604d426081b11a6a0ad40088023045e0f8437c870309ca011c2f7828521e606020d8c22f09ca011c01183e10df61ab437f86c10982197c0378837074a1a846a440718046352c681822f09ca01c468f41819a16485c68f4153a3ea342a09ac0431a3d02ce059855f229602641208135065a003c01f89270ac6063209ad14b04820cb400785ad203e1e3a059c67f0132088c2b180b3026a054c2d6803f06da158c1ad8099026a09042088317007e1c4c0e3867b0d9d05567dc88e11c16254a0a9c03f0b1216841ad81530936288a0a9ce41194e39846498de0826b00fc09a85a105ce126c1728a23060d04d62af855b013200fc2509003068a165409a819f062e107c0358376816700fc2b18fea8133029c04c803f0cc1029e04c8311013248dc2678153014e480c05940a782a6026491b859f014e12142158a8e82a702640aa818104be010c0a98c6518f20b4c657418182aa026491b859f0446029c24384850856085c690877a82ab026428e859f0b4a00fc0aa867f0c0a06043b4842b12c9060626781810cfe18144198a011406176c53a85b68303480c36e41558132145c267859f02aa097c021859d02a60e5425b8ae50a760da41c382d31b120d441fd8d8682ab167c01f80a7090a10ac43080fd0a61029e2d2876913d50266143803f1446167c28b851d050e02642d287692136133c0f78485085625940cf841f0c1a1874189848c8133029c00884cf065a0054143851d0a2e1694111803f02aa07bc0d884b715ca400c29d8b07091a16ec1ad80990dba026c0c0828e813302640de41b18b3e145c44982870a3a16541af4155807e0a1c51140a7850e00fc1bf826302aa029c5118893007e034c2d281ef05fe06c436e42ff925e3da44fe40a7899e055405382fe82ab098c28b82870a3a1694801874f03de12340aa82e514290e56021842b0a61098e1bf82870a3a145c2cf85a5007e098c20b8395072e16541e5874f0759) (q (ReplayFast.packedGroup 6 0x10c0718351069a3622010c10704ca042437780b3081a02c4021806701de213405c84e5008e02ec6c98d711046163c25d8b670a5e071412287a700761bdc896802119ca2b440968d830b7e363205dc04709ca019c0778023098201bc36187af06aa143a059c0b102121bbc02180e3007e164c20d80b3053e0d4470882691cb102e602182e28167150c1a68815070a1482058c10704ca039407780b3017207141118043016201247e5841a8173408c059c223020e039c0778241015645fc132841b009244f402187851a8a0712058c8231a8a13346c940af89aa3fbc2f440a98ba23862053c223145d0246319832e811f168c0e4404d808e08bc6a2402780ce01340134081807e16ca03ac5c709a218bc28885f4806f00dc03a914b17dd01d601b822300ea346c7b886351fe100de2698ce5006e346a03acce5006f088c11a822917de33e401b821680e3019c1d1406d82723272022c4c7008901860fa819280bf1a4c359405982e6054202bc31b05810156140814480a700fc029404f896605e2017c4c5076900662d680990b5500060d082e5006600042d48519109a17c2006c30b0612034a002c2d105a6360a001c70f020900060cf82e505d2000426880050ce212a2000c005062a0c3401982e505d200642d180011522190c0fc817701c2095a000c005062e0c5418680330032168c2f18531008624bc001865905ca00fc2c4845b0682034c017801f000204fc166800d0ef61ee407c816305bd00360178001003e052c166877b1ade3754057804f001900be02186ab098614bc2a887b10f6a1ea43938055005e0b441678ce080ab302420082250ef500be6b0853519f5006601f85ab1e820d6c23d85308007001418a830d062e00cc174803f06ba168c2f18531008624bc417883f057a000c2ef8835082202ec41d88390d4643443f18494800b001400c902d0822056200cc19f000a168c172803f005e178c1e786b302de10ac17c8019002e0164076402f805e0eac17480050b460724547870f0002007c1668ad710ba126420b83f705ae069a017c2e9000a168c0e4853100860d7401982e5007e162402a8bf5005e2a0c2ed886b136a27cc1518309062628c41a1806b03ed00be2988043151e000400f82cd005e37545f983490ca2069c21c897a80ab0ba400285a3039214c402189ed15162a2418480f314a100160d082e505d200cc2d5857f0a4a134c5fa90210a3215f42b88f41007e01543708fcb00be03dc205800f002e21040ca8333104a26d44db8137017e26c406e869b06160c24002827112721a0a02ac4b905ca00cc2d5851905d205fc02a89b5136e04dc2ed830906b630fc7258803191d0156172803302fe067c2d585190646035c7a0803f00aa14c432e82c705920be418583090c9222d40c740558972182418482c705be1ee4115823101fe01245a0806c80a709f42b5805701ce019c029801d1422043a029c05704fa396c02a805301560d6c07380670ce6066202bd0ef062a096a02ac31721dd014e26a853d0a8101461ea849a8067014401f8053006627aa029c21500a1010602089a880a3014418a8313061202044a988611352015453f82af00a501564d4886100aa0a8c512806b144606ea02ac95300a7062452782e91b4e2384517814317de0af4270405193d6010c0288a831126469c02989a9041601546ca85db15020ba46d38a2f1805015670384471f45014e028856b112627ac021809905ca014c527830b01a63ee40aa833121ae090470c818d05ce388c2c0829880a70bbc040405193d6010c430867b062e0c344a980d31f720144172815502be02cc72d8bb31c4501464f586f1135100ce12f856b061a293c18b89530cf61204021806711c207fc0a1803303da26a41058ce5163a0106033801d109a3d445d484be8067019c47082e701562a0403281690c060af432d8184805307ac01982eb01e1007e00f80531ab1007e0288d5b001234d400f804117f9007e00f8d4b001234d401481c680a701446ad80091a6a09dc0eb8bfc803f33dc0048d35003e2ff409a8029046a089c6ac89471a05010613d8d1e803f002469a8cf7003e31cc086803314ca01046a18da504be19aa020c01f18e6043467b82771ab201446ad80091a6a294c6818d1f0b22018200fc0531aaa010453280511ab633dc139801e808301446ad8cf704e6002469a803104ee356426280ef063e088c68f820d1a421b242c8804080a709dc6ac80511ab600a424c8375063e088c0384051805201d41ad8d1e803f00243358d348013014400f827717fa33dc02984d306520cb400780290012012469d84ef067e101428f4053803e09dc5fe84d30052088c11381ab1a05002600f827717fa408c639805509a60cb40098cf71d8600a403786bb0d7a1ea437d892d1ab6015c24f809100a6342c0478fbb057e0bbc00482cb1cb60c5422c4053803e134c0148052812300a412f826702a5015e00f827717fa02f468f4055805203bc07d83751a95014600f84d3065a004467b902318e60ca401480551ab61d7c02b822307aa103c6aa8b3f00a1015e00f84d3065200a4207852680ab007c26983290052103c36f4051808a481a00fc029003e2ff40288c7300aa04341b740559a960144639920b1ab635642c7802914fd014600f8bfd19ee00dc6ac805100ce01541118229248a) (ReplayFast.packedGroup 6 0x73416c82d50ff60bc204bc72d00d1022e172806980d2184c1768097011601a4033858506120c5405b80f314c20abc42940b790f60abc563409780d2010c4c58315061213da045c0970086262c189892300d2022c4df831504dd025e00f808b00d2184c2c0803f1446056480f8ed71fe2410c06b408b80d6007a034c0690c6a022a034c0691386022c1018ac90086280400f8879055e2b14035800106120c4c560858714c625b4104869f06860d7407e87df1e81022e00f80430b9a022c50089c31592025c43c82af158a16042d68df700d60c24189835d0a962b045318b5712d9025e04589c30086280400f803f00ce039c47d801d12ea25b47b38f51024e050c24780ba8117173404580b7012e0d6c2e6808b016e019c20788e1007e254c53b8a7f150607fc34e83091b86293a05bc067003a007c694835a812f022c033801d003e025c06e9017016d03760458067003a3d4400f40b798ea007a04bc067003e010c50188bb125e27f47b38f5106ba02b449a408b803e0d6c04589c5012e16042d6835d003e01ac1898790812f209c4e082e906260c2434e88af1246268c10283651b8626fc20789b881170d6c04582e906260c2404b82af158e23e44b58a61040a02dc22f845d1552103c55f40b785d2439447c409785d221dc43d87f7101e214c34e8a4d0c7a06940a1866710de438c22e840f10e9022e00f8581074d01a602183151401007e034801f007e010c04580971066280c18b892f061a1ffc4f04097862a007c189808b00d200fc43d85dd12dd022e034801f0002010c47e8315117501a600f8001008601a404580b711760c4c44d82e7012e00641ae90db0612235205bc08b05ce007c05b835b062601a4103808b012e25b400c835d03d102de021801f00d2022c05b814308ba1fac1e480fd032102de01f88330626203c7a282e710f1022e034801f007e02dc189808b01ba3b5440740dd93520a8c512408b803e00040714069825a022c03480dc81c7038c45740dd816e0c4c49f82a3124501a60458069025a046c05b83090232287408180dc82330a8c4d4408b825a007c05b83090626000401f8827108e1fdc4078853014e29340a182f280d304b408d801f016e0c4c32c8001007e022c34d85db00d21fdc4078a4d028603848d0840310e101a6096808b0bb61a6c00f8001023602dc18986590232038c1518069040a24fc0c582a901c104662ed869b0cb2248c4579247040203848d081188237007c01f811a825b010c4f586590e49046e43a89bf054628ea071c01f000200fc46482a30fed02de00f803f07a1022e00f803f10f2270c1518a3e803f007c05b808b10ee12444e080e3158e0b9c56283090e31038e18a80b6811702dc071808b062a2902045c0e3003e211c157899b016e022c1848a1c81170b9c04540e3816e007c15382a5104e0c2418a885310f60b9c0798878816f007c0218390803f010c00f80e3125e0d1c18b82e71406280418580b681c7007c18a831312de038c00f82e712da0c24079894e81c7038c00fc01f0a11046620189ba803f1cb4173801f00ce010c4ff8a010d42039450180f1917607fc50081430bb63d148d089f913f903960218067117607fc1738a01061a050c13c89e0803f019c021801f01ca22ec4ff834713ee0b9c50086a11b99039600f831501c9007e00f834701c70c4c071401f808603c4189831700860b9c2fb870f00ce22ec4fb8149003e0a84013814701ff042c038c46900e103c61738067125e226c4b1896d062a25bc2ec815f0bee052400f40e382ea248a070c1c302be038c07040e58386019c184815f01c6039451a8aa9054a26e417380e18e1e0382072c06702be039400f870f05ce178421f8ac7054a2902072c5f70bf60b9c3b7821b016610fa071c1c302861ae2070c5f7003d03762078a34817b0c5406940bb8c422fe2059c2230e122132058c2230e11028e6108ba680ef0004176406f83524224496405b898a1c343bf404d8772007a01ec03d08e9008612f80e7007e00841d7804d01462cfa026c0210086041c08480ad009a362c6c98d910b1e038c07380e504be02c41218043007e044413a82410e2a1bac4cf404d8086016c07180e7020e039412f802101620ebc295854704aa090c084803f01de013461e8c3b186a30cc2c782f9022230bc1208c17133e139441b828b06a61e9c3d687ab0e3a1bdc3b987b30b7a16e41b3854f0d3e1a2a02dc4c7098239d2026c25f00420ebc2588043020e039c084806f009a016c02480471ca2379c03b806c80b70424021802100de013402d8e62809b039c12f80e304aa010c083810900ce03bc05982f9022238cc6f0804d059a38947208d1503c20f9c0af40b38b1e038c07380e504be02c401f811104822702037c0e301ce041c072825f004202c412a80431cea0be4037804702223792058c2231a7a2132037ce3700ce03bc4118449059e391c0f0815f07ce39da02dc02304be00841d784b101ce151c02180ef046a01bc35f86c30f661ebc0588e5906a2016c72840b1846a008c12f83af096a12b429580e701ca041c07180ef0b1e091424e854f0c26010c12f86590bb617d40558d3d1bd10086021810701ce042407786ef04ca02c4059840d004201b448d84b1083602ec08d858f06a23d9472c40bb8162039c010891b0836042403684b10dde)))) (q (q (ReplayFast.packedGroup 6 0x26407e801f00d5013e7d3804d8032026401f804f0086013412484271b1e39cc2188a16809b013c04c80190c7614740268a6d020901360048019009e010c02280ed009a1b3c53b404f8b12026411f8045009e02d400f80f79806364c6ca80251bfe3c6c06640b5809e006400f8d8e809f088c33580458032002411f851b0a2e088c2c4804f016a03dc07c801f1c8a36146188ca30912131c65981cb008a14ac29786c9026a12dc70680fb0b82170c2e28d370206390207cc009013203e207ec0bf029d03de00f804f0012122407b8009009e04ec01680991c92361405a8223007e162432c8317073629bc2978e0c81ef04ec0a7829c816b013c0048099007e097c0218359038a0acc09d8289016a0a72027c009013200fc07b804f04be010c1ac81c5028e343a07bc009003e3612027c019001208fc04c80f70292067c7d3804f01f3007c724404f836e088c2c480f9169e083437c86fd0f521ecc0278ef11bf9013e2c480fd003e013a07ece45024a32f207cc03f057503de004801f1a1d03b601f819f0575013e6ff8e4a8033094428e80fd003214741eb83d9007e35ac02780ed082214042e740ed87ae0f640458d6a809f11bc511401981f212640048019009e03b404c8f410a3a03f428b822302023f2c19c83f501ee003c205815d1735040653b8a83150217647e4868d0dca10ea027c03f062e02f407c84990a3a03f404c87ef08ce09ac18b851b00323fbc7a0851702023f2c19c80f7009e00543dd87d116ed040653b8a810bbe22c47e440f9807e05640a940099dba08fc28d80990a2e088c01f8ee12046389c6098d4d0c76055c0ad80f90202002400f887b1cda198c7354009807e052c778889f001210940aa866310f505566db82d31a81052e14188b51065002600481050396052c00f8e788297007c3b58d948203088c04c823f1dba3b848118e271a9a055c0ad80f902aa168c0098ec30a36145c0a58cdf01323b8400990230a36145c1118589029600240828caf1916131c11e81008297058c16982fd0295056e3a28327003e30da07cc15702aa168c8118edd047e3b0c6a6851b0132145c111815b00120bf40b28ce501f231820b2c5890996083437e87b3029603e46ff8d1c82971624638866307360b3c295814b18cd056e0aa85a301323534770801320463b7428d85170446056c0b2816b003e32ba0b5c58901f239e41c1852b029614c20b2c6971b29056e169815b02c71acc3bd415b81f2174a0abd0231dba08fc6a68c131c4e3b840b2862315da1b341698c8501f2363a0aad02d00a200fc0a9ca2300e9054638d815a829710ac25b4075847e007c6c58099007e052c12f82130f3e2f4c01c80751ad5052e00f8c350132398c6c582230b1232cc296852f1caa3bc470941498a3a146c5224147813e0fca0a2c04308a904fe016829d0c1e01aa03ac0990a2e1fbc6c58d1500ea15a2090c1270fc103b628e85f6819b132445340bf861a4582057c66b1b2501ae71c8d93059a3472016c02d019a3612016c031005a343a02ac6b50ac22602014c02900aa179433680ae80ab0a0401484d50c4a16ec2b6402980d60b9c140803f0052015406880390b421694716862d056616643599015017d01ae014806b02b102fe05981af0a6101ae140803f00aa38b403580ec80ab0b9c01f8281005216842d2809b23722ba402a80b3035e05bc29840559c5a034c10e8317234d00a69058121050200fc6f685ad0b02015405f8029048102fe716890c805338b40144055807e0484821828106b6184c09f80b300aa126c05f825c827f048414085ad0b0200fc716888a8243167c1c28515099e0a0409041399fa63e9c30a4135803e38fa096c4d113f5049e04d809d1201046e268862f1489046631a80e28207093422240f380ce00740794097812e019c000836e812f068404b8001082a14a204bc469012e010c18989ea812f0004081819f08161054208817f023235344ec8a7f14ee29e453d8a8113060de428285071c8630dc04b8e4e823300040cf840b08220c5c08c8e03074211640df86010f260df208cc19f082a104418b870f1cda311c5cd41038816040c0fa839e82070e742058317036606d419c8f9b090503f6644801881e7045c01f856b00420452078c2bd1a19039602e8b0e81c700fc13080ab0a4d03766af8d8d18f236246c186b1180502de36e92190f3d025e0248c8e809b0eec026408b8e9e140a034c1ff11fd019617288e101160c3418b806500d207fc4a94069862e254c11182e505ce03bc04b830d00d1025e0b4830d062e007c4b68a6303fe050c0d282bd016e42ec1708ab30d0e100c17a815f0e8234340f880d90e9501960b480ef05ce088c06e809712da298c0a181a5057a02dc170868705ea1cfc3a086db0dd207c40c281cd01b2019480d4097812e037610381ff12d1025e4a9806982d201a2045c2e511c20b9c540808b040a07fc18b880e811705a418b830d12a601a60a181870dae1cc45348bea803f010c0348097003e27fc04588bb01ba05a41738317140224bc30186a103fe3c0c6e089fd13ee039462440dd8086025c06e8a01140603cc4f080e3061624ba071c0dd012e010c00f89ff14061a7407880e081bb0b9c034401f807e025c034801f0086022c03582e706c2148a05dc22d16e502de15e81a50e6e1ccc374872b0e7a) (ReplayFast.packedGroup 6 0x397a01dc03b1b160b3407e8e3280773594732401583f6179a001c00301160ab400180670a46019c001803b003a01f401f81590086398c00a83170c51009e03388e0802b1e7c88e86ee801f079c2984003804e0054007803b00ce007403e805108fe0b9c18c80030fba40d44d78046800717dc033800280a3019c00e82e7002a00ec033800f23ba126c0868003800603844974015802a1194007802700ce0074173824e808f035431c87dc802b003c0138067003a01f4023803b0936043408580150266007c035895313d603ac0a182fc802b019c00e800f004e0c6424d840300fa011c173803b02160434033801d00f201f400f89530d3227ac567824905fa072c00a402780ce019400e400f801e00ec033801d01fe044c0288027213a0c5c173830b0bee000c3b8835b02f9014607f8067003a01e403e847108060c14700404780ce057c2e4810b05ed00ee033801d007e01942b5401b896212b404c4013803e134c7aa832d002618d404c84eb09da353421b8530802b06848a68caf1c4631e400a82d318c90056095890a8017001c812800b095e011c0038913204a42741e2803b095a005400d800b063e01e4039810d00ce00fc10881ad2046259429887c10116254c2cb80b5102e2a4c54f88eb039e2a72023c1070aad006e1258f61063e011c03c81b8802b001c005810d063e041c06085fd025e00ec10881ad002a065c4b24015800e002c007c10d00e1002e003803b024e077a003c00f000e02d401d81ad01560cea003d131001600ec0d6800724162d52003c00b007606b400780ab2046001c00a801b06ba3ba48129073021212ac1e2912f00a207cc0dc806316f61bb42ff4051a25e0d7405582ab0ab202cc2ff401b802a002c01d81ad001e02ac0339023213e011c1e282db118a12ac00d803f0b4e22a43b040478886028430b4015807606b400780ab0196005407989ea802b003c01d81ad0196482c055801f001606d401f90231dd2409415584ab0ab202cc028400b807606b400780ab00ce002c05a82ec8017482c007803f06d600ec0078f87002a003c01d81ad015600fc02c88a90016032c00f81311cc5002e007803b035a02ac01f9025204612ac0238059115211f4005876080b3408c045867c808f030c00dc06d0165005618b83150fb9003e83983dd078a00ec04d80d1019e0054811800f048201bc0d69025095e0774187805d058e006c02c841f008e0dd476489648137005404e809b0b16031a00ac00f226201bc06e90730136028404f809d002a0fac8118241007606b400383c507ba110c9059025095608848098ae906ea3b243ad86ef01be1d841ad80c50919037601d81de818f18e424540b5881e41ca037c03b00de47540678493013a026c2c59073080628e2037d073012e00ec20183130c6d0146098831c801f41cc91d920b2046186c1ba8ec90cfa26a2005c03b023e031a003c00709ae0cb400786f3000e135c196800f00de002c19e84b300a22e02051c01f0a6101be69385ed0ac9001e77480071a9a007c18e4007887a0f740038d4d00a2007c6b54051829a0562003c00706ba014404540079a9a41cc194832b188e25f4816909d0956003c19f83f500de028c003406f990630346e280fb0b1e188c53f4007800e01bc66b82d318d9001e66a8c5704e6001a051c0a3046a08cc2bd40a3803e39a204cc5250012147a002c5f305fa0014082408985d2007202bc08900121d8a02ac05504460ba400e8d5080ab088c174801f00ae0c2c046809903ea015403a40998446023402b830d06160ea407286550c66007c11182e9003a05ec298861902be0b3c3f3840f091a363a046c3cf05f6039202bc01f0526015c03ac6330a61015e3198223003e0ba402b81d900ba087c072868f03c600741d4829302f60e640f0813d0c320b3c2da807515b60744202827f121604e453b40759b2212f426e8285062e088c00e8ed11ae22db48d388aa80af0a4c00e83190432015c2988e0f066201545878ed101ce19d48dc88b51061015e31387890bca17ac7de4055866222745878aab2029001e07d84c704b2279437f800707e1013e0959212809b00fc4828118808b0b9c022404780521b4400489712285011631a80291bee272c01f80450926088405982530c66186c128840f1416261a022c313007e38b401486330c6a0d6c0228047081e46e42d4857f0b0208740be80b31355011e014803f0c6a186a022d073081e056200cd0030d0100260228009009e011c02b804d003208fc28e80990a2e00fc2c4823b01fa015402182fd04920eec03a83c7011a168c047812d0cb214ac09f408d84920eec02188b5028a1e7c778886101ba03ec0cd4075808e026402a8045009e0bf400c8a9504910156046804d01fa08ec023804f008a0064004823f0a3a0264111858902ce32240ed805500e9023602680fd047601140278047003208fc04c82230b120eac1e380759a42015c00f8d8f1b2633946c18d8d1f56037430f85bf0e9235c43ba80a2808f14740268047011e006403a849b0115011e01f831715d619640228047016a088c2c48f3b1bd5011e02780450032007c6c78ce5077629dc11f801f180608ec6af8047008a013c3258ce5009a03f46c1811d016a131400c8d8f07760c943a486a7011a1dd41e38d8d1e3a16fc1c58d8908460d2a05ac04f009a)) (q (ReplayFast.packedGroup 6 0x97c022800f0446007c025866b0539012e0228035003e00b4007822304be010401d804705923d4c0a084b50c7e3d941448d211ae2016c6c44047844600d412f803b006639246c98d21028204a2018c02d00620a7433584f316d500c60578e488043390c31f9184803b36140198d930986361c78582d10e92360c04985b10591003e010803b00660114018801d008e18d4003800e808f011c00e8031008a008401d803300ee003e16286ed001e2702023c0770a4d007618480348007000c00e40458006094a006c0030019010e00181fc8083000c537403f8006124a01dc00323a900d600180d28063000c0698309000618cc0698035000618cc010849300620bb40018633045a004c20880011d920dc440981368063000c05e402980060dba013ca7f004b009417282e7150623845408189092e009a012c009006600fc17285a90c360c5c019803f003e0b0c18a815f1f72034c00a8c64803700cc2d440198116005a009c62f00ae083c1164007805201142d740058c6a001400380e306dd001631a8009000a193404740058012007c0098277000a006401d8c30803309dc2c485a50012007c00280190036009401f8031007630fa018c01f05a60104066874d0f6637fc61e80311a39010600f8c391a3200c60cf8830803703dc6c74019803e0c4401d8746800b18d400d8041008603a4018803f0b4a007c00c86350036010402182b705f2011c12483110009011e2188530803318d400d80130082010c074801f00620adc17c834f04ee007c01286350036010402180e9003200c614684de804b00940188c028033169400981b706421d24381844b04ee010402182850c6a00245fa801f00360adc546830108a200645368de91ca61a940ea40438012168c22d82968083169400981b70012007c01f8277008222d41328ef32372237c02387490d52010c0698097145d011e13281c5004a0c92021c03f0b4a010445a91b91de6002400985a30c6a0004210841f10fa0fa41f581a707260fd450a83f90836122c7a780b9077a0c0c0ee81c0808300242d2803f0c6a006c13b80e90ade1db42c58a2f028900ee01f8001106100e60018a2e804f0c2c4a9402380060482010c31f010900761b9801c8023007c0ac808b0021007676480108007007453e802105ce26a401384ff0042008c001830900720b9c04486330dd9009e010800300460c2401c801f0a6218c42244021804200ec013800306260c5403380411502176c34e895301c2100c0ff8143234229e2020c01d14f900ee001803b061200e201dc00306260c544b0800306120c5452d80270286019c01d82ed0446000c18982bd034a05a40ff80ef00d22d6c36b80d90e621cec1b182dd05c22eec68684e70096029201dc02700060c4c00e8315061200e452d8a9b12c2008c0a1801f01e100e604080e70e95008e001831300f5008601f8a7e803b000c013831515060c4c4a98309149e11743bb4003800627aa003c2470175000e00380030675001e001825f00aa26a2001c25f003a001c0018116800f0074003805304be00840018114803b097c00e84ff00a209040038111021e027c40580ab05ce008c6208599090a0edc308402384be001c173801d00a213fc12081110156043c04f880b02b2100c2428756803b001c0298067003a09b40868b5e803b0b9c00380530156008c00e8b5e8047019c06480ab000e014c010813305ce010c224801d807e00e2003c067007e014400e88b50042045401180ab05ce0324003840d0073013412381c8800f22d40108133044613fc12082950836010c45a8265009203bc01c806b04d2208c0038e0c8073099445a80431b2644f441181c48047007401f80230a4e123c206402380a2007445a8021022a019c064803f004601fc0468d228047010c03a401d80a2097c01f856b1cb6120400e81ed00ce010433d83170086097c091885920f614c200ec0ab05ce00fc1ab4017803e0046008801d1cca0f1c6c580171a2a18cc16685f7017e38ca00ecd67002f00440cf809101523892008c0170022007473283df07b60eac31980230cfa0162011c011003a39941ef803b1a2900760088d8b003a0f74385401d9b1600742ea801108ee005c61a8d8b004617540cf80391cc219f41f08e2515a2013c36e4039802e30d46c5819f1c8217541d586351c4a04ac568843500be329c08b80391cc6029c0234039866a021a00ec6ff0ea200441d58017186a362c01184cb003a0c94720401d8baa00441ee8476802300746c58477002e30d46c58023003a39940088e610cfa067c01c82cf07c238cc12f812b0cca058405b40398022398400e8e651cba005c61a86ff0ea23ba407a8e40802300747128e5d003a399476e8e41076600e400882230c6a067c176403980721a22008ce411b16348412f80b700221a22023c2731a41007600e8e5d1f4e34541d88046803b005c00e80d7023619f200ec01d1f4e345201ac3150bed007609d805d09b2362c166837b1c65005e00b80b11b16007401a847700bb18cc02cce411b1634541668e330b8e02fc7d18cf11a42097c3cf87d5042500d600b8d15003a39041df8e6523ca265a00ec0171a2a362c8a68460802f00d41ee8e410756067400e80170446362c690805184be000a01ac0351f4e1a247124017833a00d4041819d002e00d40a84047a3ca) (q (ReplayFast.packedGroup 4 0xa2001c04300030034003801100020014004800b000600940198b25034e27ac45a8145052201840074007804a26a4059851900350006000801f04be001c00180250066162401c8013187a30cc5ed8c310a5a00ac0174013803e00cc0128001007230f40038c3300062f6c189895311c216246018729028600dc01e8ee31c1d001e0198ef100060a0c003400f8b1600e2006c0250e11002e01987ee801300cc4a8400796ee000e00f800f0006001c2c4802700ed000e00481e50016000c0f0800d0c66103c535400d80120c5c0068188801f00240f2800f09360062007c31300090026005801f008a00cc00a806b0012008c0078015002600c4120803f04421e3c25584b309f21e2470b4015801e008c0048241003e011401d803f008e00c43b24013808a028a004c01f001e002400180350066004c0db823b008a00b4011822304be010401d803f015a009c0108d931ae233946ca8d5f0a5e00748a8840b08060052010c0130066083437c87750cd6343c725804922a2454c1f580208093083437f86c10df21c0c3548e491c1a343c71e8ddb186214bc02491991e9e07541c08b0902e202540c180da80630a140208035001e012c00f8045005a088c12f8033053a01346b88ce51b06016c6c48f65095a12d4018865905ce17d45cc404d806a) (ReplayFast.packedGroup 0 0x2000c00b40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35093 : (runProg 6 (evenMask 217) (s35093,get4 s35093 0) p35093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h82 h88 h90 h91 h92 h94 h96 h100 h102 h103 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u27 := (R (R (R (R (R Z5608 u36 36) u38 38) u91 91) u100 100) u102 102)
  have u39 := (R (R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102) u103 103)
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u39 (R u15 Z2421 15) 39) 63)
  have good : Claims4 f s35093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4749,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R (R Z5388 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2241,(R Z6749 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z7385,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z188,Z4891,Z188,Z188⟩,⟨(R u94 Z1122 94),(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R Z2400 u102 102),(R Z6910 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3224 u128 128),Z7614,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z375,Z5038,Z375,Z375⟩,⟨(R u94 Z1482 94),Z6068,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2652,Z7065,Z2652,Z2652⟩,Z3496⟩,⟨⟨Z567,Z5191,Z567,Z567⟩,⟨Z2095,Z6416,Z2095,Z2095⟩,⟨(R u127 Z2841 127),(R Z7201 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z969 u81 81) u91 91),Z5452,(R (R Z969 u81 81) u91 91),(R (R Z969 u81 81) u91 91)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6776,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7449,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z227 65),Z4917,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,(R (R Z5788 u36 36) u100 100),Z1186,Z1186⟩,⟨(R u49 Z2511 49),(R Z6946 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7765,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5063 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6144,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2695,Z7097,Z2695,Z2695⟩,Z3546⟩,⟨⟨(R u108 (R u92 Z611 92) 108),(R (R Z5248 u36 36) u100 100),(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R Z2130 u97 97),Z6572,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2888,(R Z7225 u82 82),Z2888,Z2888⟩,Z3771⟩⟩,⟨⟨⟨Z88,Z4798,Z88,Z88⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5480 u38 38) u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2342,Z6815,Z2342,Z2342⟩,⟨(R u63 Z3139 63),(R Z7524 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z275,Z4949,Z275,Z275⟩,⟨(R u26 Z1242 26),(R (R Z5812 u38 38) u102 102),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u49 Z2545 49),Z7000,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,Z7852,Z3357,Z3357⟩⟩,⟨⟨(R u26 Z469 26),Z5095,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1871,(R Z6224 u82 82),Z1871,Z1871⟩,⟨(R u113 Z2739 113),Z7150,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3595⟩,⟨⟨Z669,(R (R Z5282 u38 38) u102 102),Z669,Z669⟩,⟨(R Z2157 u44 44),Z6660,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2940 113),(R Z7277 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1077,(R (R Z5677 u38 38) u102 102),Z1077,Z1077⟩,⟨(R Z2370 u38 38),(R Z6884 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3191,(R Z7549 u88 88),Z3191,Z3191⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R (R (R Z5012 u36 36) u38 38) u100 100) u102 102),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u31 31),(R Z5976 u88 88),(R (R (R u27 Z1364 27) u28 28) u31 31),(R (R (R u27 Z1364 27) u28 28) u31 31)⟩,⟨(R u49 Z2596 49),(R Z7037 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3445⟩,⟨⟨(R Z509 u90 90),(R (R Z5156 u36 36) u100 100),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u39 Z2039 39),Z6312,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2792,(R Z7175 u82 82),Z2792,Z2792⟩,Z3666⟩,⟨⟨(R u94 Z714 94),(R (R Z5354 u38 38) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2179,Z6727,Z2179,Z2179⟩,⟨(R u26 Z2984 26),(R Z7313 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4753,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z5402,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2274 108),(R Z6756 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3049 127),Z7396,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z192 u100 100),Z4899,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1135,(R (R Z5772 u36 36) u100 100),Z1135,Z1135⟩,⟨Z2454,(R Z6915 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3238 63),Z7627,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z383,Z5046,Z383,Z383⟩,⟨(R u96 (R u94 Z1528 94) 96),Z6088,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R Z2668 u36 36),Z7080,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3505⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z5198 u36 36) u100 100),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z2107 u33 33),Z6436,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2859,(R (R Z7207 u82 82) u88 88),Z2859,Z2859⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4781,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R (R Z5467 u36 36) u100 100),Z974,Z974⟩,⟨Z2302,Z6790,Z2302,Z2302⟩,⟨(R u108 Z3105 108),Z7472,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z239 65),Z4921,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1194,(R (R Z5799 u38 38) u102 102),Z1194,Z1194⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6955 u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3318,Z7775,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z437 65),Z5071,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6164,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R Z2699 u100 100),Z7104,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3563⟩,⟨⟨(R u15 Z630 15),(R (R (R (R Z5268 u36 36) u38 38) u100 100) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z2135 u97 97),Z6596,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z7253 u82 82),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4809,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1046 u17 17),Z5505,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2347,Z6854,Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R Z7529 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z285,(R (R Z4957 u38 38) u102 102),Z285,Z285⟩,⟨(R (R (R Z1285 u81 81) u90 90) u91 91),(R (R Z5816 u38 38) u102 102),(R (R (R Z1285 u81 81) u90 90) u91 91),(R (R (R Z1285 u81 81) u90 90) u91 91)⟩,⟨(R u49 Z2549 49),Z7008,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3375⟩,⟨⟨(R u26 Z475 26),Z5100,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u103 103),(R Z6240 u88 88),(R (R (R Z1918 u97 97) u102 102) u103 103),(R (R (R Z1918 u97 97) u102 102) u103 103)⟩,⟨Z2750,Z7156,Z2750,Z2750⟩,Z3632⟩,⟨⟨Z686,Z5295,Z686,Z686⟩,⟨(R u108 Z2166 108),Z6692,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2952 113),(R Z7282 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3859⟩⟩,⟨⟨⟨Z158,(R (R Z4865 u36 36) u100 100),Z158,Z158⟩,⟨Z1083,Z5695,Z1083,Z1083⟩,⟨Z2378,Z6891,Z2378,Z2378⟩,⟨(R Z3201 u30 30),(R Z7554 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5017 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z6000,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R u49 Z2610 49),(R Z7044 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3456⟩,⟨⟨(R u27 (R u15 Z518 15) 27),(R (R Z5161 u38 38) u102 102),(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,⟨Z2076,Z6344,Z2076,Z2076⟩,⟨(R Z2802 u102 102),(R Z7184 u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3684⟩,⟨⟨(R u15 Z726 15),Z5361,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2187,(R Z6731 u82 82),Z2187,Z2187⟩,⟨Z2997,(R Z7319 u88 88),Z2997,Z2997⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z922 27),Z5412,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u108 Z2281 108),(R Z6761 u82 82),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3068 u91 91),(R Z7403 u88 88),(R Z3068 u91 91),(R Z3068 u91 91)⟩⟩,⟨⟨(R u1 Z201 1),Z4903,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,(R (R Z5779 u36 36) u100 100),Z1171,Z1171⟩,⟨(R (R Z2476 u44 44) u47 47),Z6930,(R (R Z2476 u44 44) u47 47),(R (R Z2476 u44 44) u47 47)⟩,⟨(R u127 Z3255 127),Z7632,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z401 u80 80),Z5052,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u94 Z1536 94),(R Z6104 u82 82),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2672 u36 36),(R Z7086 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3524⟩,⟨⟨(R u92 Z594 92),Z5204,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z2112,Z6536,Z2112,Z2112⟩,⟨Z2872,(R (R Z7212 u82 82) u88 88),Z2872,Z2872⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4789 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R (R Z5471 u36 36) u100 100),Z982,Z982⟩,⟨Z2314,(R Z6796 u88 88),Z2314,Z2314⟩,⟨(R u92 Z3112 92),(R Z7491 u88 88),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z250,Z4933,Z250,Z250⟩,⟨(R Z1203 u32 32),(R (R Z5803 u38 38) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u113 Z2530 113),Z6964,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,Z7814,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z447 65),Z5081,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6180 u82 82) u88 88),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2712 49),Z7133,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3572⟩,⟨⟨(R u79 Z646 79),(R (R Z5273 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2143,Z6616,Z2143,Z2143⟩,⟨Z2912,(R Z7263 u82 82),Z2912,Z2912⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4839 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,(R (R Z5665 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2352,Z6867,Z2352,Z2352⟩,⟨(R u127 Z3164 127),(R Z7537 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4965,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 Z1298 26),Z5851,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2569 113),Z7020,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3395⟩,⟨⟨Z486,Z5135,Z486,Z486⟩,⟨(R u39 Z1978 39),Z6264,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2775,Z7167,Z2775,Z2775⟩,Z3639⟩,⟨⟨(R Z695 u30 30),Z5308,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2170,Z6708,Z2170,Z2170⟩,⟨(R u113 Z2958 113),(R Z7290 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3864⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4870 u38 38) u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1092,Z5704,Z1092,Z1092⟩,⟨Z2387,Z6899,Z2387,Z2387⟩,⟨(R u94 Z3210 94),(R Z7562 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z354,(R (R Z5022 u38 38) u102 102),Z354,Z354⟩,⟨(R (R Z1468 u30 30) u31 31),Z6028,(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R u113 Z2624 113),(R Z7049 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3463⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z5175,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z6372 u88 88),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2806,(R (R Z7188 u82 82) u88 88),Z2806,Z2806⟩,Z3691⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z5379 u36 36) u100 100),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6735,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3008,Z7356,Z3008,Z3008⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u81 81) u91 91),Z5417,(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6766,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z3092 u44 44),(R Z7409 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4911 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5784 u36 36) u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2491 108),Z6939,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7755,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z406,Z5056,Z406,Z406⟩,⟨(R u94 (R Z1551 u90 90) 94),Z6120,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2684,(R Z7091 u88 88),Z2684,Z2684⟩,Z3530⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R (R Z5212 u36 36) u100 100),(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨Z2121,Z6556,Z2121,Z2121⟩,⟨Z2880,(R Z7218 u82 82),Z2880,Z2880⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1004 92),(R (R Z5476 u38 38) u102 102),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2329,(R Z6802 u88 88),Z2329,Z2329⟩,⟨(R u63 Z3126 63),(R Z7499 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4942 u36 36) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1208 u32 32),(R (R Z5808 u38 38) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2541,Z6994,Z2541,Z2541⟩,⟨Z3328,Z7829,Z3328,Z3328⟩⟩,⟨⟨Z455,Z5087,Z455,Z455⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R Z6204 u82 82),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2731 113),Z7143,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3579⟩,⟨⟨(R u79 Z657 79),(R (R Z5278 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2153,Z6632,Z2153,Z2153⟩,⟨(R u49 Z2927 49),(R Z7271 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4845,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1072 u81 81),(R (R Z5670 u36 36) u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2360,Z6873,Z2360,Z2360⟩,⟨Z3177,(R Z7544 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z300,Z4998,Z300,Z300⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),Z5956,(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u113 Z2575 113),Z7033,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3433⟩,⟨⟨Z503,(R (R Z5152 u36 36) u100 100),Z503,Z503⟩,⟨(R (R u39 Z2002 39) u47 47),Z6284,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R Z2779 u38 38),Z7171,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3649⟩,⟨⟨(R u94 Z703 94),(R (R Z5317 u36 36) u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u108 Z2175 108),Z6716,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2977,Z7304,Z2977,Z2977⟩,Z3874⟩⟩,⟨⟨⟨Z173,(R (R Z4874 u38 38) u102 102),Z173,Z173⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2396 u102 102),(R (R Z6903 u82 82) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3220,(R Z7566 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z365,(R (R Z5026 u38 38) u102 102),Z365,Z365⟩,⟨(R u94 Z1478 94),Z6044,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2635 113),(R Z7054 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3488⟩,⟨⟨(R u79 Z551 79),Z5184,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2084,(R Z6392 u88 88),Z2084,Z2084⟩,⟨(R u63 Z2821 63),(R Z7195 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3703⟩,⟨⟨(R u79 Z751 79),(R (R Z5384 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 Z2219 108),Z6745,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3015 u90 90),Z7363,(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4750,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R (R Z5389 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 Z2269 108),(R (R Z6750 u82 82) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 (R u27 Z3025 27) 63),Z7387,(R u63 (R u27 Z3025 27) 63),(R u63 (R u27 Z3025 27) 63)⟩⟩,⟨⟨(R Z189 u100 100),Z4892,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6911 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),Z7616,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z377,Z5040,Z377,Z377⟩,⟨(R u94 Z1483 94),Z6072,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2656,Z7067,Z2656,Z2656⟩,Z3498⟩,⟨⟨Z576,Z5192,Z576,Z576⟩,⟨Z2096,Z6420,Z2096,Z2096⟩,⟨(R u127 Z2847 127),(R (R Z7202 u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4772,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z970,Z5453,Z970,Z970⟩,⟨Z2295,Z6777,Z2295,Z2295⟩,⟨(R (R Z3097 u28 28) u44 44),Z7452,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z232 65),Z4918,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1188,(R (R Z5796 u38 38) u102 102),Z1188,Z1188⟩,⟨(R u49 Z2514 49),(R Z6949 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z7766,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5064 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6148,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R Z2696 u100 100),Z7098,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3547⟩,⟨⟨Z618,(R (R Z5249 u38 38) u102 102),Z618,Z618⟩,⟨(R Z2131 u97 97),Z6576,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2891,(R Z7226 u82 82),Z2891,Z2891⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4801,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,Z5493,Z1023,Z1023⟩,⟨Z2343,Z6817,Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z7525 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z276,Z4950,Z276,Z276⟩,⟨Z1280,(R (R Z5813 u38 38) u102 102),Z1280,Z1280⟩,⟨(R u49 Z2546 49),Z7002,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3359⟩,⟨⟨(R u26 Z471 26),Z5096,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u39 Z1885 39),(R Z6228 u82 82),(R u39 Z1885 39),(R u39 Z1885 39)⟩,⟨(R u113 Z2743 113),Z7151,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3596⟩,⟨⟨Z671,(R (R Z5283 u38 38) u102 102),Z671,Z671⟩,⟨(R u108 Z2163 108),Z6664,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2943 113),(R Z7279 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3847⟩⟩,⟨⟨⟨Z139,(R (R Z4861 u36 36) u100 100),Z139,Z139⟩,⟨Z1079,(R (R Z5678 u38 38) u102 102),Z1079,Z1079⟩,⟨(R Z2373 u38 38),Z6886,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3194,(R Z7550 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5014 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u31 31),Z5980,(R (R (R u27 Z1366 27) u28 28) u31 31),(R (R (R u27 Z1366 27) u28 28) u31 31)⟩,⟨(R u49 Z2597 49),(R Z7038 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3451⟩,⟨⟨(R Z510 u90 90),(R (R Z5158 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u39 Z2040 39),Z6316,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2794,(R Z7178 u82 82),Z2794,Z2794⟩,Z3668⟩,⟨⟨(R u94 Z716 94),Z5356,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2180,Z6728,Z2180,Z2180⟩,⟨Z2986,(R Z7316 u88 88),Z2986,Z2986⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z875 26),Z5405,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u108 Z2275 108),(R Z6757 u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3050 127),(R Z7398 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z193 u100 100),Z4900,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1153 u31 31),(R (R Z5773 u36 36) u100 100),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2468,(R Z6916 u82 82),Z2468,Z2468⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),Z7629,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨Z386,Z5047,Z386,Z386⟩,⟨(R u96 (R u94 Z1529 94) 96),Z6092,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2669,Z7081,Z2669,Z2669⟩,Z3506⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5199 u38 38) u102 102),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z2108 u33 33),Z6440,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2860,(R (R Z7208 u82 82) u88 88),Z2860,Z2860⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R (R Z5468 u36 36) u100 100),Z976,Z976⟩,⟨Z2303,Z6791,Z2303,Z2303⟩,⟨(R u92 Z3106 92),Z7486,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z244,Z4922,Z244,Z244⟩,⟨Z1195,(R (R Z5800 u38 38) u102 102),Z1195,Z1195⟩,⟨(R u113 Z2525 113),(R Z6956 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,Z7779,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z440 65),Z5072,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6168,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨Z2700,Z7105,Z2700,Z2700⟩,Z3564⟩,⟨⟨(R u15 Z634 15),(R (R Z5270 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2136,Z6600,Z2136,Z2136⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z7254 u82 82),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1048 u17 17),Z5506,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2348,Z6862,Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z7530 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z287,Z4962,Z287,Z287⟩,⟨(R (R Z1286 u81 81) u90 90),Z5843,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u49 Z2550 49),Z7015,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3378⟩,⟨⟨(R u26 Z476 26),Z5101,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R (R Z1919 u97 97) u102 102) u103 103),Z6244,(R (R (R Z1919 u97 97) u102 102) u103 103),(R (R (R Z1919 u97 97) u102 102) u103 103)⟩,⟨Z2753,Z7157,Z2753,Z2753⟩,Z3633⟩,⟨⟨Z689,Z5297,Z689,Z689⟩,⟨Z2167,Z6696,Z2167,Z2167⟩,⟨(R u113 Z2953 113),(R Z7287 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3860⟩⟩,⟨⟨⟨Z162,(R (R Z4866 u36 36) u100 100),Z162,Z162⟩,⟨Z1086,Z5698,Z1086,Z1086⟩,⟨Z2380,Z6892,Z2380,Z2380⟩,⟨(R Z3203 u30 30),(R Z7555 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5018 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 Z1440 92),Z6008,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u113 Z2621 113),(R Z7045 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3458⟩,⟨⟨(R u15 Z519 15),(R (R Z5162 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z6352 u88 88),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R Z2803 u102 102),(R Z7185 u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3686⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z5373 u36 36) u38 38) u100 100) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2189,Z6732,Z2189,Z2189⟩,⟨Z3002,Z7328,Z3002,Z3002⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u17 17),Z5414,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u108 Z2284 108),(R Z6762 u82 82),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3071,(R Z7404 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z206 1),Z4905,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1174,(R (R Z5780 u36 36) u100 100),Z1174,Z1174⟩,⟨(R (R Z2477 u44 44) u47 47),(R Z6932 u88 88),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨(R u127 Z3257 127),Z7744,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5053,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z6108,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R Z2673 u36 36),(R Z7087 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3525⟩,⟨⟨(R u108 Z595 108),Z5205,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z2113,Z6540,Z2113,Z2113⟩,⟨Z2875,(R (R Z7213 u82 82) u88 88),Z2875,Z2875⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4790 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,(R (R Z5472 u36 36) u100 100),Z983,Z983⟩,⟨Z2326,(R Z6798 u88 88),Z2326,Z2326⟩,⟨(R u108 (R u92 Z3113 92) 108),(R Z7494 u88 88),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨Z261,Z4934,Z261,Z261⟩,⟨(R Z1204 u32 32),(R (R Z5805 u38 38) u102 102),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u113 Z2531 113),Z6967,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z7816,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),Z5083,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1765,(R Z6184 u82 82),Z1765,Z1765⟩,⟨(R u49 Z2717 49),Z7134,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3574⟩,⟨⟨(R u79 Z647 79),(R (R Z5274 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2144,Z6620,Z2144,Z2144⟩,⟨(R u49 Z2920 49),(R Z7264 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4840 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1064,(R (R Z5667 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2354,Z6868,Z2354,Z2354⟩,⟨(R u127 Z3165 127),(R Z7538 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4992 u36 36) u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u26 Z1308 26),Z5869,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2570 113),Z7021,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3399⟩,⟨⟨Z492,(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),Z492,Z492⟩,⟨(R u39 Z1980 39),Z6268,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R Z2776 u38 38),Z7168,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3641⟩,⟨⟨(R Z696 u30 30),Z5309,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2172,Z6712,Z2172,Z2172⟩,⟨Z2961,(R Z7291 u82 82),Z2961,Z2961⟩,Z3866⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4871 u38 38) u102 102),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1095,Z5705,Z1095,Z1095⟩,⟨Z2390,Z6900,Z2390,Z2390⟩,⟨Z3211,(R Z7563 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z356,(R (R Z5023 u38 38) u102 102),Z356,Z356⟩,⟨(R (R Z1469 u30 30) u31 31),Z6032,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u113 Z2632 113),(R Z7050 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3464⟩,⟨⟨(R u79 Z539 79),Z5176,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z6376 u88 88),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u63 (R u39 Z2814 39) 63),(R Z7189 u82 82),(R u63 (R u39 Z2814 39) 63),(R u63 (R u39 Z2814 39) 63)⟩,Z3694⟩,⟨⟨(R u79 Z747 79),(R (R Z5380 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6740,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3012,Z7358,Z3012,Z3012⟩,Z4739⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4766,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z965 u81 81) u91 91),(R (R Z5444 u36 36) u100 100),(R (R Z965 u81 81) u91 91),(R (R Z965 u81 81) u91 91)⟩,⟨(R u108 Z2291 108),Z6769,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3093 u28 28),(R Z7410 u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4912 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5785 u36 36) u100 100),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6943,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨(R u63 Z3265 63),Z7756,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z411 1),Z5057,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1712,Z6132,Z1712,Z1712⟩,⟨Z2686,(R Z7092 u88 88),Z2686,Z2686⟩,Z3536⟩,⟨⟨(R u92 Z605 92),(R (R Z5213 u38 38) u102 102),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z2122,Z6560,Z2122,Z2122⟩,⟨Z2883,(R Z7219 u82 82),Z2883,Z2883⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4795,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1005 92),(R (R Z5477 u38 38) u102 102),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2331,(R Z6803 u88 88),Z2331,Z2331⟩,⟨(R u63 Z3127 63),(R Z7500 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4943 u38 38) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1235,(R (R Z5809 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u49 Z2542 49),Z6995,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,Z7839,Z3351,Z3351⟩⟩,⟨⟨Z459,Z5090,Z459,Z459⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R Z6208 u82 82),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2732 113),Z7144,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3589⟩,⟨⟨(R u79 Z658 79),(R (R Z5279 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2154,Z6640,Z2154,Z2154⟩,⟨(R u49 Z2929 49),(R Z7274 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4846,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1074 u81 81),(R (R Z5671 u36 36) u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2361,Z6880,Z2361,Z2361⟩,⟨Z3183,(R Z7545 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z308 15),Z4999,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),Z5960,(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R Z2593 u82 82),Z7034,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3434⟩,⟨⟨(R Z506 u90 90),(R (R Z5153 u36 36) u100 100),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6288,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2781,Z7172,Z2781,Z2781⟩,Z3651⟩,⟨⟨Z704,(R (R Z5318 u38 38) u102 102),Z704,Z704⟩,⟨(R u108 Z2176 108),(R Z6717 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u26 Z2978 26),(R Z7310 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3875⟩⟩,⟨⟨⟨Z178,(R (R Z4875 u38 38) u102 102),Z178,Z178⟩,⟨(R u94 Z1110 94),(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2397,(R Z6904 u82 82),Z2397,Z2397⟩,⟨(R u94 Z3221 94),Z7596,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z366,(R (R Z5027 u38 38) u102 102),Z366,Z366⟩,⟨(R u94 Z1479 94),(R Z6048 u88 88),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2636 113),Z7055,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3489⟩,⟨⟨(R u79 Z556 79),Z5187,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2086,(R Z6396 u88 88),Z2086,Z2086⟩,⟨(R u63 (R u39 Z2826 39) 63),(R Z7198 u82 82),(R u63 (R u39 Z2826 39) 63),(R u63 (R u39 Z2826 39) 63)⟩,Z3704⟩,⟨⟨(R u79 Z755 79),(R (R Z5385 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 Z2223 108),Z6746,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3016 u90 90),Z7374,(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4751,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z5400,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z2271 108),(R Z6751 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 (R u27 Z3037 27) 63),Z7392,(R u63 (R u27 Z3037 27) 63),(R u63 (R u27 Z3037 27) 63)⟩⟩,⟨⟨(R Z190 u100 100),Z4897,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1129,(R (R Z5770 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6913 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),Z7617,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z378,Z5041,Z378,Z378⟩,⟨Z1493,Z6076,Z1493,Z1493⟩,⟨Z2658,(R Z7068 u88 88),Z2658,Z2658⟩,Z3500⟩,⟨⟨(R Z586 u28 28),Z5193,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z2102,Z6424,Z2102,Z2102⟩,⟨(R u127 Z2850 127),(R (R Z7205 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4774 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),Z971,Z971⟩,⟨Z2300,Z6778,Z2300,Z2300⟩,⟨(R u108 Z3100 108),Z7459,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z237 65),Z4919,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1189,(R (R Z5797 u38 38) u102 102),Z1189,Z1189⟩,⟨(R u49 Z2515 49),(R Z6951 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),Z7767,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z426 1),Z5066,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6156,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2697 u100 100),Z7100,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3550⟩,⟨⟨(R u15 Z621 15),Z5254,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2133 u97 97),Z6580,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2897,(R Z7250 u82 82),Z2897,Z2897⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4803 u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,Z5502,Z1025,Z1025⟩,⟨Z2344,Z6841,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z7527 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z281,Z4954,Z281,Z281⟩,⟨(R (R (R Z1282 u81 81) u90 90) u91 91),(R (R Z5814 u38 38) u102 102),(R (R (R Z1282 u81 81) u90 90) u91 91),(R (R (R Z1282 u81 81) u90 90) u91 91)⟩,⟨(R u49 Z2547 49),Z7006,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3372⟩,⟨⟨Z472,Z5098,Z472,Z472⟩,⟨(R u39 Z1887 39),(R Z6232 u82 82),(R u39 Z1887 39),(R u39 Z1887 39)⟩,⟨(R u113 Z2744 113),Z7154,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3613⟩,⟨⟨Z680,(R (R Z5284 u38 38) u102 102),Z680,Z680⟩,⟨(R u108 Z2164 108),Z6668,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2946 113),(R Z7280 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩⟩,⟨⟨⟨Z141,(R (R Z4863 u36 36) u100 100),Z141,Z141⟩,⟨Z1080,(R (R Z5679 u38 38) u102 102),Z1080,Z1080⟩,⟨Z2375,(R Z6887 u88 88),Z2375,Z2375⟩,⟨(R Z3199 u30 30),(R Z7551 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5015 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u96 (R u92 Z1437 92) 96),Z5992,(R u96 (R u92 Z1437 92) 96),(R u96 (R u92 Z1437 92) 96)⟩,⟨(R u49 Z2598 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3452⟩,⟨⟨(R Z511 u90 90),(R (R Z5159 u38 38) u102 102),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z2050,Z6336,Z2050,Z2050⟩,⟨(R Z2800 u102 102),(R Z7180 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3670⟩,⟨⟨(R u94 Z717 94),Z5359,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2181,Z6729,Z2181,Z2181⟩,⟨Z2992,(R Z7317 u88 88),Z2992,Z2992⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4758 u36 36) u100 100),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z887 u17 17),Z5408,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R u108 Z2278 108),(R Z6758 u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3056 127),(R Z7401 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z194,Z4901,Z194,Z194⟩,⟨Z1167,(R (R Z5774 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2469,Z6925,Z2469,Z2469⟩,⟨(R u127 Z3253 127),Z7630,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z392,Z5050,Z392,Z392⟩,⟨(R u96 (R u94 Z1530 94) 96),Z6096,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R Z2670 u36 36),(R Z7082 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3517⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5202,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z2109 u33 33),Z6444,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2865,(R (R Z7209 u82 82) u88 88),Z2865,Z2865⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4784,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z977,(R (R Z5469 u36 36) u100 100),Z977,Z977⟩,⟨Z2304,Z6792,Z2304,Z2304⟩,⟨(R u108 (R u92 Z3107 92) 108),Z7487,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z247,(R (R Z4927 u36 36) u100 100),Z247,Z247⟩,⟨Z1198,(R (R Z5801 u38 38) u102 102),Z1198,Z1198⟩,⟨(R u113 Z2526 113),(R Z6957 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,Z7794,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5078 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6172 u82 82),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2706 49),Z7106,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3566⟩,⟨⟨Z643,(R (R Z5271 u36 36) u100 100),Z643,Z643⟩,⟨Z2141,Z6604,Z2141,Z2141⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z7255 u82 82),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4811,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1051,Z5507,Z1051,Z1051⟩,⟨Z2349,Z6865,Z2349,Z2349⟩,⟨(R u127 Z3162 127),(R Z7532 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z294,Z4963,Z294,Z294⟩,⟨(R u26 Z1296 26),Z5846,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2551 49),Z7016,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3380⟩,⟨⟨(R u26 Z478 26),(R (R Z5128 u36 36) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),Z6256,(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨Z2768,Z7159,Z2768,Z2768⟩,Z3635⟩,⟨⟨(R Z692 u30 30),Z5304,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2168,Z6700,Z2168,Z2168⟩,⟨(R u113 Z2955 113),(R Z7288 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4867 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1088,Z5700,Z1088,Z1088⟩,⟨Z2381,Z6895,Z2381,Z2381⟩,⟨Z3208,(R Z7556 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z5019 u36 36) u100 100),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u92 (R (R Z1444 u90 90) u91 91) 92),Z6016,(R u92 (R (R Z1444 u90 90) u91 91) 92),(R u92 (R (R Z1444 u90 90) u91 91) 92)⟩,⟨(R u113 Z2622 113),(R Z7046 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3460⟩,⟨⟨(R u27 (R u15 Z524 15) 27),(R (R Z5163 u38 38) u102 102),(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z6364 u88 88),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R Z2804 u102 102),(R Z7186 u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3688⟩,⟨⟨(R u15 Z728 15),(R (R Z5375 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2203,Z6733,Z2203,Z2203⟩,⟨Z3003,Z7329,Z3003,Z3003⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z949,Z5415,Z949,Z949⟩,⟨(R u108 Z2287 108),(R Z6763 u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3073,(R Z7407 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z211 1),Z4906,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5782 u36 36) u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2478 u47 47),Z6936,(R Z2478 u47 47),(R Z2478 u47 47)⟩,⟨(R u127 Z3258 127),Z7747,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5054,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z6112,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2678,(R Z7088 u88 88),Z2678,Z2678⟩,Z3527⟩,⟨⟨(R u92 Z599 92),Z5206,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z2115,Z6544,Z2115,Z2115⟩,⟨Z2877,(R (R Z7214 u82 82) u88 88),Z2877,Z2877⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4792,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R (R Z5474 u38 38) u102 102),Z986,Z986⟩,⟨Z2327,(R Z6799 u88 88),Z2327,Z2327⟩,⟨(R u108 (R u92 Z3117 92) 108),(R Z7497 u88 88),(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨Z268,Z4935,Z268,Z268⟩,⟨(R Z1206 u32 32),(R (R Z5806 u38 38) u102 102),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u113 Z2534 113),Z6969,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z7817,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),Z5085,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u39 Z1783 39),(R Z6196 u82 82),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2719 49),Z7136,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3575⟩,⟨⟨(R u79 Z648 79),(R (R Z5275 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2145,Z6624,Z2145,Z2145⟩,⟨(R u49 Z2921 49),(R Z7269 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4842,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1070 u81 81),(R (R Z5668 u36 36) u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2355,Z6870,Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R Z7539 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4993 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5870,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u113 Z2572 113),Z7024,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3420⟩,⟨⟨Z496,(R (R Z5150 u36 36) u100 100),Z496,Z496⟩,⟨(R u39 Z1989 39),Z6272,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2777 u38 38),Z7169,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3642⟩,⟨⟨(R Z697 u30 30),Z5310,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u108 Z2173 108),Z6713,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2965,(R Z7292 u82 82),Z2965,Z2965⟩,Z3868⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4872 u38 38) u102 102),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1097 u30 30),Z5706,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2393,(R Z6901 u82 82),Z2393,Z2393⟩,⟨(R u94 Z3212 94),(R Z7564 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z359,(R (R Z5024 u38 38) u102 102),Z359,Z359⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z6036 u82 82),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2633 113),(R Z7051 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3465⟩,⟨⟨(R u79 Z543 79),Z5177,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6380 u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u63 Z2815 63),(R Z7192 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩,⟨⟨(R u79 Z748 79),(R (R Z5381 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 Z2217 108),Z6741,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3013 u90 90),Z7359,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4741 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4767,Z35,Z35⟩,⟨(R Z966 u81 81),(R (R Z5445 u38 38) u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6772,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z7421,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z225 65),Z4914,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1183,(R (R Z5786 u36 36) u100 100),Z1183,Z1183⟩,⟨(R u49 Z2509 49),Z6944,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z7758,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z414 1),Z5058,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6136,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2691,(R Z7093 u88 88),Z2691,Z2691⟩,Z3543⟩,⟨⟨(R u108 Z606 108),Z5218,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z2125,Z6564,Z2125,Z2125⟩,⟨Z2884,(R Z7220 u82 82),Z2884,Z2884⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4796,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1006,(R (R Z5478 u38 38) u102 102),Z1006,Z1006⟩,⟨Z2338,(R Z6804 u88 88),Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R Z7522 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z272 u38 38),Z4947,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 (R u26 Z1236 26) 27),(R (R Z5810 u38 38) u102 102),(R u27 (R u26 Z1236 26) 27),(R u27 (R u26 Z1236 26) 27)⟩,⟨(R u49 Z2543 49),Z6997,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z7841,Z3352,Z3352⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z5092 u36 36) u100 100),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z6212 u82 82),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2733 113),Z7145,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3591⟩,⟨⟨(R u79 Z659 79),(R (R Z5280 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2155,Z6648,Z2155,Z2155⟩,⟨(R u49 Z2930 49),(R Z7275 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1075 u81 81),(R (R Z5675 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2364,Z6882,Z2364,Z2364⟩,⟨Z3185,(R Z7546 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z5000,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R (R (R u27 Z1362 27) u28 28) u31 31),(R Z5964 u82 82),(R (R (R u27 Z1362 27) u28 28) u31 31),(R (R (R u27 Z1362 27) u28 28) u31 31)⟩,⟨Z2594,Z7035,Z2594,Z2594⟩,Z3436⟩,⟨⟨Z507,(R (R Z5154 u36 36) u100 100),Z507,Z507⟩,⟨Z2030,Z6292,Z2030,Z2030⟩,⟨Z2783,(R Z7173 u82 82),Z2783,Z2783⟩,Z3661⟩,⟨⟨(R u94 Z705 94),Z5324,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u108 Z2177 108),Z6721,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u26 Z2980 26),(R Z7311 u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3876⟩⟩,⟨⟨⟨Z179,Z4887,Z179,Z179⟩,⟨(R u94 Z1111 94),(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R Z2398 u102 102),(R Z6907 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u94 Z3222 94),Z7604,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z369,(R (R Z5028 u38 38) u102 102),Z369,Z369⟩,⟨(R u94 Z1480 94),Z6052,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2645,Z7058,Z2645,Z2645⟩,Z3491⟩,⟨⟨(R Z562 u91 91),Z5189,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z2089,(R Z6400 u88 88),Z2089,Z2089⟩,⟨(R u127 Z2834 127),(R Z7199 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3706⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z5386 u38 38) u102 102),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u108 Z2224 108),Z6747,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3017 u90 90),Z7380,(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z4747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4752,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z5401,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z2272 108),(R Z6754 u82 82),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3045 127),Z7395,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z191 u100 100),Z4898,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1130,(R (R Z5771 u36 36) u100 100),Z1130,Z1130⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6914 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),Z7622,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z380,Z5045,Z380,Z380⟩,⟨(R Z1499 u95 95),Z6080,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2665,Z7069,Z2665,Z2665⟩,Z3501⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5196,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z2104 u33 33),Z6428,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2855 u103 103),(R (R Z7206 u82 82) u88 88),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4775 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R (R Z5466 u36 36) u100 100),Z973,Z973⟩,⟨Z2301,(R Z6779 u88 88),Z2301,Z2301⟩,⟨(R u92 Z3101 92),Z7471,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u65 Z238 65),Z4920,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1192,(R (R Z5798 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u49 Z2518 49),(R Z6952 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,Z7768,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z434 65),Z5070,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1758,Z6160,Z1758,Z1758⟩,⟨(R Z2698 u100 100),Z7101,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3551⟩,⟨⟨(R u15 Z622 15),Z5255,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2134 u97 97),Z6588,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z2906 u128 128),(R Z7251 u82 82),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4804 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1039,Z5503,Z1039,Z1039⟩,⟨Z2345,Z6847,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z7528 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z284,(R (R Z4956 u36 36) u100 100),Z284,Z284⟩,⟨(R (R (R Z1283 u81 81) u90 90) u91 91),(R (R Z5815 u38 38) u102 102),(R (R (R Z1283 u81 81) u90 90) u91 91),(R (R (R Z1283 u81 81) u90 90) u91 91)⟩,⟨(R u49 Z2548 49),Z7007,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3373⟩,⟨⟨(R u26 Z473 26),Z5099,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6236,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2745 113),Z7155,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3620⟩,⟨⟨Z684,Z5294,Z684,Z684⟩,⟨(R u108 Z2165 108),Z6672,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2947 113),(R Z7281 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩⟩,⟨⟨⟨Z146,(R (R Z4864 u36 36) u100 100),Z146,Z146⟩,⟨Z1082,Z5690,Z1082,Z1082⟩,⟨Z2377,Z6888,Z2377,Z2377⟩,⟨(R Z3200 u30 30),(R Z7553 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5016 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5996,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u49 Z2609 49),(R Z7043 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3454⟩,⟨⟨Z512,(R (R Z5160 u38 38) u102 102),Z512,Z512⟩,⟨(R (R Z2056 u36 36) u38 38),Z6340,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2801,(R Z7181 u82 82),Z2801,Z2801⟩,Z3680⟩,⟨⟨(R Z719 u80 80),Z5360,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2182,Z6730,Z2182,Z2182⟩,⟨Z2994,(R Z7318 u88 88),Z2994,Z2994⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4759 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5411,Z917,Z917⟩,⟨(R u108 Z2280 108),(R Z6760 u82 82),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3061 127),(R Z7402 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4902,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,(R (R Z5776 u36 36) u100 100),Z1168,Z1168⟩,⟨(R (R Z2475 u44 44) u47 47),Z6929,(R (R Z2475 u44 44) u47 47),(R (R Z2475 u44 44) u47 47)⟩,⟨(R u127 Z3254 127),Z7631,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5051,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u94 Z1534 94),Z6100,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2671 u36 36),(R Z7085 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3519⟩,⟨⟨Z593,Z5203,Z593,Z593⟩,⟨Z2110,Z6448,Z2110,Z2110⟩,⟨Z2871,(R (R Z7211 u82 82) u88 88),Z2871,Z2871⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4787,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R (R Z5470 u36 36) u100 100),Z980,Z980⟩,⟨Z2312,(R Z6793 u88 88),Z2312,Z2312⟩,⟨(R u108 Z3111 108),Z7488,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z249,(R (R Z4928 u38 38) u102 102),Z249,Z249⟩,⟨Z1201,(R (R Z5802 u38 38) u102 102),Z1201,Z1201⟩,⟨(R u113 Z2527 113),(R Z6958 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,Z7796,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5079 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6176 u82 82),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2707 49),Z7131,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3570⟩,⟨⟨(R u79 Z645 79),(R (R Z5272 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2142,Z6608,Z2142,Z2142⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z7256 u82 82),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4812,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1057,(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),Z1057,Z1057⟩,⟨Z2351,Z6866,Z2351,Z2351⟩,⟨(R u127 Z3163 127),(R Z7533 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4964,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1297 26),Z5850,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2568 113),Z7019,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3392⟩,⟨⟨Z481,(R (R Z5129 u38 38) u102 102),Z481,Z481⟩,⟨(R (R Z1922 u97 97) u102 102),Z6260,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R Z2774 u38 38),Z7162,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3637⟩,⟨⟨(R Z694 u30 30),Z5307,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2169,Z6704,Z2169,Z2169⟩,⟨(R u113 Z2956 113),(R Z7289 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3863⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4869 u38 38) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1089,Z5702,Z1089,Z1089⟩,⟨Z2386,Z6897,Z2386,Z2386⟩,⟨Z3209,(R Z7561 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z353,(R (R Z5020 u36 36) u100 100),Z353,Z353⟩,⟨Z1447,Z6024,Z1447,Z1447⟩,⟨(R u113 Z2623 113),(R Z7047 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3462⟩,⟨⟨(R u15 Z525 15),(R (R Z5164 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z6368 u88 88),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R Z2805 u102 102),(R Z7187 u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3690⟩,⟨⟨(R u15 Z731 15),(R (R Z5378 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2204,(R Z6734 u88 88),Z2204,Z2204⟩,⟨Z3005,Z7331,Z3005,Z3005⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z5416,Z950,Z950⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6765 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3082,(R Z7408 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z212 1),Z4909,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5783 u36 36) u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R (R Z2479 u44 44) u47 47),Z6937,(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,⟨(R u127 Z3260 127),Z7752,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5055,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z6116 u88 88),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2680,(R Z7089 u88 88),Z2680,Z2680⟩,Z3528⟩,⟨⟨(R u108 Z600 108),Z5207,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z2116,Z6548,Z2116,Z2116⟩,⟨Z2878,(R Z7217 u82 82),Z2878,Z2878⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R (R Z5475 u38 38) u102 102),Z989,Z989⟩,⟨Z2328,(R Z6800 u88 88),Z2328,Z2328⟩,⟨Z3124,(R Z7498 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z269 u38 38),Z4937,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1207 u32 32),(R (R Z5807 u38 38) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6970,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3326,Z7827,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z452 65),Z5086,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6200 u82 82),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2727 113),Z7137,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3578⟩,⟨⟨(R u79 Z656 79),(R (R Z5276 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2146,Z6628,Z2146,Z2146⟩,⟨(R u49 Z2926 49),(R Z7270 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4844,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1071 u81 81),(R (R Z5669 u36 36) u100 100),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2358,Z6871,Z2358,Z2358⟩,⟨Z3175,(R Z7543 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z299 u102 102),Z4995,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),Z5872,(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u113 Z2573 113),Z7026,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3432⟩,⟨⟨Z498,(R (R Z5151 u36 36) u100 100),Z498,Z498⟩,⟨(R (R u39 Z2001 39) u47 47),Z6280,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R Z2778 u38 38),Z7170,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3644⟩,⟨⟨Z702,Z5311,Z702,Z702⟩,⟨(R u108 Z2174 108),(R Z6714 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u26 Z2969 26),(R Z7293 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3873⟩⟩,⟨⟨⟨Z172,(R (R Z4873 u38 38) u102 102),Z172,Z172⟩,⟨(R Z1100 u30 30),(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2395 u102 102),(R Z6902 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u94 Z3213 94),(R Z7565 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z364,(R (R Z5025 u38 38) u102 102),Z364,Z364⟩,⟨(R (R Z1471 u30 30) u31 31),Z6040,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2634 113),(R Z7052 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3467⟩,⟨⟨(R u79 Z545 79),Z5180,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z2083,(R Z6388 u88 88),Z2083,Z2083⟩,⟨(R u63 (R u39 Z2820 39) 63),(R Z7193 u82 82),(R u63 (R u39 Z2820 39) 63),(R u63 (R u39 Z2820 39) 63)⟩,Z3701⟩,⟨⟨(R u79 Z750 79),(R (R Z5383 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 Z2218 108),Z6744,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3014 u90 90),Z7361,(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R Z4742 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4768,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z967 u81 81) u91 91),Z5451,(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6775,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R (R Z3095 u28 28) u44 44),Z7422,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z4916,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1185,(R (R Z5787 u36 36) u100 100),Z1185,Z1185⟩,⟨(R u49 Z2510 49),Z6945,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),Z7764,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z415 1),Z5061,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6140,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R Z2694 u100 100),(R Z7094 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3545⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z5219,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨Z2128,Z6568,Z2128,Z2128⟩,⟨Z2886,(R Z7224 u82 82),Z2886,Z2886⟩,Z3769⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4797,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u92 Z1016 92),(R (R Z5479 u38 38) u102 102),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2340,(R Z6805 u88 88),Z2340,Z2340⟩,⟨(R u63 Z3138 63),(R Z7523 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z273 u38 38),Z4948,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1241 26),(R (R Z5811 u38 38) u102 102),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u49 Z2544 49),Z6999,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,Z7851,Z3353,Z3353⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z5093 u38 38) u102 102),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6220 u82 82),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2738 113),Z7148,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3593⟩,⟨⟨(R u79 Z660 79),(R (R Z5281 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2156,Z6652,Z2156,Z2156⟩,⟨(R u49 Z2932 49),(R Z7276 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1076,(R (R Z5676 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2367,Z6883,Z2367,Z2367⟩,⟨Z3189,(R Z7548 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z5001,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u31 31),Z5968,(R (R (R u27 Z1363 27) u28 28) u31 31),(R (R (R u27 Z1363 27) u28 28) u31 31)⟩,⟨(R u49 Z2595 49),Z7036,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3437⟩,⟨⟨(R Z508 u90 90),(R (R Z5155 u36 36) u100 100),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u39 Z2038 39),(R Z6296 u88 88),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2790,(R (R Z7174 u82 82) u88 88),Z2790,Z2790⟩,Z3665⟩,⟨⟨(R u94 Z707 94),(R (R Z5353 u36 36) u100 100),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u108 Z2178 108),Z6724,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u26 Z2981 26),(R Z7312 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3879⟩⟩,⟨⟨⟨Z184,Z4888,Z184,Z184⟩,⟨Z1112,(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),Z1112,Z1112⟩,⟨(R Z2399 u102 102),(R Z6908 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u94 Z3223 94),Z7611,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z372,Z5037,Z372,Z372⟩,⟨(R u94 Z1481 94),Z6064,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2647,Z7062,Z2647,Z2647⟩,Z3495⟩,⟨⟨Z565,Z5190,Z565,Z565⟩,⟨Z2090,Z6412,Z2090,Z2090⟩,⟨(R u127 Z2837 127),(R Z7200 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3713⟩,⟨⟨(R u15 Z759 15),(R (R Z5387 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z2225 108),(R Z6748 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3018,Z7381,Z3018,Z3018⟩,Z4748⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35093 ok35093)
