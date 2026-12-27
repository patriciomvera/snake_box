import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s39686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 9003074038853966594068) (lf 57349)) (node (lf 88859811120682653817520134) (lf 9150368766067990708240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102157552558725185994768402) (lf 1008922876441165870) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641320661) (lf 1098989367538212938) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13624270987) (lf 123156242235408) (lf 909818389160558630) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 7600842268271616311320) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 67626072629275) (lf 1135039062526099568) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025499227619420) (lf 909820588183601160) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 46731190542357) (lf 15032746019) (lf 1098993765584617520) (lf 46731190542357)) (node (lf 135802102669491) (lf 954868679756480540) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990887) (lf 1004400583371014164) (lf 1990887) (lf 1990887)) (node (lf 9482761497348356702400) (lf 828753600296828940) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10478164982626875818004) (lf 1135026963804553306) (lf 8117513259410799607882) (lf 10478164982626875818004)) (node (lf 12953526433) (lf 1080959575597105196) (lf 12953526433) (lf 12953526433)) (node (lf 8389500973) (lf 111057050353712) (lf 8389500973) (lf 8389500973)) (node (lf 3309873) (lf 7748371182666264117268) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3408241) (lf 90164517273636) (lf 1335443)) (node (lf 57727112241189) (lf 1008911879311458320) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995624981) (lf 1008911881861595190) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 134155384815720) (lf 8121147447) (lf 8121147447))) (node (node (lf 9664831626) (lf 963859940656201752) (lf 1062942977795948586) (lf 9664831626)) (node (lf 26941189333009) (lf 1008911879848329240) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956933029675162) (lf 14965833736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 1098976173398310920) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3691192343) (lf 1080971124630487086) (lf 8707773027779420438578) (lf 3691192343)) (node (lf 136901614297257) (lf 864783491727196200) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315693605) (lf 1098983322371915796) (lf 7315693605) (lf 7315693605)) (node (lf 3440913) (lf 101164465389580) (lf 3440913) (lf 3440913))) (node (node (lf 1319055) (lf 7084234350616960499728) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 927847081589604396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 1062947375842844722) (lf 16175194319) (lf 16175194319)) (node (lf 3440955) (lf 7453250299084138692628) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3244411) (lf 1098979475154960420) (lf 11074183301)) (node (lf 1400875) (lf 1117015862554853392) (lf 1400875) (lf 1400875)) (node (lf 16443416725) (lf 8855401031261475225664) (lf 16443416725) (lf 16443416725)) (node (lf 1693423836756623476) (lf 738671705165299720) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13892968591) (lf 116561319460892) (lf 9003074050948594499626) (lf 13892968591)) (node (lf 91882494649641645491191848) (lf 9298140881439586730008) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 139103322218709) (lf 1004384090159480844) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105595) (lf 120953259130888) (lf 2105595) (lf 2105595))) (node (node (lf 18143619751945) (lf 963877535526600768) (lf 990902981044699210) (lf 18143619751945)) (node (lf 11584834533905444192282) (lf 9297942731852075089960) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 135255904018598) (lf 122606553202724) (lf 135255904018598) (lf 135255904018598)) (node (lf 3522845) (lf 909828289194442764) (lf 3522845) (lf 3522845))) (node (node (lf 2214797329) (lf 1080943082922541072) (lf 2214797329) (lf 2214797329)) (node (lf 7315628107) (lf 981901273039798316) (lf 7315628107) (lf 7315628107)) (node (lf 13577312605488510992432) (lf 6375915588) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3342661) (lf 7748434233061047418900) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061028098481635332) (lf 107212047613968) (lf 990882084955062308) (lf 9740061028098481635332)) (node (lf 24741897609229) (lf 8855193843688383250456) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101255833) (lf 1008926177526235220) (lf 15101255833) (lf 15101255833)) (node (lf 8255266875) (lf 101166075904008) (lf 8255266875) (lf 8255266875))) (node (node (lf 3422724115) (lf 1080971124227833896) (lf 4698177584) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 116553870049308) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101304993) (lf 1004413776973873164) (lf 15101304993) (lf 15101304993)) (node (lf 8658067577) (lf 666609717644263436) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 981901280086278228) (lf 1062960569982206020) (lf 3959660571)) (node (lf 16913006778) (lf 1008923975550156840) (lf 16913006778) (lf 16913006778)) (node (lf 16040960235) (lf 1098969576328912934) (lf 16040960235) (lf 16040960235)) (node (lf 3522857) (lf 8707773006888699510796) (lf 3522857) (lf 3522857))) (node (node (lf 1466531) (lf 864770297587662864) (lf 1466531) (lf 1466531)) (node (lf 1843407) (lf 1135043453861691436) (lf 1843407) (lf 1843407)) (node (lf 16443662515) (lf 115455096930374) (lf 16443662515) (lf 16443662515)) (node (lf 3162451) (lf 81370840334356) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 747687705076613156) (lf 1106053)) (node (lf 100616656707719) (lf 7896026197850478526480) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410953392339) (lf 1008923975952810030) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 115455701016658) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1155085) (lf 1134996725959720976) (lf 1098969576328691750) (lf 1155085)) (node (lf 131403384971407) (lf 8855220865286147522584) (lf 131403384971407) (lf 131403384971407)) (node (lf 104576584825607806998102042) (lf 76972189384712) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067245805) (lf 97859890708488) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946329093) (lf 131948911886371) (lf 129749620686896) (lf 1946329093)) (node (lf 100617327796375) (lf 123159127375900) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925315) (lf 81370236370964) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 8707610877302113878028) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 138553498820732) (lf 9003002010946742485066) (lf 270363)) (node (lf 1597507) (lf 927841584031383596) (lf 1597507) (lf 1597507)) (node (lf 1135039063399416036) (lf 122610311200816) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391797) (lf 9002749779680795328532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3506545) (lf 90166933192740) (lf 872488965)) (node (lf 26940786647049) (lf 1008919575892967440) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327672045637) (lf 1080987068085960758) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 738667307118723080) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973579) (lf 1080971123154092056) (lf 101166478819370) (lf 1140973579)) (node (lf 62125695688721) (lf 1008919576429838360) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241869909) (lf 115455096930312) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131228) (lf 134152767569928) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5838921751) (lf 123158390030390) (lf 9003001997752602951730) (lf 5838921751)) (node (lf 136902151184537) (lf 981877083783659560) (lf 136902151184537) (lf 136902151184537)) (node (lf 16443613413) (lf 1004400584444756004) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 945832893065068556) (lf 3326229) (lf 3326229))) (node (node (lf 1269903) (lf 9150269686876188377104) (lf 1269903) (lf 1269903)) (node (lf 5302214667) (lf 123158187737132) (lf 5302214667) (lf 5302214667)) (node (lf 16040911055) (lf 14966784068) (lf 16040911055) (lf 16040911055)) (node (lf 3375425) (lf 801722100888240148) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 990882084149559332) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 9298275985030361579536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 65426781003847) (lf 1117015865776078912) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130805) (lf 801722100888010760) (lf 16712130805) (lf 16712130805))) (node (node (lf 26939175854089) (lf 131954482479132) (lf 909824986230177840) (lf 26939175854089)) (node (lf 1466419) (lf 9150666008041444212760) (lf 1466419) (lf 1466419)) (node (lf 138553499295962) (lf 1004396184787566604) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105535) (lf 134148204068872) (lf 2105535) (lf 2105535))) (node (node (lf 1261025489527685128) (lf 1080969474624847936) (lf 1098993770148298834) (lf 1261025489527685128)) (node (lf 12550824091) (lf 8855274917277769089064) (lf 12550824091) (lf 12550824091)) (node (lf 66528037642281) (lf 1099000915631702052) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 1062950676525318156) (lf 3490079) (lf 3490079))) (node (node (lf 12953329817) (lf 6420223621556246741008) (lf 12953329817) (lf 12953329817)) (node (lf 6241689613) (lf 1135023662652096556) (lf 6241689613) (lf 6241689613)) (node (lf 16175194349) (lf 115455096930372) (lf 16175194349) (lf 16175194349)) (node (lf 3260743) (lf 101165002424340) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006739467) (lf 89619861700624) (lf 1098968476817358884) (lf 1006739467)) (node (lf 59926672416805) (lf 864774695634173976) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711950549) (lf 1117015867118256212) (lf 16711950549) (lf 16711950549)) (node (lf 16980599019) (lf 90166933094408) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 102265520603180) (lf 6979878960) (lf 10403094675)) (node (lf 7852040213) (lf 136347495268380) (lf 7852040213) (lf 7852040213)) (node (lf 942181) (lf 1004423672578670604) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 738667307924226060) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107127819) (lf 1080980471888609364) (lf 1098993765584617540) (lf 6107127819)) (node (lf 516155) (lf 9150566937645734903848) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 122606955561002) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 990868890815528972) (lf 3326251) (lf 3326251))) (node (node (lf 6778363941) (lf 981863889644126224) (lf 6778363941) (lf 6778363941)) (node (lf 15101190289) (lf 8855256906177794457646) (lf 15101190289) (lf 15101190289)) (node (lf 16846315699) (lf 6980100166) (lf 16846315699) (lf 16846315699)) (node (lf 3293523) (lf 8117477200926966628372) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 765702101170208804) (lf 1597573)) (node (lf 6715398561535624495238) (lf 7822257235954015617040) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8929206034056162730178) (lf 9150566940944269787182) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863572) (lf 120953259155548) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 24740957921293) (lf 89620398571544) (lf 1098969576328986662) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 1008906382290108440) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003542139083) (lf 90166329114632) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599021) (lf 120952453464072) (lf 16980599021) (lf 16980599021))) (node (node (lf 83572884127876) (lf 136350381572140) (lf 97861233049650) (lf 83572884127876)) (node (lf 9076653869361651925158) (lf 123159932780572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929278100447367282850) (lf 945837291984273428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 828755799320117260) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 1135039060579942512) (lf 990907373722501202) (lf 221207)) (node (lf 680003) (lf 1080963973643681836) (lf 680003) (lf 680003)) (node (lf 138554371817700) (lf 134155384815664) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359031) (lf 7748380189865518874644) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 801730898323456036) (lf 1409392645)) (node (lf 10920688686960707141640) (lf 9298113855443775946768) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14832804051) (lf 1080987068354396218) (lf 14832804051) (lf 14832804051)) (node (lf 16577781975) (lf 801717702841434120) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723143) (lf 10939105308) (lf 93465468239914) (lf 5301723143)) (node (lf 35737416605713) (lf 8043735262827291246616) (lf 35737416605713) (lf 35737416605713)) (node (lf 68725718605853) (lf 6980100104) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 6979878920) (lf 1056863) (lf 1056863))) (node (node (lf 12282159251) (lf 954870335869190202) (lf 12348604484) (lf 12282159251)) (node (lf 1116998273120780440) (lf 1134999473395957800) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892455) (lf 122606552907812) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 1098955282677366796) (lf 3490073) (lf 3490073))) (node (node (lf 1826967) (lf 783705503086903312) (lf 1826967) (lf 1826967)) (node (lf 1053962173398212802) (lf 954876376337989676) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 122609640865874) (lf 1974385) (lf 1974385)) (node (lf 3506497) (lf 909808493555744788) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 990882084149575716) (lf 11208351879)) (node (lf 837765199679471754) (lf 864774695634042904) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134423) (lf 1008922878588649550) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283577) (lf 990873288056143880) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10035172900632860393480) (lf 107213658357800) (lf 1098976173398310960) (lf 10035172900632860393480)) (node (lf 92487031319406406267060242) (lf 954855485616750620) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 778331) (lf 1004400582834143244) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 6272559594774731063308) (lf 2023663) (lf 2023663))) (node (node (lf 12416393367) (lf 954876383787122766) (lf 134152767570024) (lf 12416393367)) (node (lf 16845856923) (lf 7822347321140702724136) (lf 16845856923) (lf 16845856923)) (node (lf 13282196226605860028456) (lf 91265841004582) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227941) (lf 990868890010025996) (lf 3227941) (lf 3227941))) (node (node (lf 1008911880453030032) (lf 8043537100045640073232) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1695823) (lf 1080983764853276716) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 6980100164) (lf 7852679251) (lf 7852679251)) (node (lf 3342667) (lf 990893083024130068) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2885902347) (lf 837759150552727568) (lf 91264163119142) (lf 2885902347)) (node (lf 11068532859376786292748) (lf 981868287690637336) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 2040033) (lf 1008926177660452950) (lf 2040033) (lf 2040033)) (node (lf 16846315707) (lf 801731996492808200) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 113260637044780) (lf 120952453644336) (lf 14161207443)) (node (lf 169332575600660) (lf 954858784151683100) (lf 169332575600660) (lf 169332575600660)) (node (lf 843811) (lf 1062926485121916940) (lf 843811) (lf 843811)) (node (lf 17249050849) (lf 738667309400621068) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111123) (lf 123159665205334) (lf 129749620686916) (lf 14698111123)) (node (lf 1564859) (lf 9150666016837537234984) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 1062972119015325738) (lf 15772246187) (lf 15772246187)) (node (lf 3522861) (lf 1098955282677825548) (lf 3522861) (lf 3522861))) (node (node (lf 125355601207458) (lf 1134986279256424464) (lf 125355601207458) (lf 125355601207458)) (node (lf 16175079569) (lf 8855274920576303972398) (lf 16175079569) (lf 16175079569)) (node (lf 8121131123) (lf 134155384815686) (lf 8121131123) (lf 8121131123)) (node (lf 3539287) (lf 8117513229723985657876) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 8707628904894762926116) (lf 1597575)) (node (lf 8486322024707295297670) (lf 7600923328666862616592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 1135030263077634094) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 1099000919389798492) (lf 2023543) (lf 2023543))) (node (node (lf 3020136461) (lf 954846689523687448) (lf 93463052156970) (lf 3020136461)) (node (lf 35737416622125) (lf 8855274908481676066840) (lf 35737416622125) (lf 35737416622125)) (node (lf 138003407855771) (lf 122607492284424) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050869) (lf 97861098684424) (lf 17249050869) (lf 17249050869))) (node (node (lf 116558232961156) (lf 878307492130979886) (lf 1062947375842623538) (lf 116558232961156)) (node (lf 106115288719529) (lf 1117024657037197340) (lf 106115288719529) (lf 106115288719529)) (node (lf 7047258181) (lf 81370840555540) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 765688909446594572) (lf 3293449) (lf 3293449))) (node (node (lf 778255) (lf 684626311150501904) (lf 1098999263142936668) (lf 778255)) (node (lf 47834057990151) (lf 954865381221548076) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584210991) (lf 122607492448306) (lf 7584210991) (lf 7584210991)) (node (lf 3506487) (lf 765693303735009300) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 9002812838871671652388) (lf 4630683653)) (node (lf 101166412513444) (lf 1008926172962832400) (lf 101166412513444) (lf 101166412513444)) (node (lf 121510330785941) (lf 8855365002464456196160) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 990868890009567240) (lf 2039929) (lf 2039929))) (node (node (lf 11745239183) (lf 105564055535644) (lf 8707854088174666743850) (lf 11745239183)) (node (lf 62126769446953) (lf 9298113859841822457880) (lf 62126769446953) (lf 62126769446953)) (node (lf 8389369885) (lf 129757338238984) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 111057654333448) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 1080971125435793466) (lf 12348883012) (lf 14429905047)) (node (lf 1531963) (lf 7822203205952626606120) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 945846088077295652) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 8707664920497642422284) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 927820693310242832) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 1080977167783411756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186161) (lf 14966784104) (lf 70926084186161) (lf 70926084186161)) (node (lf 3195205) (lf 1062930883168043028) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 909817291662245924) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 756688303235072024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761493) (lf 1117015866715603022) (lf 1761493) (lf 1761493)) (node (lf 2056315) (lf 747687700647411720) (lf 2056315) (lf 2056315))) (node (node (lf 10805715085) (lf 963862690173468712) (lf 120958627840048) (lf 10805715085)) (node (lf 837769598262853778) (lf 1116985074618007580) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827035) (lf 122604942295052) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 666609715228344332) (lf 1958079) (lf 1958079))) (node (node (lf 12416458905) (lf 1080977173353726030) (lf 129749620408388) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 1008922876038512680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 1004418176765280294) (lf 7315742763) (lf 7315742763)) (node (lf 3227943) (lf 945832893065248780) (lf 3227943) (lf 3227943))) (node (node (lf 417827) (lf 9297915697060171284496) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 136354475212844) (lf 16040714443) (lf 16040714443)) (node (lf 7718199347) (lf 134148203995204) (lf 7718199347) (lf 7718199347)) (node (lf 3440975) (lf 81368558632980) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10403029131) (lf 927848735286345744) (lf 801732000116785190) (lf 10403029131)) (node (lf 26941189349415) (lf 1134990677302935576) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133398278219) (lf 1135030266030424154) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 1062940778772611080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 116553870237740) (lf 1062960569982206000) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 1116988373152940060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990885) (lf 1004392886789505044) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 8707601870102859120652) (lf 17249018049) (lf 17249018049))) (node (node (lf 981886983751221386) (lf 123159933378650) (lf 990907372917112902) (lf 981886983751221386)) (node (lf 1441187619047604256) (lf 864786790262095916) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 68726792478765) (lf 14966784048) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506479) (lf 738671705970737172) (lf 3506479) (lf 3506479))) (node (node (lf 1368103) (lf 7822203192758487072784) (lf 1368103) (lf 1368103)) (node (lf 63227757764691) (lf 8855301942174068244526) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121131093) (lf 111063493050442) (lf 8121131093) (lf 8121131093)) (node (lf 3490139) (lf 8707854076080038838292) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 747687701318516772) (lf 155653)) (node (lf 100617059377319) (lf 9297942718657935556624) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438002440724053245970) (lf 8855392014166615818286) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 1099000918181838922) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11476885643) (lf 123158389719056) (lf 945847186716393510) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 7822203197156533583896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104575551798932480008470554) (lf 9298276037806919712880) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102025499227553884) (lf 990885382684229640) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1677893637) (lf 15033720876) (lf 120953259130928) (lf 1677893637)) (node (lf 101717107859607) (lf 123158187737116) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892547) (lf 122607895740436) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 747674508521160716) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875817996) (lf 1135026965952036954) (lf 945866979402203210) (lf 10478164982626875817996)) (node (lf 17248559289) (lf 1116988373152940076) (lf 17248559289) (lf 17248559289)) (node (lf 110016824881924623630630956) (lf 122609103093808) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3326257) (lf 8117306064141126238228) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597587) (lf 3441009) (lf 90164651491364) (lf 1597587)) (node (lf 26940786663433) (lf 8855301925681393827856) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135158341) (lf 8855301946572114755638) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 1099008059235991647) (lf 7986667575) (lf 7986667575))) (node (node (lf 9463480452) (lf 963877532842246168) (lf 1098971775351783466) (lf 9463480452)) (node (lf 62125695688745) (lf 8855301930079440338968) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029609626) (lf 6375915528) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549869) (lf 12348588040) (lf 16980549869) (lf 16980549869))) (node (node (lf 5838675991) (lf 1135014320159031342) (lf 9002920932959310135346) (lf 5838675991)) (node (lf 136901614297241) (lf 927833887449907240) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852564549) (lf 1099000914557960212) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 76970377740300) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 7822104113566684741648) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 954868679756480556) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 1062972119552196658) (lf 16175194287) (lf 16175194287)) (node (lf 3473723) (lf 8117333085738890510356) (lf 3473723) (lf 3473723)))) (node (node (node (lf 90169886736517) (lf 3375485) (lf 90164651655204) (lf 90169886736517)) (node (lf 32438747504683) (lf 1135030261064368144) (lf 32438747504683) (lf 32438747504683)) (node (lf 134705007206549) (lf 1008926176184057920) (lf 134705007206549) (lf 134705007206549)) (node (lf 1693419988264583272) (lf 747678904554258440) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7600842263877932630150) (lf 119857706909724) (lf 101167015542832) (lf 7600842263877932630150)) (node (lf 91882494582086001678942224) (lf 1080987066072694808) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1135030266232520916) (lf 738667311078342668) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105591) (lf 1062970465587003400) (lf 2105591) (lf 2105591))) (node (node (lf 10330320810210796666888) (lf 981891934036115520) (lf 111063023288394) (lf 10330320810210796666888)) (node (lf 11585104751532957909018) (lf 1008906383363850280) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66528037642343) (lf 1062939679261450276) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 945857086213472268) (lf 3359007) (lf 3359007))) (node (node (lf 4362346521) (lf 1116971880478375952) (lf 4362346521) (lf 4362346521)) (node (lf 6241738765) (lf 123159530078252) (lf 6241738765) (lf 6241738765)) (node (lf 13577380161132323242032) (lf 14965850180) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3162439) (lf 801722104512135188) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061028098951421958) (lf 756694357259911184) (lf 8707854084876131860516) (lf 9740061028098951421958)) (node (lf 59926403964965) (lf 9150341748868272947224) (lf 59926403964965) (lf 59926403964965)) (node (lf 2040023) (lf 8855419056655101018196) (lf 2040023) (lf 2040023)) (node (lf 8255135803) (lf 90164517175304) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 1135014319756378152) (lf 111055641018416) (lf 5570207763)) (node (lf 3422855189) (lf 117653515894812) (lf 3422855189) (lf 3422855189)) (node (lf 2105569) (lf 945832893937762316) (lf 2105569) (lf 2105569)) (node (lf 8658067569) (lf 8707529812508821061644) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 123159530987604) (lf 1098989367538040900) (lf 6107144219)) (node (lf 2064570) (lf 8855401018067335692328) (lf 2064570) (lf 2064570)) (node (lf 16846266603) (lf 1099000915765919782) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 9002920912068589207564) (lf 3162411) (lf 3162411))) (node (node (lf 1351717) (lf 927820693310373904) (lf 1351717) (lf 1351717)) (node (lf 1974479) (lf 7822239238048180518958) (lf 1974479) (lf 1974479)) (node (lf 16577880275) (lf 122609640030278) (lf 16577880275) (lf 16577880275)) (node (lf 3195219) (lf 1062930883168206868) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 765702099828031524) (lf 1138821)) (node (lf 127005875314855) (lf 1008906381753237520) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361361107) (lf 8855401021365870575662) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 1062964968028889170) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 24740152582155) (lf 1135014318145765392) (lf 990883183661203494) (lf 24740152582155)) (node (lf 131403384938639) (lf 9150368770466037219352) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733439179) (lf 122604941836296) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 12348424200) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5704491029) (lf 131952334995500) (lf 134148204068912) (lf 5704491029)) (node (lf 135801968418983) (lf 123159530078236) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925283) (lf 122605479182356) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 9002758782482003574796) (lf 3227907) (lf 3227907))) (node (node (lf 270359) (lf 138553499082876) (lf 1062960569982451786) (lf 270359)) (node (lf 565315) (lf 954863182198259756) (lf 565315) (lf 565315)) (node (lf 1135039063399416036) (lf 14966128688) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424565) (lf 747678905225494548) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1062939679261065252) (lf 1409359877)) (node (lf 57727649128485) (lf 1008922874427899920) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995510293) (lf 1117015865104990262) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 747674506507681800) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 1116999920173121560) (lf 1062950678538584106) (lf 3154255887)) (node (lf 35737416605737) (lf 8855364980474223640600) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133398294557) (lf 122609640030216) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 111055641018376) (lf 1056891) (lf 1056891))) (node (node (lf 10268893331) (lf 1080971125167358006) (lf 1062947375842918450) (lf 10268893331)) (node (lf 136901614182553) (lf 123156576960552) (lf 136901614182553) (lf 136901614182553)) (node (lf 15906676901) (lf 101166076387364) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 990868890009862156) (lf 3375385) (lf 3375385))) (node (node (lf 1564827) (lf 9297843639466133225488) (lf 1564827) (lf 1564827)) (node (lf 58829174300683) (lf 1080969471201902636) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911023) (lf 12348809286) (lf 16040911023) (lf 16040911023)) (node (lf 3408193) (lf 101165002260500) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 90166933356580) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 756688302966538264) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12618104422856248672278) (lf 1135030264285593664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554745) (lf 101165002031112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 26939175837705) (lf 136352529055772) (lf 990889780730806320) (lf 26939175837705)) (node (lf 3959873587) (lf 9298239960631389061144) (lf 3959873587) (lf 3959873587)) (node (lf 138553297944788) (lf 76972189679628) (lf 138553297944788) (lf 138553297944788)) (node (lf 2056439) (lf 1099008059235991560) (lf 2056439) (lf 2056439))) (node (node (lf 1261025489527668744) (lf 1080971125838446656) (lf 1062970470687408220) (lf 1261025489527668744)) (node (lf 16845856947) (lf 7822284270745919422504) (lf 16845856947) (lf 16845856947)) (node (lf 13282160193960349040680) (lf 1004396186532397094) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522847) (lf 1098979473544347660) (lf 3522847) (lf 3522847))) (node (node (lf 12953329809) (lf 7084306408210998558736) (lf 12953329809) (lf 12953329809)) (node (lf 7315431437) (lf 123159664312364) (lf 7315431437) (lf 7315431437)) (node (lf 17248952557) (lf 122609640030276) (lf 17248952557) (lf 17248952557)) (node (lf 3293511) (lf 101165002440724) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2885787659) (lf 79169333854224) (lf 9003074047650059616292) (lf 2885787659)) (node (lf 59926672416781) (lf 927825091356885016) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101239449) (lf 1135030265627770964) (lf 15101239449) (lf 15101239449)) (node (lf 16980599003) (lf 1062939679260966920) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013707411) (lf 105564055535660) (lf 129749620391984) (lf 12013707411)) (node (lf 169328146415636) (lf 138546786959388) (lf 169328146415636) (lf 169328146415636)) (node (lf 876647) (lf 76972794044428) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 6567779557548658819084) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107389979) (lf 1117009268907638868) (lf 120953259130948) (lf 6107389979)) (node (lf 516151) (lf 1080987067146436648) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 122606955577386) (lf 16040943787) (lf 16040943787)) (node (lf 3391789) (lf 8707854071681992327180) (lf 3391789) (lf 3391789))) (node (node (lf 88255274378863047984037892) (lf 123154966347792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1974497) (lf 9150404811357684154414) (lf 1974497) (lf 1974497)) (node (lf 16309182643) (lf 129749620613190) (lf 16309182643) (lf 16309182643)) (node (lf 3359063) (lf 909808495569223700) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 765702101304426532) (lf 1138823)) (node (lf 8486322024707362447522) (lf 1008908580776525840) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8043744303020015894674) (lf 9298140893534214635566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117027414004498644) (lf 122610311299164) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1946296333) (lf 107212584615960) (lf 9003074048749571244070) (lf 1946296333)) (node (lf 1071961176664227982) (lf 8855256894083166552088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733373595) (lf 122606552645640) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599005) (lf 6979715080) (lf 16980599005) (lf 16980599005))) (node (node (lf 954846693886673028) (lf 136352529055788) (lf 909824986230325298) (lf 954846693886673028)) (node (lf 9076653869361651925142) (lf 131956428636188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 1004418175557320724) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 765688907030675468) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 1135043458626453624) (lf 8707854110164899299410) (lf 221199)) (node (lf 1663171) (lf 1116992771199516716) (lf 1663171) (lf 1663171)) (node (lf 138554573168868) (lf 122607895986226) (lf 138554573168868) (lf 138554573168868)) (node (lf 3408183) (lf 747678908983590932) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 8117369123332002562084) (lf 2483134469)) (node (lf 10920940892388331929636) (lf 1008923973939544080) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16443416787) (lf 1117015865373425722) (lf 16443416787) (lf 16443416787)) (node (lf 16577781943) (lf 101164465094664) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 13086588956) (lf 1062942977796112426) (lf 5301985295)) (node (lf 62126769446957) (lf 1008922874964770840) (lf 62126769446957) (lf 62126769446957)) (node (lf 8389369941) (lf 14966128648) (lf 8389369941) (lf 8389369941)) (node (lf 1007735) (lf 129749620391944) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 981891933633462330) (lf 111063023042628) (lf 14429642899)) (node (lf 1116994424628641944) (lf 6715398561528040243240) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7449944167) (lf 90166329393188) (lf 7449944167) (lf 7449944167)) (node (lf 3522841) (lf 828760197366693900) (lf 3522841) (lf 3522841))) (node (node (lf 1564815) (lf 819734300642738192) (lf 1564815) (lf 1564815)) (node (lf 981897982089117834) (lf 963883575726948396) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946281) (lf 120958627864668) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522881) (lf 945837291111579668) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 1062939679261245476) (lf 11208417415)) (node (lf 1053944579064422562) (lf 954846689523630104) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16577650839) (lf 8855392031758801862734) (lf 16577650839) (lf 16577650839)) (node (lf 16712114361) (lf 81370839941128) (lf 16712114361) (lf 16712114361))) (node (node (lf 10035244966473436872716) (lf 878297596123529256) (lf 12348588080) (lf 10035244966473436872716)) (node (lf 102816619585683) (lf 963862685005709340) (lf 102816619585683) (lf 102816619585683)) (node (lf 778327) (lf 101164465774604) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 666609713886167052) (lf 2023647) (lf 2023647))) (node (node (lf 101715631349909) (lf 963883583041880142) (lf 1099008063799459948) (lf 101715631349909)) (node (lf 102816351084699) (lf 1008919577503580200) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925227) (lf 122606687125542) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 76972793823244) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 1008898685171728400) (lf 303139) (lf 303139)) (node (lf 12322848423038629232654) (lf 1117012562409111596) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679219) (lf 14966128708) (lf 7852679219) (lf 7852679219)) (node (lf 3457357) (lf 101165002719252) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5033385995) (lf 864780748316999696) (lf 990883183661023270) (lf 5033385995)) (node (lf 11068532857727317475340) (lf 123155503218712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1843353) (lf 1080987070233444438) (lf 1843353) (lf 1843353)) (node (lf 16846250203) (lf 101166210138120) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 113262784528428) (lf 129749620408368) (lf 12013756563)) (node (lf 1499191) (lf 981880382318559260) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 1062972117002059788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 7453223273088327909388) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627467) (lf 1080981571400237142) (lf 134148204068932) (lf 12550627467)) (node (lf 1564855) (lf 9298239969427482083368) (lf 1564855) (lf 1564855)) (node (lf 1941613) (lf 1098971775352168490) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 9003074034455920082956) (lf 3359023) (lf 3359023))) (node (node (lf 1026913085091496068) (lf 6715398548333900709904) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131956429406352) (lf 9150422825756193669166) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727597867093) (lf 945866978798223434) (lf 68727597867093) (lf 68727597867093)) (node (lf 3359067) (lf 945837292588253204) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 9002776810074652622884) (lf 1204363)) (node (lf 1384489) (lf 7822284257551779889168) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 9150666020136072118318) (lf 1744981) (lf 1744981)) (node (lf 8121147507) (lf 129749620686943) (lf 8121147507) (lf 8121147507))) (node (node (lf 79174300680324) (lf 954852741401444376) (lf 93463186374698) (lf 79174300680324)) (node (lf 26941189365777) (lf 7822284261949826400280) (lf 26941189365777) (lf 26941189365777)) (node (lf 138003407790235) (lf 12348809224) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224653533) (lf 990889780730806280) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 116558434312324) (lf 981891932828155950) (lf 1098976173398458418) (lf 116558434312324)) (node (lf 106115288719513) (lf 783718697226567720) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047258149) (lf 122605479460884) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 8707628891700623392780) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 6420151563962208682000) (lf 9003074078436385194076) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 123157785034796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449731119) (lf 990889780932476978) (lf 7449731119) (lf 7449731119)) (node (lf 3522871) (lf 6567806583544469602324) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 101166076182564) (lf 4630814725)) (node (lf 11342758052) (lf 8855419019271705673744) (lf 11342758052) (lf 11342758052)) (node (lf 134704470319253) (lf 1008922877649125440) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393833) (lf 76972793364488) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892722831) (lf 107215269134364) (lf 9003001993354556440618) (lf 13892722831)) (node (lf 62125695639569) (lf 1008923974476415000) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709890978005) (lf 134148203995144) (lf 123709890978005) (lf 123709890978005)) (node (lf 974943) (lf 1062960569982205960) (lf 974943) (lf 974943))) (node (node (lf 7896026202252887867526) (lf 1135014320964337722) (lf 129754720993348) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 1008901985317273640) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 1004418176631062564) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 9002812825677532119052) (lf 3440925) (lf 3440925))) (node (node (lf 2214830105) (lf 954842291477118992) (lf 2214830105) (lf 2214830105)) (node (lf 6241738821) (lf 1117005965339246636) (lf 6241738821) (lf 6241738821)) (node (lf 70926084153393) (lf 129754720993375) (lf 70926084153393) (lf 70926084153393)) (node (lf 3227973) (lf 1098959680723877908) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 8707773020082839044132) (lf 22541666230281)) (node (lf 26941055131685) (lf 6420223625954293252120) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711868629) (lf 9150666037728258162766) (lf 16711868629) (lf 16711868629)) (node (lf 8389615731) (lf 765702099425329160) (lf 8389615731) (lf 8389615731))) (node (node (lf 87970662170764) (lf 981877088682983464) (lf 12348882992) (lf 87970662170764)) (node (lf 1089973376620322978) (lf 1134999473395925020) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827031) (lf 76972189859852) (lf 1827031) (lf 1827031)) (node (lf 1827007) (lf 7453151215494289850380) (lf 1827007) (lf 1827007))) (node (node (lf 828750302635278484) (lf 1117005970372755534) (lf 134148203790404) (lf 828750302635278484)) (node (lf 16980123835) (lf 8855392010868080934952) (lf 16980123835) (lf 16980123835)) (node (lf 8255266891) (lf 1004423674323501094) (lf 8255266891) (lf 8255266891)) (node (lf 3309863) (lf 1098955282677547020) (lf 3309863) (lf 3309863))) (node (node (lf 1351843) (lf 783705503087034384) (lf 1351843) (lf 1351843)) (node (lf 13893197967) (lf 138553498501164) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 134155384815684) (lf 16577896691) (lf 16577896691)) (node (lf 3457359) (lf 909808493555908628) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11476770955) (lf 954870333050617872) (lf 8707664934791293583398) (lf 11476770955)) (node (lf 25841409253391) (lf 6715398552731947221016) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278171) (lf 9150666044325327929434) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 1098969576328445960) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 116561319460908) (lf 1098989367538040880) (lf 1220629)) (node (lf 11437512784544503480342) (lf 123157516566556) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1876163) (lf 1004396185324437524) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 9002749775282748817420) (lf 17248952545) (lf 17248952545))) (node (node (lf 51129237020685) (lf 123159933640794) (lf 1062964968028782662) (lf 51129237020685)) (node (lf 1441222253865320496) (lf 954858784151683116) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 8389533805) (lf 6375899184) (lf 8389533805) (lf 8389533805)) (node (lf 3178801) (lf 738671707312914452) (lf 3178801) (lf 3178801))) (node (node (lf 30239724216359) (lf 8043564121643404345360) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026216531) (lf 7822347324439237607470) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389566549) (lf 122609103339594) (lf 8389566549) (lf 8389566549)) (node (lf 3539291) (lf 9003001981259928535060) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90119) (lf 3228003) (lf 828753601907441700) (lf 90119)) (node (lf 96218610196615) (lf 7084369458605781860368) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020455122562727954) (lf 9150539919346505515054) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 990907373118521426) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 1080953530431176720) (lf 990883183661187110) (lf 13624369291)) (node (lf 96218744414351) (lf 8043564126041450856472) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961242) (lf 122606552866852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088513050675347548) (lf 93465468026888) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 46730922074117) (lf 15032934444) (lf 1062970465587003440) (lf 46730922074117)) (node (lf 135802102669479) (lf 1080969471201902620) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892515) (lf 81370236354580) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 10478164980977407000588) (lf 131956429316208) (lf 990902975675990090) (lf 10478164980977407000588)) (node (lf 17248559265) (lf 1135002771930857516) (lf 17248559265) (lf 17248559265)) (node (lf 139104396091627) (lf 115455096930352) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277107) (lf 738671709728833556) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 909817289648767012) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 9150449830861283524624) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734814781461) (lf 8855392018564662329398) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 1099008066416705644) (lf 16712130803) (lf 16712130803))) (node (node (lf 9664831620) (lf 981891931351760920) (lf 8707664936990316838954) (lf 9664831620)) (node (lf 35737416622097) (lf 9298023787849274884120) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956382669815962) (lf 14965850120) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549853) (lf 12348882952) (lf 16980549853) (lf 16980549853))) (node (node (lf 3691175955) (lf 878307492667850806) (lf 9002956961756329164850) (lf 3691175955)) (node (lf 106115288604825) (lf 954855485616783400) (lf 106115288604825) (lf 106115288604825)) (node (lf 7852564517) (lf 1004393987374891044) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 76970511958028) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 1008889889078575120) (lf 1826977) (lf 1826977)) (node (lf 6107553867) (lf 963875879145439276) (lf 6107553867) (lf 6107553867)) (node (lf 16040943823) (lf 1099000916571226162) (lf 16040943823) (lf 16040943823)) (node (lf 3506491) (lf 8707628896098669903892) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3391869) (lf 909817289648930852) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 9150666003643397701648) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1098999269653364884) (lf 8855419045659984740416) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693423836756623464) (lf 765693303332175880) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1187857) (lf 15033720860) (lf 97861098684464) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 1117015863091724312) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123160135155924) (lf 1004392886252634124) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105583) (lf 1098999263142838280) (lf 2105583) (lf 2105583))) (node (node (lf 1261025489527685140) (lf 123158188548160) (lf 1062960575082758218) (lf 1261025489527685140)) (node (lf 11585104751532957843482) (lf 8043618178033072422952) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66527500754985) (lf 1062972118612672548) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408159) (lf 990893082487259148) (lf 3408159) (lf 3408159))) (node (node (lf 4362346513) (lf 1134986279256293392) (lf 4362346513) (lf 4362346513)) (node (lf 7315480589) (lf 1080980466318344236) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132323209264) (lf 111057050353732) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3211591) (lf 8707664924895688933396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061028098951421956) (lf 878294295977984016) (lf 9003001990056021557284) (lf 9740061028098951421956)) (node (lf 59926403964941) (lf 783709901133545496) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761433) (lf 9150566961834990714964) (lf 1761433) (lf 1761433)) (node (lf 114248065300118170422165562) (lf 909817289648668680) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 5570453523) (lf 95668450738220) (lf 115454224400432) (lf 5570453523)) (node (lf 7852154917) (lf 15032746012) (lf 7852154917) (lf 7852154917)) (node (lf 1843361) (lf 1004418175020449804) (lf 1843361) (lf 1843361)) (node (lf 8658067521) (lf 9002677717688710758412) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959644179) (lf 1080980466318344227) (lf 990907372917112900) (lf 3959644179)) (node (lf 2064576) (lf 1008926174573445160) (lf 2064576) (lf 2064576)) (node (lf 15906726091) (lf 122606955397162) (lf 15906726091) (lf 15906726091)) (node (lf 3195179) (lf 8117513225325939146764) (lf 3195179) (lf 3195179))) (node (node (lf 3020234789) (lf 954842291477250064) (lf 3020234789) (lf 3020234789)) (node (lf 1695889) (lf 7896026214343152943150) (lf 1695889) (lf 1695889)) (node (lf 16577880243) (lf 120952655151174) (lf 16577880243) (lf 16577880243)) (node (lf 3227987) (lf 1098959680724041748) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 6567806592340562624548) (lf 1204357)) (node (lf 127004935774343) (lf 8855256889685120040976) (lf 127004935774343) (lf 127004935774343)) (node (lf 120410819158163) (lf 9150548926545760272430) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513108) (lf 1062972121699680338) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1140957195) (lf 756694357796782104) (lf 9002956955159259398182) (lf 1140957195)) (node (lf 855780147877691534) (lf 9297942723055982067736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139091) (lf 81370235961352) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599029) (lf 4563795976) (lf 16980599029) (lf 16980599029))) (node (node (lf 83418980732527781374738436) (lf 131948912074796) (lf 1099008059235991600) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 1080980466318344220) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990851) (lf 909808494965243924) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 765688905688498188) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 1117024659922944112) (lf 1098989367538286666) (lf 270351)) (node (lf 581699) (lf 963870381587218476) (lf 581699) (lf 581699)) (node (lf 131957302051044) (lf 129757338239024) (lf 131957302051044) (lf 131957302051044)) (node (lf 3506485) (lf 6567788569145960087572) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 1098968476816900132) (lf 2483101701)) (node (lf 57727112224777) (lf 8855391997673941401616) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045589) (lf 9150666024534118629430) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 765688905285599240) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 1135014318682636312) (lf 909820588183814186) (lf 5301739535)) (node (lf 26941055115281) (lf 9298086838244058185752) (lf 26941055115281) (lf 26941055115281)) (node (lf 8389369947) (lf 120952655151112) (lf 8389369947) (lf 8389369947)) (node (lf 1056887) (lf 115454224400392) (lf 1056887) (lf 1056887))) (node (node (lf 10268893319) (lf 1135014320695902262) (lf 1098976173398753330) (lf 10268893319)) (node (lf 864792845495894168) (lf 1080956277062205480) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16443547813) (lf 122607895871524) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 76972793659404) (lf 3408153) (lf 3408153))) (node (node (lf 1826971) (lf 756683904920027152) (lf 1826971) (lf 1826971)) (node (lf 58829979607051) (lf 1116998268757737516) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040714415) (lf 14966784070) (lf 16040714415) (lf 16040714415)) (node (lf 3440961) (lf 81368424251412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 1062939679261229092) (lf 4764803079)) (node (lf 102816082649227) (lf 83565836730392) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248573974) (lf 9150666030031676768320) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130745) (lf 81368424022024) (lf 16712130745) (lf 16712130745))) (node (node (lf 26940249612301) (lf 138551552344092) (lf 97863514603568) (lf 26940249612301)) (node (lf 7717969971) (lf 92361929850908) (lf 7717969971) (lf 7717969971)) (node (lf 138553499295956) (lf 122604942131212) (lf 138553499295956) (lf 138553499295956)) (node (lf 2056431) (lf 6051198665889813790732) (lf 2056431) (lf 2056431))) (node (node (lf 101715094462613) (lf 1116999922857476160) (lf 1098999267706437724) (lf 101715094462613)) (node (lf 12550758555) (lf 1008911880922071080) (lf 12550758555) (lf 12550758555)) (node (lf 13282196222757368004648) (lf 1004400584578973734) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178789) (lf 909804095509397516) (lf 3178789) (lf 3178789))) (node (node (lf 15100813457) (lf 7822176171160722800656) (lf 15100813457) (lf 15100813457)) (node (lf 7315628045) (lf 1080981565829988396) (lf 7315628045) (lf 7315628045)) (node (lf 140753663541484) (lf 120952655151172) (lf 140753663541484) (lf 140753663541484)) (node (lf 3342663) (lf 909828289731313684) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033271307) (lf 107212047745040) (lf 101166210220070) (lf 5033271307)) (node (lf 59926403915789) (lf 954846689523761176) (lf 59926403915789) (lf 59926403915789)) (node (lf 2040021) (lf 9150666041026793046100) (lf 2040021) (lf 2040021)) (node (lf 16980598971) (lf 1098968476816801800) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 105557613084716) (lf 134148203774000) (lf 14161191059)) (node (lf 169332575715364) (lf 819750793317302300) (lf 169332575715364) (lf 169332575715364)) (node (lf 942183) (lf 122604942589964) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 828752500785184780) (lf 17249050873) (lf 17249050873))) (node (node (lf 85232590957988797898440714) (lf 1135023667417153620) (lf 1062970465587003460) (lf 85232590957988797898440714)) (node (lf 516143) (lf 1117015864165466152) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 1004413778987139114) (lf 16846250187) (lf 16846250187)) (node (lf 3440941) (lf 9003001976861882023948) (lf 3440941) (lf 3440941))) (node (node (lf 125905424130181) (lf 1080943082922672144) (lf 125905424130181) (lf 125905424130181)) (node (lf 1843345) (lf 7822257252446690033710) (lf 1843345) (lf 1843345)) (node (lf 9224480056519836713138) (lf 129757338239046) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3424599) (lf 8707773011286746021908) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 8117333094534983532580) (lf 1204359)) (node (lf 8486285992611741450374) (lf 8855274904083629555728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929188018558074372242) (lf 1080987067549089838) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 1062970465587028060) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3020038157) (lf 878301993096364056) (lf 801734195516145706) (lf 3020038157)) (node (lf 8781505959233624260750) (lf 7822257240352062128152) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855819) (lf 122606686879752) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719085) (lf 129749620228104) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 116558434312338) (lf 138549404860460) (lf 945853783786160178) (lf 116558434312338)) (node (lf 9076653869361651826838) (lf 136354475212828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315726437) (lf 990873288258060308) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 7453250294686092181516) (lf 3178761) (lf 3178761))) (node (node (lf 188431) (lf 684626310076760080) (lf 9003002015344788996178) (lf 188431)) (node (lf 1728707) (lf 1135007169977434156) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 97862910771250) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 8707610881700160389140) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 801730900605157412) (lf 4630618117)) (node (lf 101716168335525) (lf 8855401004873196158992) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295916693) (lf 9150666026733141884986) (lf 14295916693) (lf 14295916693)) (node (lf 16577650871) (lf 76970377445384) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 107214597963804) (lf 1098971775351947306) (lf 9731956875)) (node (lf 62125695672337) (lf 8855392002071987912728) (lf 62125695672337) (lf 62125695672337)) (node (lf 6241820701) (lf 129749620350984) (lf 6241820701) (lf 6241820701)) (node (lf 1007727) (lf 134148203773960) (lf 1007727) (lf 1007727))) (node (node (lf 12282159239) (lf 123157785894970) (lf 115461069619268) (lf 12282159239)) (node (lf 9150449853405433495704) (lf 6862972514117985091624) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7986815079) (lf 122606552924196) (lf 7986815079) (lf 7986815079)) (node (lf 3244315) (lf 801717704049704972) (lf 3244315) (lf 3244315))) (node (node (lf 1826959) (lf 837748699420655632) (lf 1826959) (lf 1826959)) (node (lf 1053955576127045770) (lf 981897974504865836) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084186217) (lf 122610311954524) (lf 70926084186217) (lf 70926084186217)) (node (lf 3547567) (lf 990873288056373268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 1098968476817080356) (lf 13745036271623)) (node (lf 1053937981793255562) (lf 123155503087640) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1108007568553951382) (lf 1008923978100293710) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018041) (lf 1062930883167813640) (lf 17249018041) (lf 17249018041))) (node (node (lf 10035244966473436872712) (lf 954855490918711336) (lf 12348604464) (lf 10035244966473436872712)) (node (lf 133603213631667) (lf 123156576927772) (lf 133603213631667) (lf 133603213631667)) (node (lf 778319) (lf 122607895674892) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 6567707499954620760076) (lf 2023615) (lf 2023615))) (node (node (lf 10805780629) (lf 123159128072270) (lf 115454224416836) (lf 10805780629)) (node (lf 138001260109995) (lf 8855364989270316662824) (lf 138001260109995) (lf 138001260109995)) (node (lf 8255283307) (lf 122606687141926) (lf 8255283307) (lf 8255283307)) (node (lf 3326245) (lf 1062926485121695756) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 8855193839290336739344) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 1135026961187029036) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332435) (lf 129749620613188) (lf 8255332435) (lf 8255332435)) (node (lf 3359055) (lf 1062950677062189076) (lf 3359055) (lf 3359055)))) (node (node (node (lf 5033517067) (lf 878307490117713936) (lf 91266444820518) (lf 5033517067)) (node (lf 11068532859376786243596) (lf 1080947480969183256) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 2039961) (lf 9150666042126304673878) (lf 2039961) (lf 2039961)) (node (lf 16846250171) (lf 91264028819464) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 116553870049315) (lf 990902974870536240) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 123156979630108) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1892581) (lf 1098955282677751820) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 8117306059743079727116) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111115) (lf 1117010368419266646) (lf 1099008059235991620) (lf 14698111115)) (node (lf 1564847) (lf 9298275998224501112872) (lf 1564847) (lf 1564847)) (node (lf 7584194667) (lf 1099000916034355242) (lf 7584194667) (lf 7584194667)) (node (lf 3408175) (lf 6125057704176870785044) (lf 3408175) (lf 3408175))) (node (node (lf 1026913085091496068) (lf 6862972500923845558288) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728595) (lf 7822284274044454305838) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 990902975072010314) (lf 8389599349) (lf 8389599349)) (node (lf 3391835) (lf 9002956945263654748180) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 801730896981262372) (lf 1335435)) (node (lf 26940786663461) (lf 7896071233846752313360) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132995625029) (lf 9298239972726016966702) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 129757338239080) (lf 8121147495) (lf 8121147495))) (node (node (lf 79174300680324) (lf 954846689523949592) (lf 990885382684278826) (lf 79174300680324)) (node (lf 62125695688749) (lf 7896071238244798824472) (lf 62125695688749) (lf 62125695688749)) (node (lf 9224371956933029675210) (lf 14966784008) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050861) (lf 97863514603528) (lf 17249050861) (lf 17249050861))) (node (node (lf 1237015) (lf 123156980588590) (lf 990889780730970162) (lf 1237015)) (node (lf 136902151184567) (lf 819747494782402600) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852630117) (lf 1062930883168428052) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 9002776796880513089548) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 6715299469142098378768) (lf 1099008059235991656) (lf 1319067)) (node (lf 12027664488512300269574) (lf 1080966172666970156) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194347) (lf 1004423675128807474) (lf 16175194347) (lf 16175194347)) (node (lf 3359035) (lf 828755799856988180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 101166076461092) (lf 10000375941)) (node (lf 12349415590) (lf 9150566924451595370512) (lf 12349415590) (lf 12349415590)) (node (lf 16443482325) (lf 8855392024062220468288) (lf 16443482325) (lf 16443482325)) (node (lf 70926621122665) (lf 1062926485121237000) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11745222795) (lf 113260637044764) (lf 1062942977796407338) (lf 11745222795)) (node (lf 62126769446929) (lf 8855401009271242670104) (lf 62126769446929) (lf 62126769446929)) (node (lf 139103322218715) (lf 134155384815624) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 990907372917112840) (lf 909407) (lf 909407))) (node (node (lf 1253401) (lf 927847087293972544) (lf 134152767569988) (lf 1253401)) (node (lf 67623924949035) (lf 8855220874082240544808) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911015) (lf 990882084351082532) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 101164465553420) (lf 3473693) (lf 3473693))) (node (node (lf 2214830097) (lf 981863889643995152) (lf 2214830097) (lf 2214830097)) (node (lf 7315480645) (lf 1135020364117164076) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132323242088) (lf 129757338861676) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260741) (lf 801722102096216084) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9739988966106397196292) (lf 878285499884830736) (lf 8117513238520078680100) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 7822176175558769311768) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843415) (lf 8855401042256591503444) (lf 1843415) (lf 1843415)) (node (lf 8389615707) (lf 90163174998024) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 123156577935400) (lf 129754720993328) (lf 1204243)) (node (lf 1089971177395601554) (lf 95660598984732) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827023) (lf 122604942311436) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 7748299120674179547148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 1135020366734786638) (lf 990902974870536260) (lf 1269787)) (node (lf 1573050) (lf 9150539916047970631720) (lf 1573050) (lf 1573050)) (node (lf 8255266859) (lf 122606687420454) (lf 8255266859) (lf 8255266859)) (node (lf 3326247) (lf 8117477196528920117260) (lf 3326247) (lf 3326247))) (node (node (lf 1368227) (lf 819734300642869264) (lf 1368227) (lf 1368227)) (node (lf 16040714383) (lf 1117024657037197356) (lf 16040714383) (lf 16040714383)) (node (lf 16846332147) (lf 111057050353734) (lf 16846332147) (lf 16846332147)) (node (lf 3490127) (lf 945837291111743508) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13624254603) (lf 981874338628845584) (lf 101166210678822) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 6862972505321892069400) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 50033349713947) (lf 9298239996915272777818) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366109) (lf 93461709930504) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677893651) (lf 117660831105068) (lf 990907372917112880) (lf 1677893651)) (node (lf 101717107957927) (lf 1080963973643681820) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876131) (lf 81370236190740) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 747674507178983436) (lf 17248952513) (lf 17248952513))) (node (node (lf 10477894764999764770828) (lf 1080983770423492698) (lf 1098999263142838342) (lf 10477894764999764770828)) (node (lf 1441222253865320480) (lf 963865983540641836) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 68727060930605) (lf 14965833776) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211569) (lf 738671707447132180) (lf 3211569) (lf 3211569))) (node (node (lf 56628540203047) (lf 1008901983706660880) (lf 56628540203047) (lf 56628540203047)) (node (lf 63227757748243) (lf 1008919577906233390) (lf 63227757748243) (lf 63227757748243)) (node (lf 112434676557187077582389332) (lf 1062960569982378058) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3318163) (lf 1062930883168501780) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 747687702660694052) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 7822239221555506102288) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438020456222074355730) (lf 9298113871936450363438) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028053) (lf 1004423677276291154) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624500363) (lf 1080971122617221136) (lf 91266444984358) (lf 13624500363)) (node (lf 131403384971431) (lf 1008901984243531800) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357895706) (lf 14965850175) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025498824900700) (lf 1062942977795899400) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5704458261) (lf 15033983020) (lf 1098999263142838320) (lf 5704458261)) (node (lf 135802102669463) (lf 1116998268757737500) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990891) (lf 122605479165972) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 747674510937079820) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875768844) (lf 136354475827320) (lf 8707854105766852788298) (lf 10478164982626875768844)) (node (lf 1153027620231119008) (lf 864791188308672556) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139104396091621) (lf 122609640030256) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375413) (lf 8707601874500905631764) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3482023) (lf 990882084149395492) (lf 1089541)) (node (lf 57727112241161) (lf 9298023783451228373008) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158293) (lf 8855401025763917086774) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 666609712007053320) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 123158389784600) (lf 9002812842170206535722) (lf 1171471)) (node (lf 62126769446959) (lf 7822347312344609701912) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810525) (lf 122609103093768) (lf 1810525) (lf 1810525)) (node (lf 16980484317) (lf 129754720993288) (lf 16980484317) (lf 16980484317))) (node (node (lf 3691175943) (lf 954870335600754742) (lf 990889781536456754) (lf 3691175943)) (node (lf 136902151184553) (lf 963862685005742120) (lf 136902151184553) (lf 136902151184553)) (node (lf 6778560549) (lf 122606552743972) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 909804095509233676) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 8855121781696298680336) (lf 1269911) (lf 1269911)) (node (lf 7181295691) (lf 981890277923356716) (lf 7181295691) (lf 7181295691)) (node (lf 16040943791) (lf 12348809284) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 9002776801278559600660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 945846087204765732) (lf 1006706695)) (node (lf 90068884532267570048622626) (lf 9298239956233342550032) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1761367) (lf 1080987068757049408) (lf 1761367) (lf 1761367)) (node (lf 1693423836756607080) (lf 81367081844744) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 26939175854093) (lf 15033983004) (lf 97861232902192) (lf 26939175854093)) (node (lf 91882494649641645356941328) (lf 1135030261601239064) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1135030266232520916) (lf 1004393985764278284) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105567) (lf 129749620686856) (lf 2105567) (lf 2105567))) (node (node (lf 1261021641035644936) (lf 123158390112320) (lf 1062964973129269330) (lf 1261021641035644936)) (node (lf 12550824107) (lf 1008908582387138600) (lf 12550824107) (lf 12550824107)) (node (lf 66528037642341) (lf 1098968476817285156) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440927) (lf 101164465848332) (lf 3440927) (lf 3440927))) (node (node (lf 10805780625) (lf 756683905188560912) (lf 10805780625) (lf 10805780625)) (node (lf 7315628101) (lf 1117009263874179116) (lf 7315628101) (lf 7315628101)) (node (lf 13577380161132188991536) (lf 122609103093828) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3227975) (lf 9002812830075578630164) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 79167790276624) (lf 1062939679261524004) (lf 1138699)) (node (lf 26941055082509) (lf 819738698689380376) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843413) (lf 1080987070099226708) (lf 1843413) (lf 1843413)) (node (lf 16980599027) (lf 990882084149297160) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 107214597963820) (lf 120952453627952) (lf 10134659219)) (node (lf 7852154901) (lf 131948911886364) (lf 7852154901) (lf 7852154901)) (node (lf 843877) (lf 990868890211549196) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 6272631652368769122316) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644171) (lf 1080980466318344259) (lf 115455700910148) (lf 3959644171)) (node (lf 532543) (lf 8855419032465845207080) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 93464864260138) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 9002956940865608237068) (lf 3309867) (lf 3309867))) (node (node (lf 3020201989) (lf 963849490866208784) (lf 3020201989) (lf 3020201989)) (node (lf 16175079631) (lf 1008906383766503470) (lf 16175079631) (lf 16175079631)) (node (lf 16846315731) (lf 122610311200838) (lf 16846315731) (lf 16846315731)) (node (lf 3277139) (lf 1098959680724058132) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 828755800930730020) (lf 1335429)) (node (lf 100617059360903) (lf 9150404794865009737744) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092909203) (lf 1008926174976098350) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 1099000918718709842) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946263563) (lf 878294296514854936) (lf 1062940778773151782) (lf 1946263563)) (node (lf 1071961176664260774) (lf 7822239225953552613400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733439131) (lf 122605478772744) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180253) (lf 111055640854536) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 117108257235077) (lf 131954482479148) (lf 1062950679075455026) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 123159664312348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990819) (lf 1004413777510744084) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 6567806579146423091212) (lf 3293443) (lf 3293443))) (node (node (lf 778273) (lf 1117024662070427760) (lf 9003074068540780544074) (lf 778273)) (node (lf 614467) (lf 123157516566572) (lf 614467) (lf 614467)) (node (lf 138554573168874) (lf 134148203995184) (lf 138554573168874) (lf 138554573168874)) (node (lf 3522869) (lf 747678906567671828) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 801730898189238308) (lf 4630585349)) (node (lf 57727649128457) (lf 9150539902853831098384) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135043605) (lf 8855392020763685584954) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 76969035268104) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723147) (lf 92369915805724) (lf 990885382684442666) (lf 5301723147)) (node (lf 62125695672361) (lf 7896161310237346398232) (lf 62125695672361) (lf 62125695672361)) (node (lf 6241869853) (lf 122610311200776) (lf 6241869853) (lf 6241869853)) (node (lf 1056879) (lf 120952453627912) (lf 1056879) (lf 1056879))) (node (node (lf 12282175639) (lf 878307492936286266) (lf 9003074055346641010738) (lf 12282175639)) (node (lf 1116998273120780456) (lf 1116985074618040360) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 134156258156708) (lf 90166329376804) (lf 134156258156708) (lf 134156258156708)) (node (lf 3424537) (lf 1062926485121531916) (lf 3424537) (lf 3424537))) (node (node (lf 1237135) (lf 79167790219280) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 1135012667535654956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 122609103994954) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473729) (lf 81368558469140) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 1098968476817063972) (lf 4765048839)) (node (lf 129205167055019) (lf 783709901133414424) (lf 129205167055019) (lf 129205167055019)) (node (lf 16577650899) (lf 9298239982621621616704) (lf 16577650899) (lf 16577650899)) (node (lf 17249018101) (lf 945837291111350280) (lf 17249018101) (lf 17249018101))) (node (node (lf 26940249612297) (lf 92369915838504) (lf 1062947375842476080) (lf 26940249612297)) (node (lf 7717937171) (lf 783718697226534940) (lf 7717937171) (lf 7717937171)) (node (lf 1826911) (lf 801717705861644300) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 6124985642184786214924) (lf 2056415) (lf 2056415))) (node (node (lf 10268893333) (lf 1135014321366990912) (lf 129754720993384) (lf 10268893333)) (node (lf 16845856939) (lf 8855301938875533361192) (lf 16845856939) (lf 16845856939)) (node (lf 13282196226605860044840) (lf 122607895887910) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195173) (lf 945832893065232396) (lf 3195173) (lf 3195173))) (node (node (lf 15101075617) (lf 7895963147455695224848) (lf 15101075617) (lf 15101075617)) (node (lf 1495254456089526284) (lf 123159932780588) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1990771) (lf 122610311200836) (lf 1990771) (lf 1990771)) (node (lf 3244363) (lf 945857086750343188) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2885804043) (lf 878297594512916496) (lf 91264028901414) (lf 2885804043)) (node (lf 11068532859376786292772) (lf 963853888912719896) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1745049) (lf 9298239993616737894484) (lf 1745049) (lf 1745049)) (node (lf 16846315739) (lf 91262686642184) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 107215269134380) (lf 115454224416816) (lf 12013723795)) (node (lf 169332575715348) (lf 837765192095219740) (lf 169332575715348) (lf 169332575715348)) (node (lf 843843) (lf 1062926485121654796) (lf 843843) (lf 843843)) (node (lf 17249050865) (lf 738667309266403340) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 981902379597906006) (lf 1098999263142838340) (lf 12550627475)) (node (lf 1581247) (lf 1135030262674980904) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 1004423674591936554) (lf 16846250155) (lf 16846250155)) (node (lf 3457325) (lf 1062926485121990668) (lf 3457325) (lf 3457325))) (node (node (lf 92370051022980) (lf 1116971880478507024) (lf 92370051022980) (lf 92370051022980)) (node (lf 1974417) (lf 1008908582789791790) (lf 1974417) (lf 1974417)) (node (lf 2007157) (lf 134148203995206) (lf 2007157) (lf 2007157)) (node (lf 3490135) (lf 9002920916466635718676) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 765702103586127908) (lf 1335431)) (node (lf 8486322021408760414342) (lf 9150422809263519252496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206032956583854226) (lf 1117015864568119342) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982748884) (lf 1062972122370768988) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3020005381) (lf 878307490654584856) (lf 101166478655530) (lf 3020005381)) (node (lf 26941189365801) (lf 1008908581313396760) (lf 26941189365801) (lf 26941189365801)) (node (lf 120410684874907) (lf 14965669896) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 134148203610120) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 954846693886673028) (lf 138551552344108) (lf 97863514751026) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 138553498501148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 1004423673115541524) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 8117333081340843999244) (lf 3211529) (lf 3211529))) (node (node (lf 778263) (lf 6198790635077291409424) (lf 1098993765584797778) (lf 778263)) (node (lf 11953940565910645915652) (lf 864793387331960876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211023) (lf 122607492431922) (lf 7584211023) (lf 7584211023)) (node (lf 3473719) (lf 9002758786880050085908) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 8707664933691781955620) (lf 2483200005)) (node (lf 101166412513444) (lf 9298122862643030704144) (lf 101166412513444) (lf 101166412513444)) (node (lf 134705007206611) (lf 1008919579114192960) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 909804095508938760) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956871) (lf 102265520603164) (lf 8707773023381373927466) (lf 9731956871)) (node (lf 35737416572945) (lf 9150539907251877609496) (lf 35737416572945) (lf 35737416572945)) (node (lf 68725718556701) (lf 129749620613128) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007711) (lf 990902974870536200) (lf 1007711) (lf 1007711))) (node (node (lf 14429642887) (lf 123158390063162) (lf 120958627840068) (lf 14429642887)) (node (lf 1116998273120665752) (lf 7084333443002902364200) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 7047274567) (lf 1004413778584485924) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 801717706465624076) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627507527822) (lf 864770297587531792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173196812426) (lf 123159127375916) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695729) (lf 12348883039) (lf 62129722695729) (lf 62129722695729)) (node (lf 3178821) (lf 81370840170516) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666164743) (lf 3441023) (lf 8117477209723059650596) (lf 22541666164743)) (node (lf 1053944578863022218) (lf 1080947480969052184) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101255893) (lf 1080987069696573518) (lf 15101255893) (lf 15101255893)) (node (lf 1153058410315284664) (lf 1098959680723648520) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731956877) (lf 954870334661230632) (lf 111063023042608) (lf 9731956877)) (node (lf 133603213598867) (lf 1080956277062172700) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843423) (lf 76972189843468) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 828743704692031500) (lf 1958111) (lf 1958111))) (node (node (lf 12416393365) (lf 123159128334414) (lf 120952453644356) (lf 12416393365)) (node (lf 138001260044443) (lf 9150512894450206359592) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315742795) (lf 1004413778718703654) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 1098955282677530636) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 9150341744470226436112) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 131956428636204) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332403) (lf 129757338239044) (lf 8255332403) (lf 8255332403)) (node (lf 3408207) (lf 1098979474081218580) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9597722763) (lf 927831143100301328) (lf 1062940778772693030) (lf 9597722763)) (node (lf 1433647) (lf 1116976278525018136) (lf 1433647) (lf 1433647)) (node (lf 1117015867253227672) (lf 1080987070501879898) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846119099) (lf 91266444738568) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 116559171977260) (lf 111057654333488) (lf 14161436819)) (node (lf 11437512784544503578662) (lf 1080959575597105180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1925349) (lf 1099000914021089292) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 738667311682322444) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698373275) (lf 1135024766928781398) (lf 111057654333510) (lf 14698373275)) (node (lf 1581121) (lf 819750793317302316) (lf 1581121) (lf 1581121)) (node (lf 62129722712109) (lf 122607492284464) (lf 62129722712109) (lf 62129722712109)) (node (lf 3457327) (lf 6272631656766815633428) (lf 3457327) (lf 3457327))) (node (node (lf 125355399856260) (lf 7084333429808762830864) (lf 125355399856260) (lf 125355399856260)) (node (lf 50033618231379) (lf 1008911881324724270) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121131109) (lf 1004423676739420234) (lf 8121131109) (lf 8121131109)) (node (lf 3440987) (lf 990873288862040084) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597579) (lf 3375473) (lf 101166076002340) (lf 1597579)) (node (lf 22542605918217) (lf 8043645186436697161744) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672045651) (lf 9298276001523035996206) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 134148204068959) (lf 8121147479) (lf 8121147479))) (node (node (lf 79174300680324) (lf 954870333587488792) (lf 93465468076074) (lf 79174300680324)) (node (lf 35737416622121) (lf 8043645190834743672856) (lf 35737416622121) (lf 35737416622121)) (node (lf 8191345281055680184474) (lf 6375899144) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050845) (lf 1062947375842476040) (lf 17249050845) (lf 17249050845))) (node (node (lf 1677910035) (lf 123158389964846) (lf 1098976173398474802) (lf 1677910035)) (node (lf 101717107875993) (lf 837761893560320040) (lf 101717107875993) (lf 101717107875993)) (node (lf 7315693637) (lf 1062972117538930708) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 801717702841729036) (lf 3408145) (lf 3408145))) (node (node (lf 1319063) (lf 6862873421732043227152) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 1116994970222805036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 122607492726834) (lf 16175194343) (lf 16175194343)) (node (lf 3391803) (lf 765693305077186580) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 1062950678135930916) (lf 11074117765)) (node (lf 12349415588) (lf 1080987065535823888) (lf 12349415588) (lf 12349415588)) (node (lf 14832803989) (lf 1008923977160769600) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259515496) (lf 1098955282677071880) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11745222791) (lf 113262784528412) (lf 1098971775352242218) (lf 11745222791)) (node (lf 91880723694654925561987088) (lf 1008926173499703320) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 139103053766869) (lf 666609717040283660) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138689183988937637950) (lf 1098993765584617480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13745439023113) (lf 927848738507571264) (lf 129754720993350) (lf 13745439023113)) (node (lf 67623924949019) (lf 9150368779262130241576) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577781927) (lf 1004423674189283364) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 101164465569804) (lf 3490077) (lf 3490077))) (node (node (lf 4362346525) (lf 123154966216720) (lf 4362346525) (lf 4362346525)) (node (lf 5033730061) (lf 963886874261880876) (lf 5033730061) (lf 5033730061)) (node (lf 111225898279995991999184944) (lf 134155385372788) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3293509) (lf 801722102230433812) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061023700435124228) (lf 89619861569552) (lf 9002956954059747770404) (lf 9740061023700435124228)) (node (lf 59926672416811) (lf 1008898685708599320) (lf 59926672416811) (lf 59926672416811)) (node (lf 16711950551) (lf 9150548947436481200212) (lf 16711950551) (lf 16711950551)) (node (lf 8389615675) (lf 801730896981164040) (lf 8389615675) (lf 8389615675))) (node (node (lf 1812111379) (lf 123158389915688) (lf 134152767569968) (lf 1812111379)) (node (lf 1089973376418857106) (lf 105557411594268) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1843421) (lf 909804096918732812) (lf 1843421) (lf 1843421)) (node (lf 2105473) (lf 8117234002149041668108) (lf 2105473) (lf 2105473))) (node (node (lf 1946378259) (lf 963886881576763476) (lf 111057654333508) (lf 1946378259)) (node (lf 16913006778) (lf 9298113868637915480104) (lf 16913006778) (lf 16913006778)) (node (lf 7181262891) (lf 1062972118746890278) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 909804097522712588) (lf 3424553) (lf 3424553))) (node (node (lf 1400995) (lf 837748699420786704) (lf 1400995) (lf 1400995)) (node (lf 1071978770998050958) (lf 1135039055815114796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 122609103093830) (lf 16443662547) (lf 16443662547)) (node (lf 3539279) (lf 990873288056537108) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11476787339) (lf 981891930814890000) (lf 1062950678270148646) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 7084333434206809341976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 67626072694811) (lf 1117024664016584816) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227619436) (lf 93463186325512) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1946361877) (lf 119859854393388) (lf 1062964968028782640) (lf 1946361877)) (node (lf 101717107957911) (lf 123157785034780) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925351) (lf 122605479002132) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 6567788564747913576460) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127537679366701088780) (lf 1117012567442522202) (lf 1099008059235991622) (lf 85837127537679366701088780)) (node (lf 11806492703664705503264) (lf 123156979630124) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7584194605) (lf 14965850160) (lf 7584194605) (lf 7584194605)) (node (lf 3244337) (lf 7453223277486374420500) (lf 3244337) (lf 3244337))) (node (node (lf 88859811084653856798556166) (lf 8855220860888101011472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020456222141603906) (lf 9150512897748741242926) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 1062972121162809418) (lf 139104933028083) (lf 139104933028083)) (node (lf 3514795) (lf 1098959680724336660) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p39686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x952129c1df04a5127626c849c87730e4c1dc43b387260eca1d8c3930761185e0f0861686230dcc188431586e60c5218bc373062d10461ca841086b30dc41ac421783ba085a109c1dd042508660ee821884af077c12b51af80fe46ba16cc1e105b10b760f082dc88330e5420c4413872a104a108c1dd0421115626d8454861f0dcc187431386e60c4a170c1e105c10b6e0f082da85bf078416f425983be09621dac39307690ede1c983b6882f0e5420b44a589b21292250c4d90941127e26c849e89471364251432386464a9a962c52b244549fe1ca927ea4df077c93741f58a5a07d2900c1e12401477e1b991de8e5f20dc39752c3832605f2148c211042e14f414847458e8a066a960c039072d4afe2208610a57b11bc30852bb8a02183a3afc8370ebd4ae63cc87ef8ffe1fba3cac8370f294ade02881b6a11b168c2e64f919f22423295ac43f02294ace2c285870a214ac60ba811aa55f1b7414581b6a55b02fc05e8024872f0e2c1cb52ab802213ec05252a98a06006410a52a786e618ac0978312a1070ab41578a22882b0e5420a4f91a54e3e442179082a54f109c2118f8ea54b0dd405c91d0a547109c8b25167885e109c8b352a182ea02d40db47418f6a1d0294fc16b0cc60fdc242529d838e056a93cd279208e3dec2109048a537167c2ce8510906b20dc41a5299987a31041fb8c44a52f0ef41e58f62a52b3fec8b7842523294a4e36186cb0d5110562f58414a11b3e5c846842521114a466918e0f084a376a947d0ed1f761094880441581ee1052946c4b516294a2e377920724fa1442944c3930ae21442943c19d034e056a3b4c7a70ed14a160d281b102b54a0e0768416a503136c26b8476a4ff136426d8410a4fb14fc29e86dca4f70e540768414a4f349e47c0841d1f0549e6215842520b9481e3779206a4ef0e5420a52758a6e01342a6806124e7204c38cc7fd0e3149c60558280a4df15c40438256a4db1b842fa868085270dd414941f783b614b40fb526b8a321532934c1d700d60912933c5ab0b4e1442930c1d700d6092a1c3c6ff070d3d367a692611ea20ef47b552619e9a49841dd8f54a4cb14641cb526383b608d41898218a4c30f047a6cf611eba0f1c7a6525f80820442783c22f04463c1a92ece791d2a0894763525b8dc61a0292cd06f044e43a292bc3710bba17841ac525587860efc8b6525383ae01d4125524d83b649323dfc7fd0f7d4946296860ea49f00fc0f7524d807e07da925c4412493055c08a52478a521a8c30752458d4a490e21e86108e531e9c3944ebd9d7a3b142118eaea4830f1c1e48e3ca47f48fc21684211d7d48fe75e84271d8919e627f85010cf148f627b84f90cf148ee0858180a47316641b682a9015609fa91bc845108e208291ac5990afa170a919c6e506f948c63b1874ca45f487437686dca45b01d4124522b8afe48a62bd8bda83eb076c02081f4a44f489c292852122e9489e826851d209d489607b841885f30dac17c47178e2e1ee2911c03f0149488603e83b2a43f1ea43b9c8530ee53e2e7bc821f1f151ce642387388f871f0c3ea521d8cd2199c28841f38ad216ba052c1db03e50286050800b014908560ee8214a43701f41da521986de1be418e8386a42f0dbc1c352158326034a909c163090d484603e83b6a41f19bc20584a0a41b00f48e18024a417198c0b58342a4130dc433a92078b3a1b72902c4d906e219dc36e5203839e0e1a900c5eb01ee0b728ffc0b923fb072c06d51fb8bb614443138612a3f314ec02783a0a3ef07ac8fac05f23e71d3c38bc83f0e2d47c63db880d072e17e42a651ef8cda1b728f6c6ef0d5147ae3f588530e5547a611681eaa3cf1c143db51e58d4e04d28f1c22b04b607aa8f0c34d036d1eee3dd8819905e20628efc63502720c4a8eec4fd09f20d1c16f51db8bd219dc16f51d98246187c0a4864523af1cc43ff8838a3ab110408a51d38342067c14986d1062947462d18292a39f0dac090862105f619143c888531061046e33584a0822b046c0068114a39b473413482671c794736714826b1cd5472e03d809aa38b0e4c8e251c9a38e054c08851c7a38606dc0a68110a38b15c404383b4a38703a407381b6a377076c11a81ee8eaf46ec3ab51c186ea0a428dfc4dd0b5a0f7a8a0c1e122811d7629691728e271c4c3ae47cb8ffa1f2a3e1c853103d1c1638287c2a37b1f0c8ddc83d10191f4e39e88270fa51d8e41e87628fcf0f04873470d8e1a1f9a407c537073d1c26384880e8f0b1c343c247c58e121f128dcc52b22e10a361ba828ca36f1dbc413873ca36b055c0884723907a1d5a2c9c1db03ed163e4138722826f04cc09b8024826b164c27b858e826304d40988024825704b4095802486ff0d9c1bf461781d60b72308c61709f21842850d1b31e1a09b485051b384d2099c12d8f1aa3633ba48158265201546be0ee828504a146b6835902d04d63bea8d5c26d04d23cc28a0c0eb0bc20b72899d133226e0efc8a0513387860f248995145a35645141e59132a3570f141df913aa353077400c85030431469e17e833083d7074c0f551a583ba140416a8218924324844a5887505522462490d1a512420a9444351a5854e0af443746c98d921b1c8d1c05100a606da8d0c03d0231467e8cf91a1005200b476651a1a33e39040198e26a33f00ac01880371c51) (ReplayFast.packedGroup 6 0x2ba42bd80951e5d4e062bd80931e5d4d7e58a867b0af6024c9af937f814204d4797537d82924dee3988798a5f34be40c3535d8596197c0b0834326ba06029bcc2e51d2d4dde1b7867b148a2c640de8093097231fc1c380a1026a2f742c08cf119de3cbc1568b71064a0c645648c2d01fe04840c38ee30e761cdc08a872f028603243888f6b0976058c63d53758bd21282098c28d049a04c29b9c2d325594dc6165920aa6df1e24396480b85760ad4597479b85f21e6c405536d815a02ac5ff536b852608141078332a6d34ab4149535b81820a4a91cc24324724d6c1a253678bc2491a9b2c62305f14d8e00a8110a5a74b4c0be47df8e861f7a98cd31902854d5618c92170d861b149aa53618e82060a9afc2b517b14d7639f87a4a6b71e7c3ba484f82c2197c4278182a6b31cbc39a4a3d8cba28f29abc7410d014d4e101828f051a1b449a9535584060a4c9a9c1af06294b1e06092c6a6a31c243dc534f810e09529a6c4f70a0e184a9a5c52d03e14d260f781f1001613dc12a53478a56164a965d2cb07a905fe080817ea68b0dfc0c1873f0f614d0e05680d2a62b4c541cb5341815a1c9a99fc57b264d4cf618482dc8faf1fd43eb533b9e563c8c1dd8f26a6731f541ea5337877e43aa99ac62d0db94cce1d293318b360f522f2c5e50db94cbe2cd827ea65b01042c9532b8e121d3a994d32907920f0c8715329a1ce0efc87a53278156166439352cba596034a992c56704a54c8e41687aaa6430714158809525fd4c7e1218344a63b1bfc985531b851a0a4c2d38256a6331cbc390531783264bfa98ac7550f814c4e3b9871ca623071c982930f835e056a243c663074a121a986c67709494c2e0e48325242d4c260808144a60f1294251840909994c160e380daa5bf165c96f5303801a0b72980c03d01394bfe1bf92e501a50b5e338816f05ae0d6297ec599054e4ba497dd2d70b851e9e2bd86e30972058c32e83a50d061e9c24352f98e761cbc0a252f78e721d12427c6830e831d0442752af83064abc06952f582d6121a979c25506b1485690a8182a5e3048c0a452ef8a5607c2976c59707a91e9e3d3884ca5d7102408d52cf8cbe21442cc8243103e1dcc3ce92cf04fd171e0bb8677094517062e386af0b814ba60df92e78dd60dfa972c7250f614b8e05c91c0a5c302e496452df815a0f5296ec8250b894b6e03e80a2a5b319ac25152d78f6620aa96ac0990afe09d2969c7390e594b4639887b0a59f064c1a252cd8b224232242c1630cba0fdc24252cb8faa1c72964c5a323814b1e2d691c0a563166c14052af8b1e1cf2950c70d0f7948de91b8682a53f089c814528b86de0e1a938c7bf0e8d49963b48748a4c7048c0a25255a1ba434c1e58f20a46b1c3c3a352338392485a393c0d30b861c9c415522d8cba1ffa909d0210a4640b2903c4231f59480e796910904ca427a8f8d1cb0136478e05e828ca3a7168c147508381ee17ac16f485b8e5e052242cc1dd2515215e29191f090ab0dd49574853a4c60852148c1dd052121463719234908f0aac841484589b24a82420c4d1253d20fe1e29254907b00bc93248378cd2481a417c36d24e1209e1b39232901f157c91647ff89a2484a3fec1a323a51bee37d92028ff30e3440747b58a36478a13fc36d04fd091e0eb82468497075c125424983ae09221d7c38f075d0e6e1c6839a87430e341d042fb86d60bea100c1d5040107fe0ea81fe85030db414042f786d60bda17ac36b05e90a0e1b6828284fb0db413e424583ae0912168c1d905a10df61b3837c86f70d9c1bd437986ce0de2201c39108050e761c6839c873f0e341cf43ff87220ffa203c391080d10061c8840089071344241448789a2121a1eac4d507a91d0e3da87428f671ed43d9479b8f6a1e6a3c7c7b50f1d1dc63da87708ec31ed43b047338f6a1cca393c7b50e4d066e3ff819a8e7f1ffc39f47dd8ffe1f723d3c7ff0ff11c963ff87248e631ffc39840078f4e001a3c1c7a70f051d563d387548e371e9c38d470f8ffa1c3a3f4c7fd0fd1209641388248fb7209c3ed4777904e1dda3b7c8270edd1e2e41b878a8fdb20dc3f6482d908e21123fac8470fe91e7e423879e8f13211c3c4476b908e1daa402c85310091c4642987108fe7214c3f947eb90a61faa3eac8530fa91e76429879c8f23214c3c8481d903a20b2332c82f0cc905b6417816c8f9f20bc3e7477f905e1dfa3bec83f0ef91d2e41e874a8e0720f438147e1907a1f8235fc8590d7d202e42d86be9013215435f480790ae1afa402c8510d7d1996420866489e7201c2794803900a13ca400c80309e51d2e40084f28e93202c2794747901213ca0cdc74903351d0e3a5819a8e6b1d1c0cd47118e86066a0b6c73502d9001e38880068e1f1c3c003470b8e16001a383c707000d1c0e381800686830da41a0434386d20d0a1a2c369068912262688488890b1344242444b89a6112a226c4d308990f4e26a83d287af13541eb440587221012953c4d92561046e26c811a870f073c1c3528983be4a22941c3952505493e0ed924ea4a7157c929522187264882912c5eb244948461c99210a3b707848ed520b86d2482a90dc393243547e61c691f8a41f136490751d186ea47428ddc04123750a3e1ba828e852b0dd414a41ef83b607ba0f8c1db03e10f7e26e83de84a3077c128425583be)) (q (ReplayFast.packedGroup 6 0x4cbaa72c4d909ae1312a71c4d909ba4884a678ced0796387296ed2dd06fd4f0633193c126e15386375837aa5bb4b743d754df80f6159c09a835b04ad4c8e9918680a6831f0438d93412859537613c81fea9b703b420c533ba67633b2a6cc6a10985534626d84d929a1535e075925ea9ab177c93f54d181da104a9a2c39524494cee99d821b25de33141158ccca677535428c94d1299e1edc3e087b926761c8c3f0871b0e1233a49a294d70c72335466094d919ee536c1748cc4a9b714ac0f88235199a322c66385390096521e2a5948700bd536626c84dd0d46491c92286110a0e177c2f08ce908363394668948b08f20ec467053418f721c243e0871b0f6e1c1429b94a7009a152c02f8597056a07049a054d7887e532aa6ac03b0072331466094d38a564cb2a68d4cf267633a4a65841b087e0e5c01c8cc0a99f136426e94cd8aca0ec2a65c4d709b21a9c2615345a7ea337299dc3bb0792338298bc4b9012606f437182bd262e4d12994d329267553260e48329242d08e60ee81db047147be37791eea98f0c7c18a545981e25162a62c22f283d530e02781fe8f3718843cd54c1842e39e2a5fc79f0685392672482e505ce3902724ce4905d2397aa5ec34724dd52ee1a382fd05b152e61a38256a8db1594a3654b78cd61272a5ac5670b2152ce2b3858ca96315941da54af8ae20edaa56c159295705440db54a9868e0b7aa53c537009a0e7aa52c2fd042d528e29c9376a94314dc2a6549f85fa0b72a4ec6352745526e019802d1c691d660ff82c30efe1d62a4cc03d292f0464a4ac01b01454a0e2459282a9271ba41be9491a8fe1902a47c653248952360df9344a91703942ec8404a91314a430a5487855207faa42c6530c25520e3298610a9031ba4320837f28ff1ecc41d547d887e4922a3dc6a50c2151e627b85070c1951de23c8404a8eb1c4c3e05473801a51c600d809ca8df4a84201546d8d4e1642a35c04b28b551a62bd8726a8cf09b40f5546580be49cc2a554638e0a20342a5546185360ac45fc545f8a6e152aa2ec5df24ed1c5e38b8396a62b00ec98a81eaa8b700bc1cb871700bd51662199276a8af1f2c3a354558abe4994929545389ea4932a28c2190012164aa27c4ff0b2151361b8837306ea505e129941704a1512e1f58ba8a8930dd41b7944796360a94590544589fe1622a21c4df07e551062838588a87f048c9d0943da3ae0512a1dc2bd05522fd2a1cc5b10a9550de2b2921aa86b14a4350860ca867119c1f9543189161042a17c4410d461842a16c04d00c150ae2c494298a0e183aa13c009002a045aa12c2db05b21404a11c01504314b2e01783cb077a4b2aa10c2b50e4d4b2e29b804d0e9a1d4c3a787050e321c243fc806100be152c0e080ad0b6e16cc965541f8b6e152aa0ed32b0a95506e2ac874aa3e747cc0f5541989aa02cc0cd47078f8a1c1aa0bc4ff282b004c10c54138aca4842a08c01301390e6e29b839aa81f122c908540d8e620512a05c0f70bd60b82a04c5650b114fe61b8837527f1501e1b88375264950162f082daa80714ac926540186e20dbc1ae53ff808207da9fec4df09994fee3298330a7f301ec12853f78a6e01341d053f58a6e49aa9f9c0ed022d4fc616d82d927df13e400680a4a7db177c94153eb86d2197c40253e98f221ea29f3c6eb038a0af497f53e583be0774147440f881e11529f1c6fd26154f861fb83a5095246029efc6f50b9917962f485e4a7bb188416582f6a7b7197c34153d9812606f40c153d78c06182c933533181664cc29eac6c30da217329e9c61f024611329e8c1770cee12829e7c0b5016e00929e6d2e506fd4f2e3198316a793188c09482faa78f072c9ddc32727754f16091861f08954f0e3ca87a0a7831e7c40453bfa2123b1c1149066a77b149c1cb53bb8df2485a9dcd3b9277640f411490daa77708bc116901ea7733a2c752822b1cc1483603d81df24194eae03d80a2a4574eac9158bd6a76f04849dac62105f54ece9d9826d04d640a29d9cf2d04d23bda9d8d3b11e4209a477653b184da09ac80f53af9e92099c81f53ada0ce44241338f6ea75748ac2c08c80a75310dc25253a78f2a0bd29d2c57d0d0d4e8e09c8454a743187c320539f8242048c5c6539d9e9a20fc8ae83cb230d03c607a80f1036d4e6e2bd8b30a73309ac8315397963202645ee539595aa2b941578b12a727002400980a2a723070c413533d86e60c6437d51a5a34a4cf29b2c12926c94e3e09d81b6a71b01ec9c5c56704a94e2615680911dd14e1e0b184ab247548e63319238a67f06f43718093267d48560de87250e7e48529c2c1290c46066c3cc82f8841f02fc1078292a70305841b481bd270205f406380cb0e6a1cbc0a153818e761cdc39787110192050a9bad37502e20b629bfc5290c1d4dde0258200a6b716b49ad5375a4024dd416d4bd38ade095a583c3f3147b4b1c06085ad24de0f7a1c3c387144a313451e8a25160e3134049857b0cf64dfa51ec2b517590e1e33d836f26ee1b8c5e989c30af612e45208387014204d44f7809926fe3dac15789d7064a26a407f81bb030e3b8c39f8115109a12ec51e8682a6bf03fc0dd818097a74ddc371836f0cf64d7c1c380a1026a4e0415a880b15d20c942bd8093037a29dc07f8ee3022a12e47b581870e7e12ec4268bd3270719743415381a702) (q (ReplayFast.packedGroup 6 0x194ca81802f190e14d427384ed09ae136c26794d508ee378c09e842501c60e5c3db87c10fc21ca438d8403080a04340b18049043608b49a5950c8093019403081bd0092011c659844caa4314dc6d654f9885e10946f894d51bc553be149938ca97333040ab94b8a9cb012c03081ff29b31c8c38a54d1844208b464a54b9998203aca5c94cb807a0442a5ccd71182550be28384f90b21506e025854d0eae07fa99dc07b297146d607591b4a53301ec12a4cfb99f636c4687c6531a1d46ee115822d192d38766608e1d08ea475270ed42f1981347e38d87cc9a1f055c220928099f710eca684cc1947635c40588cc119f24a6468f8cfb237533fe17e82da99f7146c683803b1a1e1ee438487c10eaa14a470e8cfb0f6a33fa687c4d92826343c1cb83bb0836536468b51bb9a4646ec26c8d7119824a6468f94131a1e0e3c0588a3b19f2146c0e995051a0e00eca0d84f709f2532c1cb87b726761d2aa65c41b084649fc689541b99f200ec69191bb09b2504c687851b28360e5c1dd841b2996345aa0dc4d92826343c1c7851b03a654143db87b90e961c242af8cfb1c3b146ca8285671c3a50e42c6533b8abe33ec03d825705ca0d1c68052999ae2330426c84dd25320ef468352f389b2137403e83b8a53348846874a3b8cfa28ec94c94031a3d4a6633e8d070cfa137451d84d924420ef468751bb89b613642e885d31a264d146804cc989ae1364a7c467d8cfa135c26c84c5087e19f251dc67d1ae2330421f92491475318e0758118947733746098cf301621b5c36381a5242e173466685b70a6e1454a878ce5072206d426d81a509b2322c06d804d298a203438283a118c61b3c21f8cc9253228eca7682b119c2155c484874a98c7543c67284d90ba233dc1fd83f90886318a609d33b19b11b3e0eb8515283519f636786c729ca5484a77952129ca35c460995230cfa1b5c36781b50d8e06b4926924f23760a4c1b2836309ee13e4985831924be185c00d92f28cfb33a4679867d27fe33daa91c6c7034a485c1b254db85ba0d62609d52129ca304a63ec14525a20df2609c6d70d8e17340588c131af231f42db8dbc98fb135c6404c13808207dc36b81b523764cb40f782930a2613dc27c821b29b6304c70b8d891c32356c6e78caf1c0e16dc025842317be307414d945a982706d436b829309ae136426e83b12a46304c9158dff08f23832609cbd518fa0a7460955239b060f046c65521a9ca35c426c84dd1982347c68b92210782343aa72cd7129a6500c660548b886653526b8d48b299e35c4a7283cb1a0d547e21b94d4a9cb35c4a729520a9ef10fc262541f8bf231ba6b8d48b1a3e35c46a284d909ba0ec427b932c9ae3522c058951f2a46507c68f92611ae253dc70652618a6e37b26b8d52729da35c428d81d309b2137493085530761549ea768d7100661d348f48cb8aa4b006c088526187221d8c3a592610bb2174419c8da31bf63892a0fd41f079635f2a91d48b29da507c6b24d7184da09846b8551fa99e522aa0fd48b299e02c4a8c874f0e1208ac28d951f2a0a507c68f551fa9ca547ca90c3cb079a373aa8fce170792375aa72c43f29c9547606283f2aa3703ac08855198066146c133822b03d528ee26d84d91475545e9a88396aa170fdc5e8548baa165394a45550ba91610fca8555158a72012c11381fe947728b451d83f7146947a628d91e8aa27135c26c844329d154462b38256aa1f10e4a68550d8a6e34d2a85cd0f077e341aa82c5371a15522ea4583c92a09377e29b8ddeaa1308bc6c347df8fbe0f52a83c519045a1532a06d40d0f1954161e18dc6aa0714dc6e154db89b61364a6d54ffa9fe381aa7ec4d709ba516c2a594e7818a16c41f9548ba91637daa71c5371bcd522e1df8dce9c43159c2c54e1d845633fa709c479291537ee2f08dd381d60b7a556c5290d4652d2058c0b1155a10f4a7e4db98d461852556c0b1155a04f426b84db08ee194c6dc4d1b8cf6130a676c04f0a760e7a058c4d709b2374ca718dfb0776384c2628dd329c637ec1df8ced01623874710950329ce346aa81cdd329c637ec1dd843f1c25540621f84c299671fb439a4aad996637ec55683bd1ba553fe21a94d0a9f713dc12b544f89ea513aa73c2e929cd2ab65568e1d29f6532c70954fda9f6384aa6cc4d709b25362a7dccb31bf60eec6e94aad88de2ab2a7ac6a1087a53d2a7cc6a7099153de26d84d909ba0ecc1d8801b0a0e1062659c4d909ba32cc9108cec90a7004c42954f589ae136426154ed89b213740438571077153a635284c69b3f178416f4cb39966533c70e4cb38796374a556c4d91966135c556867b09912ab65568e1d1ba602c6a7183bd1bf502be05780b10e052b0641a8644955b136426e94cf1bf6367c56083a51559367e3538cb29b1714b49264cb39c26135c26c8cb329d135061a3835e9967384c36781b50d8e06946cf8d1b29da3504a7a86a9280633b46c580db196605ec0658994a9eb53b46a08e130d4614b470e924d079a33b2a76ce1329ea1a8ca768e1ca9eb367c68d82e91c4153c626d84d9268953b61e38dd29b3f4754a788d411c4253b4676803d022203ac1728d9ea9db53c46a084d729da29caa79c34706b953c636786c729a653be9ff86a8a9db099c6c554eb958e17d456254e994aa2afc2588ac6a9cf500c6a0532f8166) (ReplayFast.packedGroup 6 0x38c2f784cf0db63214649804d294e50b41d0945b0b2e04fc0a08449274202b4418883b0e86201423f85d508091b6e2a284c68b6b135ca1680ff15a913b608680690a32522c2f7804919ca35c401880a9072e1edc3e087b90e0a1c6c38484ed0a9a152c3738cab009a50b41d093c527421fac41844eda9165424655410d80d2043427680390152522c2da8cab0a320e5c3dc87090092013411794fc8b6b522c6c344ed99f63302086c10d09da330470e8d0f1b7913b6276810d0db61ca42da8d448e5313b43948c5f29ea34fa62fc4d928260eec69b4729821a13b48dd86db8072146405483970f721c2404480490a9a152c31c85b10c7a01a40248519007202a41cb87b90e1215342a586e70f821d546a281eb268232e231ec529248e1a8ca2045b584563632276c10d098e00fc27694031b7913b629685b4821b131c276810d0a5a00fc2dac235014904362768d0f198200e4034851901520e5c3dc87090f821ca43db87e101c6194c263838d009249142da810d027a18f42a5821b06660bf43698d3f1a52384c0ec85d91a6e1d2c2a992f28da708ac1718d768c7b16dc1e38d888b6b15cc36b86c70b9a00e428c83970f821c6c07f863d0b6e349c8dd85b48c7b135c561846f18cd13b627685339af208bc64e44ed8a3201242768a3b015218f2276c0690a32012429984ed198218f601c83970f721c242a585b71af113b631e83c709d918f62208519009200ec1cb87c10f721c6c3aa870903d615341348639250204f42dad42d192d14ce054841d1982544c6da44edaa2634fa263c4c71ae228ec6608cc71a4a00f42768d6305ca35348da8d4e89db343c6a744c780d202a46a9851909da0e5c3e0871b0da618f46b184c70b9e329429986390c2614b46928c9529a250b2299c0a9098e18f46b186d30b6a356426d84d9190e317c1fd8c64898f02a46a984ed0a320e5c3db87e10a6616d46ac84050da61f0439484d709b2329408684af0db6131c6ad4ca58c7a358c369813d2502321e3298d4e8db702a46a984ed0a320e5c3db87e10a6616d46ac84050c7a358c25786a51ab518f60548d5309da14641cb87b70fc216d46ac85330ba21014174863d1a4a1b6c6ab84791ab61a9c1de8d5e8c7b354c369863c8db702a40348d5309da14641cb87b7071a012426c84dd29da352c0eb86cf0e96357c2a9852b0772002c2c9463d89ae136426e84c30c7a356a369c0a91aa613b428c83970f721c2402486d31ab610f46b186db1abe0ba469292ef0d4e086ca1c81348db716d46ac80a91aa613b428c83970f6e1b4c6ad843d1ac6174436d83bd1aad1b6e034838d009253b4a678d4b0d9e357a369cd5309b2137431ec3bb1aae533c9108d5f079a331a2dac4db09b20e549128d4d0c7a53542da463d89b613641ca92251a9a10cc2dac2e71ac514ce26d84d901c603846ac93451a9913b601c803b1476349202bc2fd0db606d402b40a980d202a427681070a66106ca6a842b084a381ca478db08a67106ca6a80370a36372c6508421045a49d46e78639248913b605484ed05d2376a276c0a901f6136c26c842f25220e5491284ec815314cc2da80a91a6210bc6a440a9883603ec26d84d901521b4c21792910c7a358a369c41b09b613646a98dcb0c7b08d420993ef24fd02a620d80fb015116d6299841b29aa34ec6ac8db10a8b14b411a81f08a67109421084271bb6373ca478da889e314b4a4244ef9a9213b61718da488f71f2c3a940a98d8e135c26d86d3250a195c23b406980d214646e140699b860e2c23d841b194a20f43dc870900d234d40248d55015236b223dc0691a6a28ec23d94f91b8511ee6e1838b194a20f43dc87090092135c26d847b08ee18e4935822f1afd11ee1c58ca5107a1ee43848d5500d234d451d80fb00924a14054c23525de02a2034c0691be235fc6528049089a37b417282e91b3252e46d6444d805a146ca628269102a1d548f4406980d233046878dac80d301a46f1844d084a370a226c44d05c63662226cca51b5a194c0348de30722146c02485e11b8620f43dc8709248e02a66bf94c51bd901be918925280d301a4a458df080d3136c26c8395244a0b946cc4057868e0a42024c537194a14dca90806f1be201246b88a3b19823374a868157007a0b94a8d8d98809314dc0378df12a0600bc643853509ce13b426b84cf09b210bc17383970f6e1f043de87e10e521c6c40e8d9929e2378c02b80e3080604342028163009215142fe867b09621324a7140578a6e01bc6f882e71b3253c46f19503005e139c21783970f6e1f8427680fd080a050429b950300de37c421782e92a1a03f40348c87027e133c29a84ed005e139c1cb87b70fc20b9c6cc94f11bc6100c22687f10e861fb43dc87090a6613bc278816908fa11fc3818ddf100e533c02b863d24c216d42a84069805e139c1cb87b70a6e13bc27880470e0602a4034945b19ba086c927406faa4214dca81802f190e14d427384ed09de13c42678d0f2a0a32cc20d843d08660e5ca718de30f6e038c3f08403080a11e423d8ddf29da548c0a0813f089a1fc43a180470e0601bc6b55523aa4614dc65984331bc610f4a7184ed08365484687950501c6540c01784e7072e1edc3f0840508f6100c3e0871b0e52194c643853509ae133c08680490a8a2b12a91c46f196714dca908d0f2a0a)))) (q (q (ReplayFast.packedGroup 6 0x551e1c38be0aa8b07b411a953589ee13d4a9a5543979217d45e3553da8e20442a7ec329046a14b427b84f50da254dca7e953d2a834e94a9fd43901724c1406d8331033e53cc18b553d8d9a1b14a9782770b5a5414a9d82bd13de17d42fc8baf2a722792a9dd52f0b5a1b343628bad0bea17e45d78ba32a731aa426083f2a9fb0ca411a84f709ea0c8419594fd274a16ec05c80db037207345d4837d0f5a1cbc5728a73171e03fc0908c94a9fb14b436285bb0d9a54bc13b950529fa2ebc354953913c227744cc812103860df43d6872f028a041c2a284c113c954e615e8a69256a2b7c07f8e5501963b8aa9bc32903da08d427b84f5014254d6a9593a4aa67048407f953183764be2a97d52f05520a9c4f0552f96f20af44ed552d814254ae9d59438aa5317541b24baf975e0af44f855218cf60d92a84c0f10831461e1d29186a9fb11b4a7e82bd0bf62792a7ec5fb1745506e8498ecb0a72506a194c52d09ea4b2c92781ef001253f41c08329042a5434a904329865213d429692cb249e07bc00494fd0702003400584f909ee1b3436286d104ee47fca938b2f2a125164354835b04ae0b7ca949505263617e40d78b25062e11bc19955298b5a1b6436686d70d8a1b441458291060621540bc84bd07e5549e15d854913dd542659789c70bea3dcc0658eca865313d429692cb249e07bc00494fd07020c7419482172a1a2c7452c81212a4216b48ff95091646271ca2c84d506b62b3458f952381fe4e02a90c4f709ea16bc58d82a9138e546605d80daaa1309dca849504aa1b08bc92e55098bf611b45925505a2ea424c7b98ecb044a032c9b354fda90e53f415382b9163602e4a81c0db039a2caaa7ecb21045e3b2c72a925d29f30b9ca528e9ea9eb04e410183149aff080c6bf54e3820e2b82a68c3d92389532615d89aea98f13dc27a86d92746036c64e80b90b5d531697e83bd20b152e63108644a947528c82483c12089528e1de83c720ad526e0718702a9170ac41568b4ea90f521c4f082b9138d521e15d82bd164151de217945aa8cf42441118ec8a8b32cc415d89f0a8ab2eaca20c57b175d208e2de8645106a208aa1cc0b9051950661528b80a7e30a1c2d753efa7de41141e28eeea7df0f2c1de8ef2a5031e4494053ed95ba0a9c56f53ad8bf617e45f053a587ca16ba9d1c19d0352036a972c3e525c94e168ba918f077e3dca8f1c5af23c60ed29b5c0ef05b94d9e017933380965454a6c805ea64f032c4e352ff965a16045b952fd87b2486a979c277050e203c80c52e584ee16ba93ac4f709ea49d2965c04103dd4a1615b8baaa50320c4320527f80961edc3e087b90e461c6c3849486a4eb0a1c10a926b80260952930c28704a50b8627c84f505fa529400a82e090af0e2c42b5253a9165162918c38f28a948962699384a43f02fc9b551ef85524c9a8f4c1c525fd20be0e2882ea3771454a6251b58a3e4b2a8d2c05323493fde9d993ac9f871b8c9d24d6b8dd64bf26afcd6b1abd32ce0798cb29f7f00cca33444d884211326f6c5192581378e1b891ee9bbf0db4a0c4db181664cca243c16b090d1216255848490a30a744284d5784ca355a6d6c6fd242d228e31a88a29b4b00b48f44d99844e528a6bfc12f298d35e601d949a881f18b4207483d871620f2407c1d7101d1bee1b786fa8cfb03ec33e4d5d88764fb2263c4c71ab935d605681c5104e4b940684d6b85420a6c4674d5f90c60a5c4344d59801e004494d4d5780d635562ac82489aa7122c1db4d4fa63609426a6d1c30231352e31082f89a8b01ec03b91c09a1f006c00680d9013933ee36886cd0bda4a6a417c2a506f2487c4174ce5885210bc7fb4cdd998a412a666c53903fd331e66382e505c63f9a663cfbf05d2447a662ccc5225a0ba47e14cc585ca0b8c7ff412da4fa085c09692b6996706b40d58ca58bca0b7a64ec4dd017606da64ac1c30289321e22592b926c9228e21993a2914322844518510990b06fc0e281c313292c06580810b01fe2a6a580ca51020e2c0254fca9b153a2a7c62f8a5098cb07045204c5f87ee12ac7f8474385960bba2d2c5a50a211ca62be86e30b851b6e0428493076d1b4e03d82568bab1b1436686a88b6b1be4a64454585660af44f5453386b64fc2276ce0329da35d2267c23525dd11fe17482e71a5111360719476821b17341f940a9906a190202bc057021a375c70e8057021a375c29480a91a621a8c1718da91b2e194c224c5e10c1d043602b80a91a620124650844d1af902a602b84c70a8a36a202bc4c70152086c08680571a1e33049a586d31a4e08bc64940578bc20bf416e82db002a015a086c5330153043428c8449007611fc66a8d7101520e5c3e087552a3235e223fc4490076043428c86531a1e330405483970f821d54171847f1916519c64c9367197111fe224803b0a3201a46878cc101520e5c3e0875500921ee4384854b03d61edc27680e303a604341c6804d28b61c0c15a808b1999112608680690a32131c2248cc519aa28ec11a80a90072322c1cb87c10e3616d2224c0691ae202a42248c9d009214646b88031072e1ee4384854d0a961b9c31c87b70e0a03ec2f7804d294e4a141d0945b0b2e4a049d080ad087a20e46da87dd07860f52224c069009214646b8803101520e5c3dc87090a9a152c37387c10e361edc3f0870509da) (q (ReplayFast.packedGroup 6 0x13e4296924f03de0034a3394c7138e0a8c4ed85ad293217e4a1989e4a93314b43ae83cb1ee1519e15d80cb1ee246e42fa82df06b62cc2408d24f290e51dc40851dd89f20e04a63880b063a41e616e8f931d3a3b241738e529017202c4f74f9389f213d410b82dd2372032c4e3822328ce3e4c1739078a3733dc477082e71e6d20460f7800d0012493c3689487065a4e8ca63819f06ba551c18b91dd28721d663ac82a705722c6a3accb2105462de21d0c3290b6e0e84408852d0b6e1b44362865717ba08f40fc85b70eb23a0653a8e7188e62f5a2aac6e906ce16dc484890d0b2a0a940e28b8106fa16b410187b10f522ee45c887dd09aa18842aa88048eb31d6436686c50dd2070c1be87ad0f161e5441a93b7172253e417682c92742477c5e648118d8a2cb440889ed2a6e2eac40dd24f2371204615b87599756155e9458bd687430ca42db852d09ee144c36686c51ce2086c11a83a106ee0e04193832517ba29d440880c5298e0b1c3c1881510361d64a4c85f90bea2f145ef85830d520d6c2ab8559097e1b4c9088e80a93339ec856c5390a951d662db8377058e1e0c40d88150f021efc27b85130d9a1b143ac85f90bea2f1441e8bdf0b061aa41ad85570ab212fc369921121591d662db84f70a261d6441e854b0836041c29c94991f2d20462968811014216dc36686c517ae5534aacc5f90bea2f14a608bde902316dc4f6852d0196028440885f92aaf2f148f1c46717ad204627b84f51eae4a5c1ec91c523c50e861948e7103da08d42db84f709ea2eaca0d8bdd074229d418f8b910c42204440cc1c7298e54acaab48118dd20d9c2db8909121a144c2ca89ed054a07145c0837d0b5a1ec43d48bb90e4a1f7426a88050aaa02b4068865b878a0f522aac555015a16dc1eb853723762034408874b1032196c2c143a1865216dc2968e711756506c11a84f709ea1b441d095552a7e555ea9185aeaaab2eac5ee86e903860df43d8873f0d9a1b1404483650d52129c573955381fe061a1d0c5b728362f7437481c306fa1ec43ee87ad106a1cbc289859513da0a945c085ad17720e840a580ff15cd0e8605685b71212243402a83d507ae155c29b91bb101a1c143a583a10be24e823acd0890a72012c3ac827704f24a6485a541b88e22f5a738c5b70a5a4b2c59681ef249e08941178009001a39c4a0d8bdd2a960e04a6389ed05422e042d6954d0bf250cc5e2554d9c7e0f2c75a554b965a2eac19b82b713da51de0e394c6a8370c748dc8baa9ce313e427a821705ba390c73d82e71ce146e615b954513d90ca6194914f2836086c11a908f1d8e012ca3b954b018a46e4aa98bdca37314b48ce91b90a265532aa9c0c51d8e08d4847804b043614b48ce95552371552e76389ed019602847b75477a8363b1c0f68235043614b48ce91b92a9651dc1c08325298e0314847804b0a26554aa3bd54b018a506c29686cd0d8a555ca6381c706ca1aa47638235211e012c10d852d233a46e428992b528ed555eaa580c528363b1c11a908f0096086c296919d2372144ca2d841b085e52647fe55558a260caca2d841b085e04547fe555381ae5544a3bd4771ff9554636c86d72a9f470c088554ba8363b1c11a908f0096086c296919d2372144c0508f6f0196552c193954d13dd552e10d919d13c2552ca7e954d8bf2516aaa5c6eb04360c8419589dd133204840e1837d0f5a1cbca3b8c94a8e351c416e4bbd900616b45de554993ca0af45d1541b8a5a467427a92cb03de493c7fe80091ede3b1c065941b2746531c0e581cd06ba551c84782231655551e27a86cd24ea52941ac541b938e088c173908f294a44aa194c329283614b436886c50cae2f7436691530bea17e45ef8bc50d5210fc2378ae71faa03fc53a5443845e3a9aa0dc3292836510caa2d4c7039a2f5aa63d4c72a7306bc06d54438652506c27a852d2a8a510aa91c3e917ad5416939805ea837506c5ee80a109ea14b4a2182350d9a1b14a8294f92a45541629684f709ea1b3436285af04ee54142fa85f917be54e45e254f98bea17e45ef8bc517ae530626086a8a8874b2c59681ef044a08bc0048ecb1cf253e472a541b89ea506c5d58327063a2cb40f78225045e0024a60541b8a5a1b1431c89ed0a261b3415282b7165a08d4a0d846d178a17ec5ef86a909be2f5a194c329288613dc27a95472a924e9411e93a30d8a54dc27c84f70d9a16b414382031e920d741ac82dd228a006c1da554983de002c1f28f49076a4512aa3c6c5288654dc27c84f709ea00fc927823d274a19963668203050e0d7433280a2aa6f072c90b54438142510c94583f307b245147a455298b5a0fcaa21c52d2a5e16b4a219528a9fb2eb45eac2bd13dd2bae2d6928b07e5199600d807929b50ca627b84f529fa0e04a9b832923fe036c1ee85ae86530ca4193852d09ee13d457586650b5e200c5ea95230bf217d44f289f1098227aaa91c3d927092f5615483e116fd200e4f782a9170519962d694428ab7156c3328802977b0ddc4f78a7717262eecaa3812109aa0d6c5749523173d2bae1948319064a0c9c1bb82350a5a13dc27a85d52a8e2bac2d783d9270a17d45c282a913e12bae1bb852d0baa551c366859504ee16b4a8285f513e22ef45ca8a7909aa02b41b5812103822bac07f81450e561f5438883d502ba058c1d184a317a9) (ReplayFast.packedGroup 6 0x1b6436686d70d8a04b43e582168ecf1d9c99385b71cd24024111955988e62caa993c0a1264d1d9e09e84f524ea085c00480450026026c99385b71cd2405c77b80cb0052355c02e87190ecd4c9e8338e6b1df2549c993555589ee13d42d783e52a6b54d415182bb13b5554e1c084f72aa616dcaaa94c725fa41641de904aaaab16dca38857b28b1554e7359067045e554aa9ec03d2a79554e52c852f24963e1c07f8accaa8f29941518a588f97002497c475b8eb61f2c8fc554581fe0bc2aa0c303042d54fe329852eaa6b271c1548b1aa98b137c35451dd815e47741b29471a0ce14bc82586a5078e41828eed47123ba08ec27b84f50b6e39ac1f285af298a0d92a7cd3050661531610180b90436031427b852f209a00bc3028331027a4c14032921b0e2a416c3b192f2a8e3477427b947120ce412c1e594c51ded51c62db8e6b045e4fa61f68b2aa5f301e405151ddaa5e521c11d82030b5a0fcc8a1c47308e20cc2848c999055229925bbcb770552277283cc04d28b53e4e7c98baca07f4edc9f4837c9f270a9c5c14bbfa07e16dc81e4ac18e621f741eb818d028920660158e628ebb20c441d87910f660bec0c5837c87430d34041931a86530d3412b40af8d8a1b4429683a1015e0ca43ae8657242e2f740e48a7515ce03fc8a88fd30bea4ad42ea8bde8ebb14b41c0881917ba2b0410d823503da0c945df8a750a5a1d74a63852d1d92424406b81072aa23ffa560c52d070220645ee92cb165a07bc9278009001a531c4f682a1170216b45608f9300b60c6c53a4ac19d92206c1f948198a5a13e4193831d259607bc9278009001a531c83c4329815e0e8429686c50da20ca432b8bdd22a21d7640d8bd6865302bc1d08bab0a5a0ca45ee875d046a07b48a18a75063e2e443108bab17ba13dc27a8ac1103227b2560c6e9038a0df456087aca2872f745df95552a892efe4f680a117ae206c7b880cb1d91206e36686c52ab11d76927954a86530ca41908b910eba0cac53a475d97ae04840e1846908be2f145e681070c463254395872d0e5e1fac3c487ad08960bc4413841f07ee108c5ef8bd1097a45aa194c81b165902be1d083290d8a02bc5df95370eb942fe4cc82bb14b12efe057832907421d745df81ed10b613dc27a9139217e16bc1ec83bd22852efe0f7924f0eb2010405c80db038e2efc7e980ff2a8d42fe27c866504792efe52c82b914d11d7689c80a10eb9216e89c875d87963d1a057c3290742216c3ae80ae90231b6436b82dd05b60d2407781b68ebb0e0440881ed0b7308d40ffd535298d02be4088319064a07b429680af1d923ac427c91dd2a7a51c472982e71d3902be4088327064a0c645de85b9015e266453382a90192188453285ad14d614b436686c50b2a191441c87dd07aa29cc0ff85f90bea29b4a608a7883ff0ef43ae40af90220c9c1928319177a07b410d85b90a5a13e405781fe972b019c1da41ffa5f220e441888330e621e443c48b9505e217e40ff8145024604845df4b95827e03fc5ca80cb135d2e5607d8f71237217d417382db1a960d6c5ca40af83fe02bc27b92990b7214b497c883910621cc43c894f90552277409091cf1a96051413c82e7217d53e6a7c89da815f07fc2ca82770b5a02ba0ffc0cf01fb06ec4d740af86ee16e497c88390e621f74a7c886b10ce277415f89e30242473c3bd814500961c8c01580fd03fe02bc29d83d6a9f34be441c87311062015402c94f9171e119c22e8b8b171a54ae2fc8107287d53e63c885130242473c0a28d4b03aa041c07e82e70eba0e2c1cb87b70e06019c04d52f98c8a191c30f86210bf22efe5c684591715216e19483a1102207b411a852d177e3ac497c885b29f20a9c8ee952b2aa553e6a9f954123b9216e2dc955b06420caca7c955d03860df43d6946b10b553e6a7c8a68a5f33ac405091dd879638ea5dfc329074220440f682350da22efc31c91dd25f254fc153954d2aa713dc27a9560aa7f13dc27a8a69038e531ca9585af07d22ea297cd1dd0a5a0ca41d08811046a07b45df86390b7213dc27a86d125f20a9c0e1837d0f621cfcaa9953f2ac316bc1f48b7eaaa71b3436280892a560d9435484a72aa62b7297cc63925f1550636686c501120d9456f86a9037603fc25381870e761e2c17885f9175213045d152f989ee13d43689541027a0cc427b84f50db21b44a9580d925f216bc1ae811d062e0d2464e51dd8a5a0ca41d08bbf0b724774ab082bd13320af423989eaaac354ec534555f80f60a32a9dc473175147768ee81c306fa1eb441a82bd0c8e19144f585f90c3e552422b89e6a3bb18e44f080cb014254ec7b84bbf902207b411a85b923ba556c1958bbf2abb11c4539555b8da22eb41538b832a9b54aca9f4bbf846a086c296832129f2070c1be87ad0e5e1e54a358bbf028951ae0918121171a117c5c74bbf820e4244173946b08d2117c5c59365177d51ae5c78bc326ca116c5e55091818a14b4289875d28d64242aa3c1cd15c953e65c3812125f2531c0e68ba8a5f31b34362808906ca2b7c35481bb01fe129c97c51dda9fa0c8419591dd28cf29a415e8998a3bb47744f089dd03860df409089eb0f5a11a439789e5020e05128eec2bd08e22ea2408c52d09f24b2c0f7924f00120034408838123ba531ca338ec91ca617d417394591d3a52661ad82dea8cf))) (q (ReplayFast.packedGroup 6 0x14bc3299341248a27540508ff72aa708bc8e652458a5e491405080951df23bd41e38eeea68313dc27a82b5053a0abc29795532682556e2d783e113f94d0611d852f0ca6491415a82b309f2144c36c86c504060a1c14594c12afe0224aad930b2a7a55ec2ddc2af20ce413482990631f0e16ec017842b268237b2aadc653066205640ab846508de494c93c8a1aaaa7492caad89972aa62734083857f1f0d55fe7fb85b72033406412e8ef8aaf716dcab5c25f202d559e3c48792aabf02f4aaf554d96b60ab451647578a7254543ab854aa98339ac12f8e5a9aab09ac12f8ee698bb392473645b98dd2059e0e1903e826304c40b380af09ee13d462e83e50b5e35541c091ff007e16e49274d55aa9a493c6aa4c5d87da14b427b84f508ea118c23683e50b5e530411a81ed278e0c84a1c956718ba026458954c189ee13d42d7852d09f21b3436281ef249e002c00693a323fe0ed493b84a506ca13143544c5d8d9a1b140dc83650d52129c5618c6712cf560c08381450e5a1ce40c38b128263059c098958092cb1b3436294c082630f8429680af09be1394238847308ba119c2ea8131148a28b4523941f12cd04c629685d509ee13d42d780af09f6165415883872af608d40f681310632507c4b28ab51596259e2c0956a92cb0704ac1940d18ba259c6128c5312ca55fc637540da822041ca06558382460484613413187420cc4098835eaaf707bc927800b076a55eaac0c167147e02bc0b383f30b5a522aabfc61f06d61c2aabeca3f0562311aa0fc5f5283d55ee04a8f4caaf34004abbc26b1dc90e860d483a105190e1e1c38c828e1717d437080ad09aa0704320883910621cc43ee819b27d620140a2814907aa037c039865d01fe040c02a816d82da1c2aabac17706c555ceab989d5052e27faab9c29b055a2cf2ab8c9a705362a229b9c34905bd04c69b981af02614dce36c86d70da206dc9b98316aad3311c14c8c14aacb1e2c39d548b85363052a30d46114460a644ff4a2785560a5c5fc43dda916211c4ea41678a5a02bc36283dd046a07b4ab28a2707024c2c0ff81672ad155b61f085ae82cf0ad40b3956c946f15fc04c83a51ec1059e23382b5053a0abc0b386e709be11742ea8a37135628c430f85f9282255be320878f8f1e20eaab6c57f09be119c2ea8a2f149212cc2fd919aaad712cc8cd5569853a0ad4a9489fc944f02bcab283dd046a14b4ab483ed08e60abc14e82b505661b343628a251342059c51386a909820454a3b8a1aaad302bcab283dd053a0ad415984f709ea55a4aa693a4aad354a44fb556587ba07b411a82b5056613dc27a8327065611c42368a21274a0acc15a8a2128725594ab3d3ab298d559606c8b01022a2c0c2bf80991dc5558e07f8c5eaac30b2c6a541678afa17d40b38ecb21264d9c8ba554d83da08d4368954caaab3f846728ffe87bb0abc15a82b32596493c1ee91dd0702531caaa955b88e6274aaaac9d70a5a265ca3b89cd2aa7119c4e95477820e17e47ff85b72001504608385f905e147764e58d55a8ee0cda1eec471169a0e04a6389d282cf15f42fa919c815f02bc1ee8167047e4ee45964cc38c421cac398879110720be41658b9d06b62f7c648c6e10bea19020b3c3dd015e47741c083770d8a504410d930b06320c9c11d8a7517222f740fc93b70f3255745c8812106d613e427a86d90dae27b40e081671702086405580090026014c02881b702ba026c0cd8cc3019632420b3cb9106d61b3413b85ad05160a1c1608bb910221dec26a80ad0ec6066c0ae8359173a0b2c0b390371aaa4032a9fc2190012014caaa5411870213dc27a953f2ab629d418d9411298e14bc1f285af0f9650e4369835b2579504659684f513da554c73482230196402477b821700125042aa9c4f5044a08bc7358e631cb2085c00480130136554aaadd55b2abb0fb45eb555b965a27b402d8e6b1cc60284aa9c3cb1c51548e22e8bd6a3bb02bc1ee8bab23ba13dc27a86d90b2a08ec0fc955317ba548c18f93870b5e2e0410c882f0012014c02889ed038e4c14aaad2f919394e1e18f8b91047607e45d586cd050e4e1c0df8ae6a70f18845d586e906fa1eb43d887950e7e0bdc9ee82c9173a0d640bb836515ce2f449c38bc50c1614baa91c1f9175613dc27a85950662080c2d78b81105e548c4f6555397560cac53a852f0bde18143048bdf178a4e4408387ad0f160bc2aa5c45f179947761ee91dd17562cb414f8b81056e27b405c86d90dae2f7419b832f2a961ba40e3812f011206dc0ae8ae706ba06fc0bb837d17a21ec439f84af0305477605783650c0a14ba1eec0af177e02bc1ee91dca8e327ac15d8b2aa64f55542d685f928662c9282ccb250ecf0aec4f243dd87020ddc27b84f50ece086c11d83dd018a531c1f285af25fa09dc14382bf0ef61d8c97985b7202e203c82c52f3a5e6416a1eec76704760c9c18c8325070213e427b851309ea2ef499385af04322ddc1ee83d90012004c4088255013e51c42db9059078a3bdaa38d067206e406482d854303b20b341659230a64f1d9c19385ad264e16dc297947128661842993c4f906320e0411d828b10220a1c13b821b06ee39ac81b901901423be406589dd057e0b2c3bd876324d11d9e1c084f709ea1b6436b955504ee554c2da831b0ece531c05c87cb28721b4c1a694aa8f97) (q (ReplayFast.packedGroup 6 0x49d4784877104ee078c7fb821d018a078c8e6802d26653a76a6c951496ab0fb45d441ff8ee21d645964189815e0624134825b03fe0874114957283ff206c1f68e9d103602bc0c484f709ea07fc9d286c5039654dc1bb825b04d2031427b84f50d9a09dc2d682c524362d543c081e70e322b5c170803d2676565c56b86d3069a0d6c8c384cd27521322acbce871f4a03fc03241ff9d3a02bc0c4825b04d2206c27b84f5053a4e9436281cb2a6e031427b9597287207fc3698347004e00f4acc959b1caa0b8c74f559b8096017c38a8723199a44ac1718ffcab333e54171907aab2f13d493a958125f2002401e94a52b2b3e94ac7c2e32149461e251918716cd4d860b1936127053a7640d83ed1d39461e2579186ab17137c2514e9d831202bc0f28e9caae73a1c93a8e789d3b0624721d57316d5062640d83ed03110b8605192f900f65604a1c418997ae552c40d80af031208a411582a31c862dfc27b86c503960d6c369953709ea50e4ac082e125f200f473d4e4983c6392472b82e31d4139ee74e8e529c870624151954b015e08a410e881b16fe1b140e59537272a2f6c27b85ad243613d4366958b099a1324aba84a52b0210e421b8e4305d239eaac5c4f7243656245db87a7179d5626aba84a2aa97552c1f6881aaa970624a9acbd727d30ae45d44189a7d2206a0c2c1850312061aa64c5f50dc61cec39f8835109a49b434386b32a6951664269382a3af00dc0f549df865a11d4197481b815e0284a64821d103609a48d9826724ea3c2240dc9df15d6155c4ef94c9045208741158aeb15ce2f5c8eb85b506362f745c8881b0c42190c4188791279211845e651d795d627b45eb8a7501fe51645ee881b2a961ab40a391d70c85552e0a5881b8bde206aa2cc0ff037a0c745c8812102861cac3c893c92a95496e2328bcc93bf532457582af0576277c94589ea93bf0abc15d821d0456496c2f789df0b6a0c6c40589dd0dce188431f958913d5277e2f782bb055e4a14114821d045642fc07f89df13ba0c7440586e70295496e15d82af04560874a2c85b50636202c4ee86e70c4227acac4925b0c7d56264188791279211844f3545985760abc115821d250a08a485f80ff13be277418e948710161b9c0a5925b8bea17e4a2c896513c9277e0dd80ff0242050c395872d0f2220b417a93c905f60b9416589e70d66277c1ad945924b6129c25884b713d2279420493d09d3b0b8c74e414b8c8e20e439881478296062c0a354c99e022baca649589165a09a48d9826724ea0e847a482890db21b5c1c081b702a22b5c53080ff2b155626780827703c65624a649559250a271c0de85ef14b203fc595958f165e1b9cac9d43f2b231174593558f8c1204540498ee10b6e3b8aac6c1910301562e9258ee2ab1309a48d98267056a3fdc7aa92751e124d9c8e655878ca6119c308558588ce2c92ac0c6cd0dae1b1436891dd10a94ceeac082e905c6430499d912eab0340047d282e50da60d1c7e255358b6e18faa64c1e30a5d521e15782bb13d54a1694282af29914a164d682b515993c064239535165a27b41508b8095d70f74a438b2d250a27b2512ca6116c62b5c5b3956316b5214e15982b51435199615982b5144904c63c893c8815f04c405786c50cca3c0490b819f15d608f411f88532885498660d829b1489214e27b84f50db21b44143885324c12bae5758f00aaff275c15a8b7095d71b14a9b8aeb108d55ee2db8f469e033c0411e84f709ea1b64368823f2afe531c0cf835d2af6510c429c34710a60952abfcbbf2af70a1ca21d57b1e92097485550199e9609ac8a94f0187ba531c0e6877104ee0314ab9944324ea40641358e331e023d1c79e8f0726cd510e1ee94c7039a510cabdc26b04be3c42ab9c2b3055e2d32332c1310d8a1994a9b80a0a8c326c407f899a969f0ad415789cc8ccb04c40578b4f047a13e427b84f5047e00fc33285af07ca2efea3082b3056a0a744fb4b4f815e04c492783dd07da2efc3b885ad169d55ae10b9438a887453ca218b6aaa83014c10b507fa0fe3a941128e72a0ff08bc111907ca033453c753913b2a1a4d9c83f4d559aaa4062a9fd0551efa0b9c81854f9983a0a6c52354c180f2026aa51c07d013d416e52282b118993b9e773904ca0a705cc1b14ef9a09a3be41df905a9dcf09ac7774a279de209ac8294847aae60ad414e82af13910f761ee884705660ad44e548a391460cca3b8ca2705660a741578b368b771dc441541319dce04c427b84f50b760f942d7823b040602e427b852f0ca6528c97e91ff29f14d06a9f94c69cd305dc1ac4b4f96d60aac5a79275238a39a42c08c4f0a5e1a9483145bb8b763b9c09880af09ee13d49a093a4a94714bca479063a946416c82683bb20c54d062d683ed16d62d3c93a91c50a5e523ca518e69aa1a419a5a7d4c1045e55ac8334a27944e2d3c14c8b3c9cb339641128e68a3bb014caa045bb826202bc77380c509ee13d41f285af23ba16ec8ff51dd8a5e194c15782b323ba16ee2bf80891cd6144c297948f249616ea773c1311dce02ba922cf850b6e3e1a773c6c5268214bc3299245047607e47738a452af64c2c18c89a7141a4edc3c98a3f0f12119ca088a2caaf75184101833108e628fa773d34109ee13d477385af07c2522a773d24504760a1ca6080cb01423b9c12f8ef8a48b) (ReplayFast.packedGroup 6 0xb241658359172d059e3ac80050a5608ec1018817103616b40fc94fd0dce2e041f9816717112e0640b94fd0dce1d64002852b0476080c40d85ad1aea07e44f083f3026a2e045c4c47328cd2e06056862106d613543668595038204849db87990f2a1f740cd880707aa057424083a3174e23b625e84a2902f55741f68759000a14ac11d820303f208fc40b832b08c611b45d48b8f14e62f2c5e181212792041c3cc87311929205e5d486eb0a5608ec0fc881708de2f640fc8b8f0c422f0c2fc875d0c81205e5ec86eb14e6070c81f8b8e8eb31f7c0ffcbbf2a5e27b4a0c8baa831307fc3b8875917560a7c5c040af81fe0612023cb89053a0acc53f400589fa02bc023825b04d200140c481e309f21b1411d881701720a1c10191b3172a072c98588ec972b09a40f1823b04b60a1c8d9820301720d9406c84fd09f613e436c86d71022429417282e321823e949eb803d1a992e26551829915112e1e1d081b691db204429a9594902f13f400287df89ee13d49d247db809a1dfea82945e8ea3470c09d4535807a554219ec4f709ea16bc0e583190db24d02023c4fd000a0fb45eb84fd015e078c0028189047e0fb4023833d065629ca19ec4fd000a06240578047067a1bac0f1823f047607e41f68a7317b20c7c232846f171e2f2c29a8bc28b7b17e494040c98c824e843108b8c808f0cf427e80af03c600140c4823f047607e41f680470642070c375837d0f5a1e543978b8f02420bd41718c94808f0cf40e182a709fa02bc0f18005031208ec0fc83ed008e2f645bf820301922e3a023c4fd015e00b400280c50312086c28981eb0ea61c6402f804d008e0cf415381e3047607e41f6859517b22dfc2d68203176e2e3c9db91870f310cf627e8189000a0fb405781e3047e0cf42aaca73064a2ea229ad3c90bf21e4441893a0867b13f405781e3000a062411f83ed067a0c9c5d444eb8a2613d401681eb0ea61d4438c877f00be0afc022827704310cf627e8189000a02bc0f1823b067a13ac0fc83ed17b22e3c37393b70c421e643c887311062051c174864089d713dc27a820327490cf627e80af000a0624062821b09ee144c27a802d03d61d443bf92e5057d0cee9ac8144849303cc0db4247a28a3d2479e83bd1e810916a4d874c82872ea4066c2a716fd01c60168da5009a47d2002c189015e078c0508005236601ae27b84f5047608fc1438bbf04aa0c64a0a4005815e0624050800500d60f845eb406b8a2602bc0c4821b014200144f681e3047607e427b84f50b5e2ee41438203172201ac13b80711f7e032c3a6874f0ec61c246ab8e8528be39fa038c0af0312028400286c50a26078c11f823b03f213dc27a85af04ee080c0668bab043627b45dc8287172201ac0388e2d1e3236943a787090aaa1542066c21b06ee4c2c1938b8680d702b413b8595028607ac3a687510e9e1d8c3bf8709058203340658ec7102e152c03584eb049103361b584d51e363dbc407854b0aa20f5427585350dd21f643ed82470f2a1afc19e82f681934edc090937c818f4dec9db400589ee13d400291b3053a0ad406382872ab5031e0f1823a800b1b14002930b018e16b40f1823f04760c6419381f916ee200c37386210a5e17bc1f0864110621e449db8a72818f13dc27a85af04ee1b14002930b06ee086c0f18513047e08ec18c8327050e031c2db8b950e9a1d443b1877f0b7a3c642ac88ec818f13dc27a85af04ee0a2c0fc837709f2144c36686d70d8a1654368814303d61d343a887630efe0afc1f981cf177a204406480c70196033465a8cb7102e3a7c934880f06763aec1da80850fbe2152064c28703f209dc36686d70d8a16543688cf11c7a33bc78d8f390192033c4078f61076a019c042824510aa0cec3efc11d0fbe066c5358b890f324eda2dec277050e0afc6ab80cb1d0900160f1800523662efc143823a800b078ca97823f0476080c002857b0b7a2eba5cac1eb1f7e00b471d48ed9aae203c1248b951ebd16f6a9785ad0a5e18142aec33102cb11cc1f94143805a00cc71e4005aa5e16b46ba821b04ee078c11d82870406206c0fc823f09aa074c27b85130b2a35e429781eb0e9a1d4c3b18719028600148598f1b07e60f2426f90b8800b203c0028e3d1d663aec93483f307920ec419c8ec3097a0d82002c00500c9050ea9785ad0b2a050c40b80cb1e35050e15e88ed1aea02b43b1836b09aa54bc13b8513101e0f543ec87d50fb61e5440f814329fa1b9c31085bd0d7e0bdc2a1855d0bae1d2a0a1cd75015a54bc13b880f07aa1f6439782bd11da0dac26a832b0c12519caa48107024207040b281429aeb2e8415e89e2970f29d44f68b9117ba0b040e093b702421df43cc874f0e6207ac01680370285205e74382871cf101c62ac8b810b5a2ee405681e30476080c5c88bab038a0d9c11f821b0a2616545c38a75024201c43b1874d102e07ac2c1802d1ae901c626a880f049201c43ef470fa16e137c85c83bb21650016407812106d627844f1805f0386001402382450fbe0f5419d93a70fb1059640782bd038201540648ba10fbe01c4387816504894dce29d94c2a30f1f741eb4b8786564e1c5ee481b970e0af44ee4189903606248c381cb298d4cee8c58f6f077e45c27c6cf8d05ca3e5a999c0f326e549d63be874f03d5461e0c4881b015e552c13491b304ce))))) (q (q (q (ReplayFast.packedGroup 6 0x40c09e8cdd06324d645de82b5026a02844e184670d4e026407f8115264e28ba9acc16710464a2c66e8319000a040c9b9935899bb208c238810319ba1c629b9c2b502ce208c94583190436040c09e80050a5614a427c81350142119c1ad811505b633145d7823b00d6467c724928103f2048c9b989b3137626d42fc810705963f1a9b9c1bb01fe2e540a285f90e56281c3c893b6a6b31b9c09e852b0a5213e409a846706b64d04050811505b611749ac89e5135e279c2fc81bb287d4d6672480cb1d9a3b941728ed4a68303fca714cdd9046040c09e800519ba04d423386a7250a02845a7811501fe0264993c4b51dbd337600281350c72208c081813d000a14a423386a7250a04540dd845d01fe337415d95272aaa279266ec6e702062c9c993943e9047040c66e85d799de49a22adc36b27810cfe07f80ad09aa1884090836b0dce0514411870b0e56150c3c887d50e2220146a583d5067e058c2eb855aa5cb0c6411f52d3a4c22f72934d0b917ad496e18e86569d3f406c12e8efa9d0b2b9c15689c09c8b28fc1568bd699bb16b408183f2996b274c15a8b2a8e33202c157957e82070fb408142e196e20a5c60d410382061b140b381cb2a6e031409e8377000a14ac29484f90a260b8410d83190476531c19e828b0a6a09dc40882c50f062054662945f175d0b8627b84f50e320b8261cc0b90d8a072ca9b84f709ea1b6409a94c706b63a7a38cc4f709ea4e9405c800502ce04d436281cb06b654dc081813d0a5614a427b94c70a6a1b4ca1c82fd1c922dac275c22f04523a12081c6c502ce072ca9b80c5027a0ddc002852b0a5213e492d821b1cf20c6411d94c7067a0a1c1458535026a09dc40886a7020504fe720825b1c89040e72481f90a262ebc02684eb020604fc65a94a110261c6402f802d005e3dea09fc0ff1629040e0268103172a17e4a2d8fbd05ca3dea081c04d027a040c07f8107027e516c66e9281088e187c23b844507ea112c61c8afa89d70afc27587810e32017c01781031ef5496e36281672a6e496c18e84f709ea0b869d286c502ce072ca9b800509ee13d409a91ff06b60b8436980092ad533166628e85996a3a14834525b89ee13d49d280b9000a059c3629537027a0ccc09a81cb06b614ac29484f724d247fc29a86d328720bf492d8e49045e2db2934c0b9000a1b140b381cb2a6e04f4199813506b60314295852909ee13d48ff80890a6a1b4c1709439004e0bf4ac0815d24b61524724926925732ebc940c04d27ee347e68f805ea4d3048c54f93949c93392462e525b996a47d607f9394a30f47d414d8be9230e2fc28faca0d142a461e0909560a28b19fc3598640a01f2dc41568a449ddb403c776825b1e21403e133825d201d42e6a458a3ea16f270414d8af699872f745c88ae70242330c743c1bb1d0d42ce6148b13184630c281fc099153d3c6e12e8eee984702646114e9f85c21b4c004829128713a1e07f81449d0b0b9c17490349cff17d45ed4e798d8a1b4419386569007200c716c29d056a28025bbcb771aeb0a7415a89f299df33bc15a82a916fd33be4fe829d13d51d6e3ad9372988b17e494a4c39a5724eda611c16117012e5e4d382b11545259e22e8ba48abb2efca97416782ce2bac1f68967172e059c2ae82ab16d52e5e2ae8bd692cf059c57583ed12cd2d5682582291d61259e2ae8c468ebb04846a5455d82ce2bac1f6855d05660ae4595455d82ce2bac2ae82af07da2d323acc4a3093a05c493b455d82ce2d54575416782ce15743ae875908e255f23acc759000a14ac11d820302ce15743ae896703f2416c5cb82b1184616e423989a698471d642d6875d07e52e5e2ae81670eba416c3ac80050a5608ec101896703f216b461c8a2307e62e5c2398aa2972f02b426a836b0d9a165409093b703821e643ee819b07aa05741d183a52b1631124b3ca0d0562308a3aec55d02ce1d64002852b0476080c11f83ed0eba0cac231846d188e2b0c5898c670386026425a89668ebb0fb42ae81670eb20014295823b0516080c14381f9047e14a436686d70d8a1b4419881c7260a0224237815102ae21540ae8a9d188e1d7463f4b8182422a7e07f8ba68ebb1ba4310875d0c822a7c2fc8b0c953f06fc1be87ad0f621e5439f82f705ce05f254ecc2d15fa2e5c612455d82ce0acc15a8a9d0aba11c4510455d800a1d642d6852b04762a74101855d047d2a760b382b30eb20014295823b040607e411f8b8106560fb4231846d026a2a7ca6381b91602308454e873b18762c0c25a809903092a76397879527922a74663c12102892a7e06c808905660a2c14384f90d9a49245808c210d4e20441ae835902ee05742088a9f02422e9c5814cb5998a3e125d7ccc72a7d2e9e0dd92d302892e060b382b30eb20014295823b050e08fc2948b8107da11bc0ab8c49056630ec5818b978bf2042c5cacfa704b63e22411c6e710452e0600287590a56206e11d881b047d205e1d383d482cf1d64002881702ce506c4f68bab038a14ac11d8203172207e411f8bdd0dd2206c1be87ad0f2a4f2492d481b84060cc20b3c8170eb20014295823b04060a1c0fc823f0b5a206c0b3832b28ce04845c082bd08da27940838c950e561e449e489e708be27aa5c0c12106d635d426a81f90d9a278405681c108da552408381450e561e4438882f502ba) (ReplayFast.packedGroup 6 0x530caa3953eaa970b2c31082ed2a961e1c0c8952eaa970bb43c387890f3a20cc1a186ab0c7d551e156829708e60fbc4fe553fa7c611cc1f78e84aa5f1e446a554e3a9c60ab414b8a00a9c72cfc14d89d6a98f17e42fa8b5e82cf059c59554c3800a168c02a93e308e62cac1f78166a93755d4252548b80fe0952a23d27709494dee9bd82f8a887121ca1ec7d71b6150660d38454a783041c56853a98bea17ec60253a78bf640023a2c79f0e894e9641a882d228902be04c80aea28b17d48a2538788e229da73bc22b043a39da9bec4ad179d4dce733822b1d81015602a83ef00094c6622c8bcaa01308bc1118229201146ce04c81010c1135568d98d549e731eb41be405580aa28261f5800480ab282402a800513d6168c6e9ca2116f30a644fe4b4193360a644d04b3782020612504c055000a168c50482b114d30a6c5fb4a0980aa00142d181fc90d729941528a6883fb2ea41528b7e80b311745044055800a2d0402c805503fa0fac52041fd800a0fac0fe46fb837603fc166d43d0c810b1e04c80ff0c1107f602a89a503fa1bec02a8b41000a168c27b86c50da202841638319242e067c18982cd10cf0d1c12942cd9dda14aca2142c78142168c27c84f7137e282c04c80ff0f36290c1ad825305b6284c12182cb1e1d07f60028b4100b21bec02a8377043616c4163878313de16844f1886710d6266428989eb267a277409081fd0e56266474389ae83fb04843c887d5276e352c99881fd059a0e9c3a449db86321904310899c8df700145a080550b46276c4cd8b37267a2de437d8327140227cc09089b101fe1e6c5018a9f06b605844fa4b79800a168c4ed809913612cde2d189fc939313442ad405580aa0a6c0028b410b46272459b805915152cde02a829b000a168c4e48b41150e4cf414d8a7b0c42025452780a1166e02a45464b3794f613e427b858706b6094c53e82db05963ce44e5c25f1e1d02a637085f50972160434380a91091272602a829b168200144e483eb0b46016460b49c980aa0a6c5a080a1012a00142d189c9139600142c385a309f213dc36686c501fe2cdc1ad82532366355429686a9094e061439d878b05d60fac4fbcbe705962fba4e4c9c913970fac57a49c981fe1e6c1f58c188f371b842fa86098b0212e40c287410d0d0156002805507d629ca0afcbdb0dc22edc5cd8b8f09aa197c16581210f3501565a089c90142001402a83eb15c9016673c83270a5a08fa02ac00501fe015404983eb17b239e430491d500b218145ed40598cf612e44e5405581fe070405585a109f227dc04983eb176e2f6c59b8b8f0242015498c80d080ab0704055805900aa057a59bc6c50da20c6490b8ed706b6067c6e9831282bf240448280ff0a261654090815f0e5605120afc621024213541b687910faa1c449db82f926620f5c039815f0a760b341d3923493ef03fc0e085f5012612e40c3873b0f161e5417881e3047608fc0fc831907d64edc5c749cb899a3b7a4e4c0050b460fac5bf42a1854227244e582ab052e27da4e5c9e1053e276a4e4c2a1138e272414c89ca85432cdc15682b705422de259bd44705620a6c59b50bf82720c5a5a0c00507d62d042d190bf055a0a5c4fe50bf8b463a164e9829b16753376252843109992d0600285a316820fac0b34c3984523e125a0c00515770fac5954a9d96820a6c4ec433d812a26b20b3c9eb05422dfa035cb2f13de0a845c14005867a13dc27a93a502ce01ac0e486c5242e0c6c19e930b1872001219ec6c502ce01ac985833d1e01208e7228b6a867b11cca94406b904601ac19e83ed1585208e035833d14ea059c002852b0a52269cab882ad0b5a298473c8ac907e629d452b8467156a045466e4811aa8e0abc14e8a5a8c7742fc15782b5132d0cf6002852902ce208c73c86c52616086c035852b09f2144c54e8e852a6e072c18c823b298e0fb40fc833d050e0a2c29a813510220d6c3538ac5056a33147248a5526e617e431d8ab315222a5c22293dd07ea11643cc8abb0fde04a42255373972a042408580650e361f041cb904f04b642d2742ca9d056a00142948167104639e4362930b00d614ac4d489a5132a119c08a89a319bb17e408580a126b12a76362816710464c2c0358a9d07da29ca54ec6c502ce208c985806b000a14a473c8a7713320aa453285ad07e62934233811514da17e408584df096a3fea411c82300d611cc54e82af056a0fb44cb4a9d904611cc03583ed217d208e36281671046072ca9b806b09ee13d474282af153a0d6c66e8a5ea64f557c98d4e858d8a059c41181cb2a6e01ac27b84f5153a0d6c5398cdd87ca0c6ca6385af0f961b4ca1c4a9d826a0012411d5291e0101ae27b84f5104601acab641039d0a2b5a067cb73055a291a035c5ad19ba208c0b3846708ba11c4945810306ee4c9c18c9583027e01ac5228c5b16320e1c26a80c786b64e0461a406b800a059c4118467027e117494583192b0614a42388cc3027a0454081852b047601ac0fc8a9d018e033a09fc0ff26e5033e09f8145019e06ec4e0532799ba208c2388103264e403c5ee532799ba040c0028823027a14ac29493270142119c08a954d0bf2041c9ac5373820e2c329accf8904ce3b92993ccdd02060014411813d0a5227b457380ff0142119c0498115178a17e47724cdd800a208c23881672516)) (q (ReplayFast.packedGroup 6 0x33ba082c593047d03f603981050d8a16c4780855d2616424440186e702624a2c18c8b770242188407e413180e633ba082cb7b05522792039c5a30262557403940df824218843004073826201cc2d191e280e7168c09889ed178a244c2d1813108e629d423885a302622f742d68bb9015a0014485890f24ce191c0e0845d179a048c30f807317be037c5c88cc317561ba41b5861f09aa1b342ca88cf0fb21cd440383d502ba12041d188ed17a1037e5608bab0dd21802039c0050b4604c4485890f24ce191c2f986e10c3e048c0e085ad0b462ee405684d5121a24242ca836717220dac467943f0fb21cd440380df020204141eb83d500e6197432f839902d90d9e2d685a317722434484859515822eac1b3870a922704c42d18bd6831b004400f80a2826304c4238818c91fb073c9dd418d82620fb40c648f9a7ae259247ac1210c4206ec30048e78bf21fbe08580931dc906360988647031a2e242d686c526162b045358a771332299c37380ad08ba29bc3f7846714d91fbe09486210b5a29ac36685950bf2190441c88310fde1f743c8844b07aa4f241fa83f7074607e453883a10949063609888e706ee0af4a7e818d13ce23e447a45458386151247cc61f0246070c375860091cf063447394fd174a187c09189e103821b9c098860111eb119caa448e7827a04c432385a30b5a2b045de84670dce4e7c2ca88e706d6188447a80fd81fa070430040fd8c4203f430048cf906a233c2f793a091eb27945d888f511f213543858bc906b62b849a093811731239e9cf89dd171a2e2c0e0861f0c03041c2fc82cc831b1174098415f872a23f4a4e88e682630634323800517521bac09884750ef629cc0af8b8e8a8b03fc63e415f8242070c2d585a727d2118c5e5815f028a041c5e186011225057e31181210d9a1b44395872f0f221fac3d682f908964e4416483f517b617fc2f64149881617b2098c18d1752151432380b9029229cc0028bd90da235fc5c7846517964c14375846f178649342fc823b274207e4098883082930014323818d17521bac2a28149179604f423b8bd91752070c09e83670b5a16ac2d393e9120e240c2d185950da216344828b8f1226177c9eb843d06622f6c0af922b27a24df48a54913919e3ce2482c0b9040608ec926859301b6002c0cf931b05aa0c5a0a4cbd908b22f0c36880050b56169c323818d17520cfc5c7844703861bac10d85a30b1a3ce4310812103861bac15e872f106a05140a494b90c8200ac2179281102f16dc8ac433f84060cfa3bdc203064208f22fbd24d04750cfe09c8317293a07841ca85eb0a21063632385a70b5600140c693bb064e06749f48e790bfe0d8c92b82870479063650485ad0c8e2b04362930b06ee086c2d185a70b5609dc002859514e62edc4828901171e2f2c5ec93e9273e1b9c2e7833f057e27ac3bd877d0ec61d3c8ff92fd249a163448981f9276e473c2fb87990a8e150c0c687dd102e1d2a489c6c5039602e4560930b0db21b5c48983a1001200349c745f78dce4edc8e787990b6e1cc411d92f31b4a052219fc6c5261629cc2ca81c10dce24044828ae501fe50fc0a285f70e620cfc41c85b729712b0618c935504061ff2504c46317b21b9c32386d114121b1498585ad0b2a51ac5398bb7171e04843108ac108b22f0a560c5f9020e19045608838a9eb07e411d546b8dce191c3688a09088e1b14985821b04ee1d6c5398b8f08b218849db85bd1785244ea1c93ab23fd224644888930a21244648889130a214fa648189070a21282618c94f489d713ac72448cf8c4604a436686d10fda1e5450446478b46191c57583ed0b462f5c59593e90c8f191c46791d98d8a54dc18d81cb017216ac36c86d723fe1f2c1d094aa919f233c23385a317ae233c3238b2b08da476453951f583be0774a1c51d98b4611645ec8bcb0a921b9c4f491d903764e524f4c00503e2168c8fa89e88297041c2a486e70bf2052a82cd34114da042c52648cf919e0fb432348cf8c8e2cac2d18bd70d8a54dc467831d000a07c42d385ab0d9a1b4423186531786240c4838a73171e2f2c288946b020e188c4f481470e561e443f58a0893d3072c05c89e89413112c9b283f5059217b2467c8cf17b127a6114822f23fe14d47c248cf978615242fc8643107220cc398878914e6041c356d4110452051a323c5a30c8e11cc5044647aaa2119caa884710b460154aa890591016558446789ed00b617e408381470e5a1cc43c48839282208ac321c6470d5a190a467c5a32ac2015482c880b000a4a2c46795270dce0aec94585a70b5a1b34368845d2ab6279c41c861f02461fbc22583f507ee27a42f6948f094212740ba83b4aa4f202c373952720b207c419982fd0bf2041c804814aaac3202c82c9591138e070459686e700aa4d042fc943e919f168c2d385ab000a233cab082bb1216243c933556190da21a428848cf919e2344933555b8576549c4f3861f0c8955462d18a08a987168c2d39471800a163282cc63b14e92826a388bd69017202c5ee4055a0b22f12002c00507de00142d18a092aa20ac402a94c308e6374aaa8c00507de530c02a80050b4611cc0fe553b93de0a945c141fd83fa27aa504c00507de00142d194c32a762824534ca691ba554eea61953b00a9551e36286cd298954fe32f85f30d01530e02a80050b46) (q (ReplayFast.packedGroup 6 0x3fc16685ef2a8d01663628059039654dc8fa80b90dce168c2d385ad00d600144da833307da47fc926853507320634933880706b61b4c5c1859501fe041c57f8afb16122c2c31084d50c06156c2ea84bf1621201e00285a307320fb4915800523fe49342d392fd0dce16b403586cd0b2a17dc0fc8287170603fc58b8afb161217d41b58621276e13543c98795105a201c343865d094e562458849b98be646ca4dac05907da1b141b381cb017201ac15785a3272a26d41ad8b4702c226e422c8b61137b048c5a78a9e9373168c9ca81bb00d60abc07f800503e21b9c36c86d7022a2d642fc943f16c204e40db83a1050e2e0c3518b94936b4e5403582af0dce2dbc4d9c5f5058d20160dd930880b32e645608bb117322b0403580590c421b9c15a85a70b5a1b342ca89b3100a119c1ad89bb136a17e4083956f0e8520164dc84d5024218841b586e706c627142fa8641106220cc3c88805105a4edc17c865d1f8607e416489bd094e0e841ac9589010e0ed24d9c6e700d60ad44d9846706b606ec090862101fe18040a28a110e560b2ca9749b38376048431086e700d60ad407f8601121217d42338a3080b31b9c03582b5136606ec07f8467140e17e4a1f805897631b9c03582b5141626fc0dd80ff024218840a289090e5617d43c88a4305f20d6c1658a12973f027c6aa4b9980d60abc2d18cb500d61b9c15a82af250a06ec22e89cf0c3e048c300846700e52e4e25f840b26ea17b22fbc5f723fd2e361438b82971700fc8e547fd850e1ff25c4d3b1275d2e0e9228b7d84d2096c7d24b778816526a5a7c08923fd2b7600f8011014647fa566cacd110a0ac44a44acd85660ad44394a7794ee252c158888694ef0acc15a887494e3129c22249ef8666485a0b3d285020503f638c900e819f033c15782b513b101ce5a7954c80d703f41f7800500e601ac07e816713de11c40fe49ef8b3e167423683272776067c3688e79047227bc1898a712776067473c83270bfe08f41b1821924d6495a538c2390a2246a411e49ef8bc2185428880232931059e07e83ef00d601cc238816690d70d6c5ce40fd81fa506c0354143825e0c7c098406b80d611bc0a146ad8d9a1b142e494c4896f06fc1be42d58d4216420a1c14308e601aa0a1c14305aa01cc1f781fc85ab2f64035814317864f8c00281c90d8a485c0f880730b3e0c6c1098ae5063617e408582d506b62dfc5958b8f173607ec3a1956727b90b5608585f90c222cac0ab886a828703f45eb406b80d6050c07e83eb14e901ae0a1846700e61ab407e8bdd028601ac1f882d480d71ab4574814301fa2f742d08bbb09aa01cc1f88bc7020201ac4f7933d172604849c08b9f06b62f8425b933d17260484049953094df184c533c5010a0e16ba356c14308ce1ab2504c0ff13cd1cd626a84870cc61cd24f3c1bb0c8e0df24eecbb1074a2f02356c1430d5a0fac07e8bab15ce2f14489c6e9096a070c2a2837d03221ec439f923a8e8304040e184b7104e191e3d687b10e5e1cfc32346ad8d5a119c0a1418183021d0493646ad82860fac35649098242188416646ad82864a2c07e8ae7178a06ec0808909165a244c1ad8b9d096a243439d872f0f161ab2489c0fd178a2f7c2f98ae7096e04040a181150c22137c7fd49098632330a244c3a502d6198c905848907ea0b2467d4907897e483a435cf89043a3e5a0a1c14301fa1c2e1f78bd6828701cc0a181fc8aab4e442fa9490890321ac4cc42d5aa762eb20a1cbd9028601cc4f58a7302ce1554362921715ca067c07e8bd70b422edc26a81c101fe0b545c781210c42120216ac0fd17ae16845db84d5000a240c483929b0da20c4c16a8b9b2702048c98c455586322e3c3108a73024203f45eb85a1176e13540e08ae501fe12069c08b9b06b62f6c73f86e10599050e5ec86c50286485c0cf80fd000a1b445eb8903120e29cc5e18ae5253604041eac5f9022a3f5c23b85df08a9050e5ec8143063201cc4f58b7f14e62b945c781c101560db407f83d502421ac4370814517b61cac388816106b62e6a0a1c07302cd03f6385807301fa050a098c15b265a08fa07ec70b0d8a03f403981312a6e0ddc2aa8480826304c423880731212050a486c16124752426098847100e604c407e93c7090104c607e807302620fb40a148a389764f4421a8ff8826304c4385c3ed01f904c65ec80fd039604c40398b7f15ca2e3c0dd812101fe1c2c1ad8b9b02c20b2c6a587990e7e377c0be8bb701125462385c13115ca03fc5c78621024206ec3738e7f059916a62b0858a87ab2f0c57288f5171d04c61ea846700e604c40a1431183ba078418845a58ad64a62098c0fd00e61b141b385a900e61b1407e836702621b9ca9b83d5027a06ec07f85a50bde50fc451870a8b4b01cc36280fd06ce03fc0dd81310dce00142d88481073225942d285f5287e115c385cb7d05462c9a323d58d028916a656682a315b9169659882a317090f5603985a50b523e4c1ea870b0c8d1f6642186808e6b1fd4404470b8dce041c2fc943f03764fb2323cb7d054e2e922d4c0fd00e61b141b383ed0901169603985a508ba050a2d2c0fd00e61b141b3845d09032cac1ebc2a316fd0f565bd82a717450e662b0858c86cf0c64a9b413197060a8c59740fd8262119c07e416d8b52169207ec0730b623c042ae80fd11fa) (ReplayFast.packedGroup 6 0x17de06f8059018e17dc035829d15ea1b141b3835b00d60a745f78be713ee058441145f780b2157603582af067f0a7459d40df80b201ac14e85b1000a16a406f8c1f0afa1b8c60b833f15f20d8c25c80ff015e228c39f94591821156e25c80ff013254c219fc059183e30149d48611067d037e02c80c707da037a1c3c56b04a50cfe08a81072001037e02c806b053a0acc5fb86c5018e1b9c035829d055e2cec60c836717ce188409085f50df62bd2063c06b056a0a742d88f010aba200c677928b063227cc063835b136227a44fa40c780d60a7415a85b10aba3c04677928b063227cc09086210dce280c2fa8641140615f4366883110661e4441682f91f8619fc16482cb094e19744fa89fb02ee0d64ac4856b269d016603585a300b2031c06f8aa315860ac41f689a681bf031c02c806b05660ad455083ed1341031e2ad83ed0ab60e1c06380590b4601ac0028c7f188e0aac5b586e9038647d42d1898501be4f5c1be87b10e7e0e642ea8b13094e12fc04c818302c631da06fc6e90386168c2d385ab0da2319c06f8c29067e54ac63940df8dd2070c06f455b870e031c02c85a300d6416cabe806b0b462b3453b80050ab601ac2d185f70562070c3748a2d08ba54ac51a45f780d6168c0028a23187a07041cc845d1882048c2fb8269281917de5828101096a137c2fb43cf820212d4a984387870e0fb41c385a3018e0164035905b079e0ac452381c3104e1eb441a871908ce28b238cc6e90be64e8422e8a34879f0e1c23385a3018e0164627806b20b60e1c61e83cf08ba31021e7ca2303821b84a954387818e01642d18c7f1902311c37081c306fa1eb43d5882d245620d43709144818f0e1c1f6838723ea031c03582b300b216b44a38c3729861c649eb85d51606129c25f81bb1886058c1d2857f0132060c3e983ce8e3300141c3806b056601641578b4d187647d44a392670da22c0c0808099096a1c644828c208e330484a9845f78baa47547fc4387818e01ac15a82b300b2168c0028a77159a28841c3855b873223e21c3c05900d60acc15a86651442031c4db806b05660ad450d80050b462b3453b92670dce16b450c8aeb0b4e1b440dd810129860e1c2ea84bd0142287c1d88a36870f17bc2f08909287e281450e8203217d031e1b2805980b2168c0358005018e47d42ad88a915922b0c52b838708ae0e6455e88f90c3e02a456543878b46031c02c855b14ae2b24002838700d62ad42fc810b0bee0d6c54c8099096a061439d878b0e860bc454981e5158229822fbc06b000a16a44da455b818e01640358005055e17dc38c846706b647d42d686cd0b2a1b4456288a71552297c54b86e724ce4f5c26a8ac1152218842ad8b93157d1c6606385f700d60164157835b07da2b1452a8a5f15662a5c56085f902160584548874305961e343c3873f0f221e746a58341031609740be45f7818e17dc002805908ce47d44538a5524ce2b1c2d68aa90b4e1b348ff92fd0f4e2ddc55f45f780d601640638005070e168c2d483ed14aa53ac559810b1369031e02c85a30b5a01ac0638ac915562b0c52b89a7037a0ab404880ad14c22b04549836b0bee0d6c54c81610596489455e863b08ae2ad231dc1610bf2042c3a1956502f917de2d180c700b201ac4d38ac314ae02442338ac9159617d400285a914ae01ac55a81150c22042c772924d1369031e02c806b000a0ad431d89a9132a269456086e725162674063835b133e17dc23389a28bef17e408587430f1e276a063c5a30b5226ac2be8467135226ac2fa899513460454308810b200101662d180590bee31fc2d68c5b09aa263c4c6806b000a2c640dd80c701fe0e1c38c835b073230d447c939702c231b408a817d096a1cdc3f9848718f612f47fc82691f051c662d18b1901fe001463f806b0b52320c38c845718ea4e5c25c81232a611c666418c6d0bf626d21c3d24d23fd031e1bb8a4501fa2b046168387024203fc06345f78bee0fb438c45f780b201ac1578b6d162a2b04615879b00b21c6458a80ff000a01ac1578b6d0b4616a40e580b900d600148ff85f7249a14d45c6479b86b627a4619471980d60ad402c85a3000a290438c89c31582283c3cd835b142e27a60b089bd8596208e07f8121037605145c0872d04ce1e24175479b938603fc2d185a9149215f42338a49145e045430893a6820702643cd405982060fb408180590b462c4c411835b186205844de8c7308b2040c411835b0b46016458980ff00d627a456090b293d3168c02c806b16d607944f48c6728224dbc0a348238b4601643f7cb1300d62714640410380b2168c2d6806b000a040c560882314224a2c233835b027e04541cc80a10fde048451f8a2513822c340e0940c944b06eca068a24947f09a41338ee2944b28b46178c5309aa4e023f7c13f141a2bf461280910bf21fbc25a948f1dbd28462d185ad1626315c51f8c2901fe1354090938106b630c2411c0590b46208c2338a07800a16a4035813f022a507c30889b520024934abb48238b4601ac5898c81147e182607f86e10bea0244304410380b2168c03580050d9a208c08181f1251603fc503846706b601cc08a85f9073202846aa8ff726b20a1c937845d0c26523c2ef83a10946554c5124a0780d6040c06789c58dc226ca4dac1150c223e241349000900f048431086e70376)))) (q (q (ReplayFast.packedGroup 6 0x311c18d87cb03ca40247318e65077a4972244c48900d512de2b5825489132dac166c29718290a6606d80b90311050e04181b681530164239806b01521b1402c930b02860a64159957c853301ac36280592616050c14c82c7856a288214cc0a90d8a01649858c46828701642398142828f49f410c414380b202a403580050da2050c15981471afe47d44c28c7f1852499c2328c730dd2233c3d684b71625051e03581430566016405486c5261655a20a1c059038e00140a180590d8a4c2c62480590d8a4c2c002814701724c14926846518421b1402c930b0152311c3738c3f0c3e11bc14c85bd18750a66a7a93c8828f051c02c86c526162fda0a3c06b053a02a43628059261609dcab440c78a7a08f2054c05908e601641f785a30d8a4c2c03580a90b460a6c6e940a993fa0ac4534405981520fb4244806b018e0164543829d1585037e0858a54818f12240358147052e031c02c80050d9a1b14163829903122dc41ad80df15ae2d240dd80ff048605841cc809902fa1cdc3ce83450d561acc3318b67097a1aa42f782cc8533122403581470532031c2ad8c470c12156e233848900d6051c14c80c70ab6311c2ad8609858e122406380a900d61b141b3860906b62c6461689e91869156e02c82c70d8a02a4002848907321b341f484df14de1aa2163c55b091201ac0a38297018e2dc45b985f50dc20b1c56b455b891201ac0a38299018e02a42ad83ed188d156e36280a906ce1224063806b0f1a320c58c8c2d0242156a3c6c0df08ce12240638a068f0f03b40884719a7260862356c03d01460f3e00d8112833706ec0c3c0ff0301051e063805909122bdc06380590912306c0358005033630740a383990132061c06f835b17e203fc22b8161174e048c605418783762fe4374956912ca17bc22b80ff287e302a0a3c489018e01640dd8c1b015201ac3628c030202026425a891317f20f3c0c385f902421cec5f4872f106a0d9c0a38643045e2cf20cdc0c700b2122460d806b0d5a066c2338c028d5b031c02c8c1509130fbc054419b8dc226e2054c05900d6066c244871905360a744d380a9132a26941ad80a1133e0e1c35680990486268c08a810b1da102a638c819b00d60a6c14e89a7052e265c4d48059091226544d2933d133a188405489aa8e3301640cd806b09120014545899b055a0ad452d8a89150e4cf453d871906b6293c050809514fa0e1c0de86ad0c762a0a38cc59d149e2a342c8878c89132d0414d82b114fd066e02c80c709121c640cd92d307d6122402c8719033601ac3c3829b14811e1e02c80c709121c640cd92d307d6016460b471980d62efc38c87868f1b160404c84b90142137c7b5478780d61e1c4fe83eb177d1e1e0358bbf05620fac5fb448980b201ac2448bbf0f0e0ac41f58a688f0f01ac02c8489177e0fac6e9471985360a641f58a208913031c02c806b0da2122496985a10e3231943c38af914022ffc04880ff26da13543c68dad033e0d6c5f9836902c205f439b8711024604846068beb23be420c22a478d940216845ff84d500d6538c57c80ff06322fac090938106b62fca3c3c48900d60a6c520871980b2031c24483eb25a51ab603580050b921ab46aa86031ab2164a244c19b01be01ac02c80c725160d6c1f58f01216e0c640dd80ff230e1e643c9873f0f3e122414d8a15141a090c0b082cb068112265f889ff02c202440be419b81be0fac06f928b03360c6403584890536031c02c8a47141a1bec85b419b80d6037c02c819a891301ac02c80df018e0fac24446fb81fe06ec37085f51211122660e89c5216d066e1f5884681bf037c1f7860881bf18242d0848900d6037c14d805914521354059806b053626fc0dd829713a60db407f835b070e284c12181610df60c6450581210596066c3d283408df701ac0028f9d2a7a4cb47764609891201ac06f8297018e0164362926906b62dac5898c3106ce090c0b08c2905961d749e183408913122406f83ef0c11060632e84b102c60602166c0ff0376190416688391066064439f878902fa099c178460980d60a6c521806b0bea1b8416389be8913031c3f743d581124e8a0a4c9f9055a2ce206fc0df00b201ac57a81bb01fe05245f3812106b62fbc4fb81611a961e643c9873f0f1205f413382ea829301640638c150b422ff406f8af501fe01ac0dd8005123e167c2ce891d0a221b3436286d107aa27f41b3835b03e22cec1c38bef03ca05843048603013205f439d87370f161e743f982eb09120b240a48c0e8c13300408a85f91eee2e5412f86a31f0d0f565fe84d515ea03fc48f891d0a220ab459d8319242e067c1ad8bef2702048c604845907aa30022fbcf7704be3e1a06fc059018e037c1f78c1481bf016457a806b13fa182460c40c780b2031c1f680de8a6b097c78c40df80d60acc14e805917ee037c02c80c700d60a7415786c506b614d459f8af917e60d9c0b089bd17d514d606f8059018e01ac2d880050d8a17dc1cc853506ce1b9c1ad829d0df62bb4577862102420b2c6a587930f221e7c41893710c822bcc2f784bd0ba91bee362953703761b9c14e80ff0df625942f78457121250fc5f246fb81fe0a7408a880717c615fc25a85f91ff2523c8004535800a16c41cc805901be031c1ad8387039601ac14e82af03e22b3c6aa80ff170614d401e80b50145) (q (ReplayFast.packedGroup 6 0x75c5674e598a5250aa0b6c5ff0c0a05b2727c3730c561b726efc087295d374e31486569aff3a7c133825b1e3935668d1821899f7142427d85909987330c17482e51f792f4e1a78bd299873dec173902e986b168c8e88c35051d32d62f282da990313e431b4c7b98f625b42fc899298f717ec2fa896a98cb3fe47f183bb1fd902fe14791c1017e085a62dc013017a085c8e84c57a38a30fc1da4c53a20a43d41e28f2a8bc7179c2f186dc989f107c8234c4d88464172625c429085e3e0a624d3f7188746f4a2f4c41a962471461fc0bd238130de7b18f6d07763d5a61ac0bd04ad30ce2b1859098633f94171911a858349d416045dd863218da2edc5dd0bb61b72617c60f08d21852615c1c5140f1ba4503837e985306f40488182984f14b430a4c258cda0d62610c1c505620dfa60fc0b32561112e080814523d6112a313c6270c4a144260ec5970b8503560e293cd01a9306e15e92e69833048c30f86e906fe1eb439787ed106a32549e284270c81305637c9536940b4b4497345c58dda1aa2032c6b90b89018e76682e71dd50006032800100c5200e5028802981b165c5f2466989ee141c33449aba98e3032334c6691355304654591672aa930365ae85fb16e90a560ee82948ef3071457d459b838a0dfa140c59b26621de41404ba3825e056a429cba310a60af41588bc497472e8c50d4a45948a0ac45ee4ba3945a0acc4f248539746214c61e4a8b951645ca5d6cbad0cca31325c0cb8121ce441c2178fb4981713d4a224c09a1ce43f42128fb497ff06f4048936097f31b94991939097ef15b41d84bf38ac6162a5f7c6cd0d8217325f5d32f26621de63ee877897cf015c0584be58dd64bec1bd477f809a16dc28a822f0efd2f1e07791a497830aa499f4bbd853a4b3a5d8cd5517612cfe2b58b3e958b149c5624a5b8ae6296a4dbc1c1136d233e37388ce91db19ac4764bbb8a423efa207c56925f904ce099840e972716b41c98b9302c92ec68d88b19214209847974ba792e625f41fb8968973315a41d84b93803a499a5c6c4af18c12e1e2138f4e9517465c2128ffe944b2a2c512928e970714ac0524b8197023eec2148fac970310b421590ec96ef0a7c15c8c0296e71d64a58801b24ee4a9a5b3c6e7287d2d160b1816116892d3e05c80da969314f41094acf8abe49944074a87959e2a1a4f3c6eb13cd2d06a4e8476967f14f49f84b3d9d16436c113906c963346c413190a0960b4efc57fce95045a40aa57dcafb25cd2bf63c6839895f74b5c51a4af9a54e52c257ac429083a3afa579c279152d2b3e8048e771cb12b3659c8b4b054e2d6a565c52320d12b1e7e48fd708463f3a554cac71cc22aa47524ac7958e4014113903c958f08b410f907c958b147c28c9066957f146c290852722e12af629e8214955744342178fb8955308847394a99a426149429390ec952f089c9b34a93952610bc2129148952744f4213913495232a447268e4f0846395a548ca91085e109475f4a919d6a109c7564a8795223a4c5438e5c95232a4494f9002952308b410f907495172a2c9474a8d9f623ed41dd8fac9517109c21790e495130034a4a4a87845a08847374a7f9d2a39741318e7c896f0a1c25b4a77809a012c8384a018bd62802537c0371c99296e28f922694ab4e8c2524a4fa052427c1319108948f35540354a1fa046098c84d478f943e1e3a415c6eb0afe20aa520c00f003a028a51bcff108463f7a51ac6eb0b8528969038fb282ff06ec0bf482b8b8620ac3d9837e9447128c20c4a1f838606fc52a4a1d8ad20f641d843439a9606441a14a19897e1aa241fcf4d273a20fc1e683c922c1285e228813a8ebb420ca4e4201809e080235bc0ff02420b2c0b093810eba1adca5f8792942715ec9ed49c38dd2270a508c7770f2d1cd62548734941f08fc181823a9417392495c8cc4940f51fc9d04a05a876281461e49b7838606ec4db483190623242502c2a51805200e50d8a2d054e27e236cc6d90dae200c95b8218940303dc20b49fb897a1aa24fbc5f50bf228c2442c885054e21ca4f9c73f030927a68f9806093b7003c00e809c938b12740bc49c38dc2312a4dec5290b11092636c86d701de092242dc85b229d26e6282850b0b5d26d609082f49357184c35449a9854e30024cfc04d28b644ea4cec3bf1fc5263607f8b0292cb41ac482cf8705ce40da47cc5e105b9233e3748c4691470b947e248238a6e46ea403c02d23ed200e02981468fdf187c3108c268b73311c2dc8c288c13182458147d380360b7a3e5c19f2a711e3627a878c8f37051c11d47998bf217d455c478f954206ec581454582461512155c0eb055518263048b128f1b13dc2d74609854e2bd2155d3cf0a1a0b720a3c6d90d9a1b5c362814682cb15a41da40a98bc2494203bc07900ee06da02cc0a90b4616b402c82ab02c916f636c86d7050e0a245c3414982920a6c4e643878db21b5c1c3948b23c1156e004800b01851226079834905b102a60548059055602840358847000a1b1415081c9242e07c42e4859d0db21b5c6aa838704aa0d3403f94aa855701ac24482b305560164054855b0b4615762398b6a8ab71224054837707de0622244c05908e60164054806b09120abc2ad91d91699156e054855c8913001402c80a907de07c40e3806b091216ac2d380b901b6163497e8b6b2772) (ReplayFast.packedGroup 6 0x1640948a5d031607942a4902884df0b9c8164129824e042412080b9238204a41ad8a95023a2adc9708ab50dce01642ca943903f22b0454793dd0f2e20942bf85c28253072c0938109048202e48e086c5242e047402c9439258e2adc55c86110f320d8c3b6826f220e08d413a902c824f04245418243152a047455b835b157218442fa8129024d09d608a8fbb04c207941718f3114ba434454483192402132c16e8fa50a0e486a093cab9156a15f414e8135221904769e38a5d021209040e5836f023a2ae453681e504fa2ad41578275017250e490c8291151e0d6c0c58015024e0b6480e4275823a2ae45368275021109f6536810904824b8413ac35b1506090c54a411d823a29b20fdc6e31425047613e93c714ba07942be82af182a0c740fd884b0ede09d4044811d23fe2a0a0fdca8f14ba0abc2be86e303ca294c3b681090482072c1b793db0d064e0c54a86b30cb22ac426c817706b20b247038a8303f60bdc3c9876b25a904762cc82af1096209439441098396042490c811d156e184408e8ab90bea09fc9458ab284ff29b408e8ab902120c6452e81e51bce09f60948ab484df297453681e515721db46f3818b156a41941f584cc823b04240e586f306ce29b452e811d243207941ad818b04de01642d3900b0da647fa137c3670396485c0c58a5d14da079490c811501720dbc14991c1060a0bf48ff8d450da62f4c27b85070dba184c67c847f1a91062e92791fe823b04240e59219156e0fbc55a81090de60d9c52e85490dce2a0c2cc8a6d052e07942bf826f0b7616fa084ca5306de226c44f8a8f05f62ae43798109156a0d6c54a816105960d043d087a30f2a1ddc9b28aaf09b6047417c82f7032a07e49528a8303f629749e3818b04fa1b74318862d2566173213ec59500b209fa0c5c69117dd047617d8ab90de6042455a8a8f06b62a541658a5302c20d043d0879526ca2abc26d87a30eee0dbc30c8621156e4f1c52e82831506168c84686910db9042617d8ab9151e0424093811d0c46118c55741278596049a08ec2fb1572294c08e8161024f0d6c54a411d85f62ae45368109278e29741578a8f03960dbc0938a8301720d6c54a83410f421e5417c82f7023a07e41d041278b3207ec508827c82130bec55c8a6d0de62a3c1b581cb018a294c44e8899156e188437383d5152a058490b83330596086c1a087a10f3e1e2c3ca93dd1a9607e40cb81270316150c2a383e504762a9c0f1859705da0bac40485f1021219843a587490e2a1edc3898001072e333414e8e8c83172adc54783d5152a0b2c529816114da0d043d087951a96062c3d1876f0f4a1cfc41a86e70c4218fc04c857f04e60ba40be43d585f60d6c55c42fb94da1db45638ab50dc62a3c0e58a5306de15f435a82af053a297454193c701722adc02c86210bea0a4c0fc94c90d0e21243ca82fb0316064408e83d503051db625c8a528d6b2a3c5638ab50eda29742be8a530dc60794137876f0ed6212c41084b90d061ad42e1476d8cf64f1c55b876d022a18442fa83431f76428c54a82e3068e43423b6cab70afa294c137876d0ede1e2c425857d0cf617d417886111f864434816817b28063cc217ac51928b50a0e0fd82f505ee065435c8282958f0fac559412987e22aca08ec11d02522b1c0db4e07817250e48e081b70b5655026fbc4f50a0218526f3c2af0afa40b4977910c958f136c557414384a201fc0a14a1194220bda549ca93158d373e500949c9b6b356c68b4d9d838630623a8c751036d362628584fd0b2130c60f18cc3186135be28f85190a464672565c519159531be2bf858118dd356e28484fb0b110a560ef82949a7f4a6c2e64d1789be20fa674c1c3038a2692556cd171b9e2ab469f8a3b007202c4024851907160e5c3db8d891ab62f9c70c90091b6a08d46748df729da533c6b786cf1c2d33a65568d3f077e0ef467492c51c2d36266e786d7036a136426e81f91b3a019c1d98df7077e0ef403a8ce91c2e53bc6b74d17955a34fc51d8dcf0836345c2128d891c3136766e78aad1a7e28ec01c8d9d07160754381804f1bcd3626a6a8e06995f032c3bf4aad9b9e36242d88caf0a4e2ab4058900f009250746d24d89995e40dc293803b155a135c26e83f3018a362411491f69a2f10bc21194ff1a2d40de0268de6955b40dc82d8aad207a416e6b7825b1b1140f670c82e91a2e36241338ce900f600f405150379c2e09a46c44d9d81c603846ce500f816208ac6c450098ba617446cecd9d29e2381a413c6e5104e1eb49d287aa9f8f038c21385d108093f068048fc708463f02804c42f084a4492418c51b045a369499594a086870b2c310865f068620c2802c6fd0b990d0e3c8879d0685400e0cf92169fe30dd42d586dc9f7b12f408d417582ea3ef27e7c0ff16153f169ab93d89f7f51fc31f4eeb872614a47754fbd82e200927d9c66b09493e960bb930c9f2f102425f94b68cdf19bc33985109f2700bc73fc5231cfd3d8e007802102250f3e00583ce9e9f46ec6bd4f4d807e026a79cc5630aca1272775c5650a210ebe26a84d100ea157c1d74ebf89fe1632752c03d25b53a7e21c92829cff108c1cb92a109a2134c2e883fe87371354269839a9cfb4a8473cc4d109a6038c2004e77809a0e72739c7551b4939be10c850105b5082600a820905b10a060598280959f))) (q (ReplayFast.packedGroup 6 0x24fc4218fa5125e15cc25c81bd0126213c37088d28f4f1e9c4a34843928612e40c18919074a50f491647a78f4e252c00f801107260fc404e8d168f4f060c48c8bc110ea1e9c1f4893e8f4f060c48c85990dc612e41c9839509aa1e9c4a18fa5125e07ec421889727d5060e4328183110e2b7449f88bb129e135445a894b0b2e1b8c477892f097207ec42193eb128e225e44b88d291df221c0c18add129e22d44a58865127e22ec1c983951f4a1e9c4a148b583062b741f88946868723341a188b491a30d1c0c3488783062b74443818309f614241f7858c912312f44a648879176219449f81830172007c0088393072a23bc051809907de252c2bf8f61074a250c60e8a5490df0e4c6da47c3842e13ec00880a5150d060e0c187c31249218618282168f87137c46341838f86249443781828a8704841b592f726bd061e0e4831b025e2fd4189418390c206f428684fb0a12140c0c1854327d2245c28684fb0a12140c1c98395263a23f41b1889112223e940c388fe8a8721840c1809311a2143427d85090a06150c15d890f07d64fa22a1c86511e602b448b81bd0a1a13ec284850327d20fac48785970a85060e0c186fd09f61424966418390c2024400f80110136129c43284fb0a12162c4438ac103060ad4388c57f1e5d060e0488393072a2564495818312fa3e941b1418386d602b426a81bd02c6060c39b8711024222a498e8984910f218400f801101364aac27d85090b16024444382b51dd23cbc2be81e511c5221e4a088e090df1f0c492888710de1bcc353908c911724a4a4e8970910f007c00883eb013a13ec28483930b1a345a436c3a512a1218644183eb10ca21e4430886d09f6007c28480110136221c445835b0d4e095c2c98bb0910f004443688870a1a008c27d85090cf615f482d858b10f6046430a810b274d416e25d87a710fd413683282e322513db64c386e71309379e22c863699f743e488283bb21d524963e1801f002202744924c1d803e1424366866d04ae4702492d04d124a13ec2848cfb129a1634379869106b6008c00c801f0a12140c61a825702f2085c96481a1036a06bc90b830510a925361c98395296d25060f29388924b0e4c41f89251582086c1ba850d004613ec00f85090a0600442c685910b461bf49f1859305ba04441ad8257259206840da93bb248e1a4436e8637088e39246628baf0fce4fdc29b851928c524962d88de68fff3db476280cb220d1f5e97687d70ffd1f0e4a383eb0f85225e1ca86210c3e2494a4e89408f87252c43a87c3056a23ba3e1c86f10ca24fc4a58875129a1f0c43a801f002222ec04e80931e4520a604988ba8f8702b441487c301a6070423988968f8702b41df83cb25da1f0c60e48298b2e1c7439287d510524bb41de85c2929b1b9c469c471129921be1f988658b5a0e4c06083de853f219415b829f10dd219643282a511a541361c9883e9bcf13ec28483931bcd40f606091be92bf007c008809e924f249ca4e895e9a7f367c84180f302351fce18e862b0626067c90c47d989ea140469f44858cba121437085f30fe61f622f3c5e7082130f661e89d2a06f1bf456392169df34fbc77c500f83921bf418d9216a0131b7424a8e188d1f1a6c34786dc9f87072c90c4e198bc6105a33cd57506a219e270bc6911815379e2c6883e9abb1a44a274d4b8d2204d212cc56f069e0962661c49508891f9e66187e6999b15842b186dc9017202c0c44c3d85622d32618c5272629202e5758059142103f607e880a97eb1b0c90b4a1b8572286a5ead2670a22159c8e04bad827e042c52b4b778ac2159c9714ac5a6b605945624b4b89ee50a2563cbd307061b72562d1c5051d2afe55f8ac5209a14548254ab98bfe18142884a4583424702332cbad148a19945ea4ab1945a2ac45ad4ab7a6b64712558c2b718792abe15d82bd169518a6314863506652a9e5bb8bf5054630f254dc29323a22a5600285a880ff159c03f421d843a401c112904a843b08ac10e9086951f06bc1494a6d817602d41da4a539a8a028a51ac109153501fea88825300fe0a4a509c6a11379284605c8292913b159c369489b8dde423244cc06b0b99212e31a90be904343441718fba8fcf30c482747a5a21a3cc413290a28f4707245d1476588324452394c3cb218a445c1e591110f423a6221bc4370e510b0e3b2877d05851e860148cae8f3315b424883b68f2f377c96383b28f2702041ed83b28eef12445fb476d892613123b5c705294d1d261e894a68e53177c24584168d6b080c1494683837a024c8f746618bea1a1a31fc4f70a0e1852038c22d00e118b613c95148be3122c6ae45bf97ce176a2ddc4db2669151e20d81151701150e371946887ab12d448642fb8a52163217cc09929190bde09c863523be0c5c176c203066d0a0e0b8840d093d09fe2bf8a3484fb0134111853b00be53649bb40658dce1eb43d78835104a01943224275877a1f9a094c52b047d0426559810908e22ada084cab3158e2ad408489a314da0ad45298091037a04a42bf8a5d0a921704414872501a602b41f08aa6825304240508ac7156a1b9c08489a314da0ad45298091037a15fc8f78a8315823cbc09a86a3022a1a9c1ad8f311da63cac17384af1e3e4dd45584127a6a220f208ec29b0156034a084ca6d023a2adc0848241024e02e497091c1156a) (q (ReplayFast.packedGroup 6 0x466a0f4c185031a23320c2c2d10cbe063408f81e909960a5c28684fb0c1a057c00f801107ee258417883fb08fa02740c283f10e7e25a442681fa88fb0e4c4378f5d07ce21b21fdc089012621bc1f8887a87ef1b841c983950be646248ca916f0d020efc21289f310990b460c6811f03d2132c4c5811f12da260c0118011072a11cc08988ad0202317c22e8976852f12e425a896c830b057c370818d023e061463d8681109220d4320810b05a107a60f4818d052e007c008809d07d621ba14bc3ed03d3063408f801f00220e4c26681e90cb20a5c1fb80a3107d0fde27d850907de162214bc161031a057c08f89631316220c25a86e10be63f120c6c18d07ee0a5c9d1884e87ef0a5c44888c707ee007c14b8011013a22440af811f0a1a008c27d86130232239c44143f7852e2244178c11f12c50a5e1788297023e11f41fd83ed07c2007c008809d095e0e544a888790126137c24383f71ec90fee178847d095e0a5c08f83a507da008c00f80110726027426f84731eba044c04983fb10f511f6178811f08fa12a4460447d88fa047c460448787c211744a9447d85e20a5c08f84730046004408984df07f60e941f088be87f70e4c1ca915d230210947f4438988a618da168c15f023e0e5416842f185e225f414b8339003e14241c488ff04ae15fc23e824312360fec0c1447d87261c3a1fdc97d023e25840af847308ba0fb4452896f10fe070415e8c1887130bc427d85090b190bc61f58297852e25ea177c6130232311214bc297023e0bbc1f7815f0dd2047c4b184a907c6220c28684fb0a12140c4ab84870ff61ecc61093e885df258c0c1891f0952510c1f1895685a3187c3108926852f0a5c4c282d112ae21947b6836902be047c4bd84d10cc6222c4b1891f1176220c35f8809095202ac154858f104a1fd42e192f510820f144b880d308ca070445342d187a20fca14bc3e512ae3db44c2859712f60da40af811f11161cd44b1415f82be261a13dc059200907a61c98395099a12720afc3eb023e25ac28684fb07c2256c26f845d12ea07a44bf894d0c1a057a0f4c393072a4f820afc98f023e25ac1ca89931ab612cc2bd919322da108c8cd411f823e057a0f3c6f32615047e233811e832314646f6853724e1047e492846f023d06063799536823f060408f8191004600441c9839502221114453818d0d46345a0c8c181023e130445341818246187c08f81810f4e1ba42a281c30dd20e541be8c7d0f5a03ec41a86410bde111426088c68303047c0c881e7037606020f3c1230022008c08883770306007c284825508360e540a2872b0e5a1cc43f587390f1220e49e293d304f611144a685ef287e190c373829703ce22cc25788fe83cf0bc40f481e503ce0bbc1c9945f101a204c3f087bf1c260e5c7ed42978a6e13ec008859307120e4c7ef8fe91f063e8c28c81d30076157c1cb87b70f721d2c38483fb0a96079447f427b8a1a13ec2848503094e13049f480af118d064607f8180823f047c48b811f132611bc456850d09f6183c13d87a70dd20644466427b89f600442c9811f08de22b4286860f0046006400f85090a060e541bb818304aa0b4414b831905ba08642aa8445094e13cc13d847d0af33ddc7cd82e51f4d09ee1bb8183124621d41c98395048624ec7d2898309a2233407f953104c209ea2aac0110046044214bc2d1003e14241bb818304aa047c49184fb0022164c23788e306660a5c0f2900b09f600442c988ad004604441ca839306ee060c491824312763e944c1949d12ee134c47181e5255221d4279827b08fb03fc466427b86da0e4c1ca8f7f1eea3e0423e827b067513ce0dd88cc85a3007c28483770306095427d80110b26047c16886fd2a6e026c25dceed12550b4600f850906ee060c12a892309f626442c5829d212e407c13190dc8303119c463415f88ce261a08fc46f03021e9c0af86e509f600442c9850d0c1e047c45588cb0323008c008839514120444538411f8dca047c0c88c9110761ecc1bd8c210566229c48c88a88323143427d85090a060e5430f86211142527444a411f8bea1b941c483952722070c2aa87ad0f52209c359861b0c3a1884397878b0f3a15e452d8bf9094e111407d8c9505e20bbc0c8811f03a6098c27983450f0a0b420afc6e50a1a13ec2848503112624440af8554830311bc28684fb0c1e008c284850300220e540888445125a224c48888b3037603fc9f48181097623fa496c4fb0022164c00f850906ee060c12a84fb002216440518bb09257425c80f82611e4124a605c86b4924b11644b8488b872a187c310888a924307e460f491987e22172487c18d1a2d057e30f862102bd21d61ca8123024221d2479d0d321ae23be1de90dc91a7060c48f48bb8b2e16644ab8865123d092e7d284c880db01b4130855f049522d61588091291906b60d686dc912f09e4567440789a613442034887a3b61272037c06f03d5080629d820090eb24b4a4e8976908709ac04488298ae62c623d3c94707da257c43a88290f4e253c4a388911286060c421892107260e544438f2708f23ca2443c947110e060c42189211e55221e3d3894f1122250c0c188431242246443a80ab094e22ec0de8163255d213e1c983951f65210e1f589468f4f22ec4a3867b0f4e356c42183f110e9210e1ca8393128e19ec3d38d5b07ce) (ReplayFast.packedGroup 6 0x21b69c980da858709741618d56873f515c1cf440581c610121abc66f06ae05e2364c6c70d8a50040db86c9025e04ac6a2821890cb486c7d245518da21b1432b454f887249ea273c55109ce153a008c01117a921760088ab88fb300443ec485980224da2337c0110cdd05d600881748c4f0044313416d802205b242bc011279d213e008920c90830044933483980224aca413c0112535202600888588ff7004491747f7802247ea3fac011243904ae008812a826f004409b402580220092288c0110a211fae97785cc8faf38b493047898f1246b23e1d1c50f2e2e6461f47b39da20ba478e406380c63bea3d3c287148d1e8e13382691ea91e2613382691ee509be137901c8f0b3e347ba40658a9201920d6c1ab0359187e0e2861e8b7f50042df45bd8cd628622a2c6e90a890e1e2de8386862b05bc18a47358b461ad2398c52715951cae18d87a28e1f071460d46d99abe0a5235fc07b17a51ace0088277052a4ab2343c03b10ad0e1e2b583868557078415546858bbe494a340c1d72461197e1b592248c8712d45c6453d8a7a1b620b5c16b2471190614a8641054a0aa44a44641910a0a5230fc2a506fd187604a857f0e4d186e46284b112f118363d883788b5b12c49af44878f621f749984295890e07740ef9439052914260ed81dd04750a5624382950a120fcc0ee81df23a51606612835c81ab02b406a41058a9204122aac50f09fa30ba14ac0c10b5a0a52284c4fd090e07740ef93e50d9a0a340d4850f1726137c284450d874a1f5a284c50f0042076c0ee84a308ce11cc22e84171ec62a1c11d88db11aa23644469563115d121e52088e5090e142c27e858d08f9140e7dc84fba0560b8c86744f38a1613f42c684c183b6077c4ed8bb0890f0fac48e44838ae62ec223ec1db03be2ec21fdc2e302f90e569498316831b05dc0c643938d0e1aac3424343956e50e218ac2d306b10be62d6816485df192432786dc853f01f498042978b92172c2ed41fb8a4e146481441b1837e06f4510418d83c2077c33b8358830b129424f866b0999060e79390e3079643e20afcab1155e286c4e641058dd64b72011c1c3140a325200fc523072d004600f8475030a00444534019809a0bd2008c18502be060c0118019123e0a74082801082bf008c00c82b3038622ec415410588da007a011c01f08e2143427d85090a064fa200cc019003e11d4238846d002300440118117003e0e544538963144a041c3298faa8033007c238850d09f61424281829707de006444182b127d1006600f815f020a006428181830f4e0864193823c82bf057c00c81050a061f0a0afc01f08e2237a082c105003e07ec329831d0f4e0c840c6846d08e20a5c1f781b102be227a0d8c0110046045c1ca8a250362223c15b885c852f007c238898483f7007c082832109f60044052818d0ca607ec54382fd08da008c00881171c9107ee00f802300220e5423681171522235a0d8c39511be258c441805b1521057e46b805b10f504160af810511c24aac9dc415f820a07ec00f862b06e6143427d86f507de06c40af81f92552168c2368657211a2f9c14f86dc836306c400f86f50c560dcc28684fb052e1b7423686570b9a0a7e3448614852f168c14f90d30726435c2e488ee820b13ec008810483f7007c3d386f9030607ec954900302bd07ee3d3801f0df218ac008865703ee08fa0c6c475003d0616238801e82bf18ac18a411f884645e200fc11f07d6007a08fc18d023e057c25382f9129a0a5a0afc18507260e540af8fa5126d057e08f84c5031a057c08f850d004613ec008839505dd007e0c681fb072a0e4c0c289391f4a25f4254815f023e23240b18985003e25641d2845d174e25cc24187f70fda11cc9e288a8803f07ec4c283950726061449c8fa5031a047c1f4801f0022027426f897d09520d0c22e8ba6852f0a5c25988cc87e344cc7a2434387260e548c09165077e3d920fdc18d030a0d0c0fd83f108fa253449984a907f61a8c24343f183f60d0c0c6818502be047c28684fb0c1a356c1f8893a88fb07ec1a1818d072a1a9451284c1023e008c008847c89830614448893683f70d0c260839507263e9408f81fb098913060c6811f0a1a13ec309839507263e9424381fb05f1121e1ca910721fa108c873447d898a11cc08943fb87260fde882827521e90fc62f9857b22190d0e0fd850d09f6142428193e905660a7446942f9895225ea178d16b1ea60f0c8af41fb89f614241c9858d121d06360c2815f023e24c40c6896d03f625a437388c106b60bc43d382b311f50bc61ca83931f4a25841ad87a705a223ea0fdc15f03f61ba408f8395072606144988fa512c223ec4608163095e22d443d83f112c50b460b184af05f107ee08f818d12da0614498835b0f4d063608f88c103f6047c0c289310a1a13ec33d860d031a0e541c98fa512c212b400f801109960fec23e809d07e2356c63d919a83f7047c0c289310cf60e541c98fa50986143427d811f0cf618341ca8393030a24c47d28961095a31ec0fd418d8b0223ea0c2c11f030a063446041fb89f614241c981fa83d34e1494b9163078a3d5a0c6c15f031a06141a181e90966057c2f9850d09f6047c0c6860d004600441ca82d102324a52168c4df072a52740f484b302be17cc370953f12e2212441a93a083f746248b783bd0b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a62276c4d909ba13b430d8d2d249a33543168dbd299a36bc1df8da88c5b0f2c6d4461b8c36166c6df84d900ae2ab426b82e92a02340a30dc59b1b7e11e46c98057155a186c69682e91a0635c40758cd5087e468230dcda900ae2ab43538dbd09da493430d44ed89da015c55686a71b7a13dc6d484d909ba0ec41de8dae8c370f2c66a44ed89b2015c55684d7099111e623c84ed05ce166c6df44ed88f203ec1648057155a186c23c8057155a523c05882e7059232f4316821b046a358c6c88641249a33dc6ed80cb15e60efc27646418a2614ac1d48ddb0b6e1d5c13c83bd09d918b617382c9249e4bbc6ed8cf707960ea223cc4791981186ea4782ce8b9f00249b1447980ae2ab4a89867d0b9e11e46df45cf80ae51f455645c380ae332455645ad801208522cdc057155a135c26c843d29d115f62be8039005e323a2becd07005632821d5c38d0092136426e87050e061d2c3fc80670aa60eac1dc8dc68aab375c2db8d7c8a1f159c351858a8a17290c5b782ad17b50e9e26c84db059e4d141d38d1289e717442e984f31a7513f626d84d91b464d1470644f3a9e234a2277c0ad0b2e15f4a1043a583860e92260d3451b0d0da61b480b30e8a4c7a23fd44f042d11e61728d2c8753368c1738e24874f383c1748d3a859f0b3c6918cf905ca3402167c47f09dd075e28384f90b19027e351813480af0b3c04f84d709ba015c1e183bb09fa304c1f980c5194235f46e1804d03ae35a42b3889d0b1a14a42958ddb1a620d1c1728d9683af02c4117838f09b613640eb8075074e34c451d852b0056163402f85070e2a1c0c06e80e30832372a167d4cf0981015e058809f09ae13742798dc71bfe0f2428c8ce107e603146538d83045e015c6b68567271a09dc2c68a970a5201a4701804d0852516a02bc0b1045e146457983a700d2015c69b804d1c0628ec216945a813f1b5c36385cd059e137426c809f0762371c16784dd09b2027c1d883c9075233821fec04b009a01a21d4c0b10a32137426c83b11b0601242d894031a6e08ac01d854b102620543df8755072e1ed421584291c3a13b21d3c02d04b61ed4038874d08f201a2167c3a707de0b3a1d3c3bb0782375a167c3c31826500c058804907760e3c2d884db09b235f46508d311b8608a4026802d03a6146c2a5880d102a1c243828755294e4fdc3da83a9074e35a43818801113a51cc16785cf07fa0d1c3b2417b96de17d45b6409f89fa159404f85671ada360c0bd850987de02820bdc4d719c235c412e817b15c9027e27e83c3013e304a23cc7230c59091628b851b1a91027e1dd838f09fa02c42b3850709b613646b48d7d03ae01d41f7809f28e6009c01e803f083233046508d311b96370c02682450f6911366e594f11b2d027e1dd84fd0ace35a40eb8d7d036a4b2428385b109ae136c26c83ef28e6027c20c80131b9611e42268ddb17ce09e4607444d871e02c402484ff0aa6145c2e8874b0e8e20343f4854b089a086c11582251476085480344fd898213cc6ff83bb1bad13ce1e383c11b8d130626c84dd244213046eb83cd19b113061e383c919e512462488cc28963241417488a288fb0dbc37e85e28807038c212840287ab48047d2409b879a43aa007c00f01350e960918c7c868b058c2d6409b8136076c0ee8509150e218a08ec84b0661026e14a811d0136276c1a28095012622c21a2c1e103b60aa67748f1f05ca3cc20b5d0df203e0b94861411d8552220a007c3e3001d026e00783e30136155428784fd0a16141427993e88137003c35184c107c2240a010ce5d26f23a2200bc0ff1da5003e00788c5002e007428583b513b621ea00bc295002e0e94154800f04ee16c44dc850f0042026c1b7835b0de6231445e88b1116e135c0b5824311862fac33584bd07461b7424e844f08ce49da04dc295002e02ac1d282a90b32076c0ef809b127a1de49f3884311e1026e14a801701560e94154800f0b3222e4375877927ce166c3d887dd078a4b7a00bc85f001f0a5413b83a50b6226e400e8017018604740078877110221c4434816109ae0a542cc829d177a090c4448beb265e1bc41d187750ee61e7c3d4881f068a4ba435586590cc621cc2e1887d06de073c2b984bd093a1b74354844f0d09003e1d2811d003a003c04d81bd052a02ac154809301a61c7c39c85b109fa142c2c6847d11d2240c1ea846711ed0fee7dd8fa905ca3de20c6c2cb01fe3ea208ec295074a12c430d80ab023a24541ad88eb01264f9a08ec3a50962186c0de829505520634048811d0e3a1c7c3ea873907f625746d8898087f70074007809b03c2076c0ef8c2502ba0fea30dc5b1052a076c00e81df001e22241ad809b10d2190443988291ad512c61d2818d052a2f04371829510fa21a432e84b10afa48dc42843a5911a1b6443f861b12aa240c49a8945031a0e944bc461b911a1b6443f8295120624d44628091031a0d6c0de811d12f2262438f81630c361ce461446d99116142436c488b9116223643f8880911721fc14a89551206231412181bd01224cbc989811c910b016c72348838536242a1fdcee907f63c7a43fc87f07d613ca43fc3eb121521ee6c48d1690f314a46dc487589622ffa437c093242915c604882b123d1021e043857104a90e9605682b1038a025499083a50d5f034c35793390e3920ae2cb82b31055) (ReplayFast.packedGroup 6 0x227e09f8bad021120dea6f92e28ff308ec1018207047e0dd441b87f9114e4b1c2c681350a0e1a741f984fd08ba227a454c6910d3a0502453c287114d20de11d8205040608fc1ba84f9000a20dc45392c7026a1a4434e83f3028211cc3268330914f351410183750d7e544414288a5869a228e26383311143193432a8140906f35141ba80b925c61afca88834d026a036434e810d151220dc0a0489f8c9a18da44bd4b3051d225601785190fb5199e2c886670a21224e31386569123053c0aa810c911f13f426e8590911b15043fa488ba606164a444c03f23e1207671e8f6f1e123d543abc81d053a1d5a441c0852961220697c93a2904316ac410487f8aa24f7a43ec52b1c4121ee27a821690c314fc43048778dde17340028059104e17fc2a8487390e60acc5cb487393420ad455148719f3e3e8c1dd8fa090d350041d3830b09fa1442431c45908a20614262485f807e488c42ac00514a521464cf913e909f14ac3fc48439eee406c173900c906f114c29f830d027620a623a863687530ea490284c288fb036423e48218da21b1400280590ac216a442e8656903f4b1c1f9481d8eae0ad454b447d807a11f497c805285ab14a416a47798b0e1bbc14b86890ef1202631381b68ff70f7c1f947f996ee16323f4cb7728e24b8a3eac4030a211d5e0258539045e00bc28c87568f7b13d410c47578eae152c14d95048f6b012c29c94648f3f074c10c477983a614423a2c0eb004909be3a2826e8eeb1dd4083810b13291dd64d180ff13751d9681691ab22191d4677a9399204d1d2e337849c8e8f1f84709474585d22082391c26904be405238fca1f21e51c76813909d04c64412381cb892762437236ec25b1da11b661c6839121dd1b5e1d382dc877315b41dc4499893206b2363c66f09451a3e33581788cfb420c2e393448cbf0684987412f86e604bc086465d8dea4232320c319047918b60e380b90219186e0f1859b045208ac76445eb868e420a029c05300a2043207bc0f70bd6527a2fec52325811796117853924fd110e22191a08bc7178c2f28ff508523f722f2c41d083e3f922f1ca371ff5176e34885908ba30dbc182830309b6020c08645c38c56496a2cdd02d221608b474b457d876a0ecc2b684a088fb03641674049809211f214bc049052d0bbe02482ee8aab012465a45538092553a27ec049199913ce024900889db012470c44dd80921a3a26dc049158d1366024903689af01243a844c7809252b20a1c049028513060248e0688f301247f8444d8092329203bc04900ed101602485e2880701242ed43fd809235621d6c0491c9d0eae0248d4c825b012409643a98092378a1d3c0490bc90b3e024884e81e30124078424580922152100c049106d0756024880883a7012493e41b780921fea0dac0492411069602491c8832301248e341698092470a0a0c0490db9043602481b681c73adc75583c91c6d02c602485e32a11022e2b38253010e171a034c5e12951019e384945e80c34a6427b924c80af1744367404f8a02184a024c057155a135c26c85c30092106c2624049809e018433e8cc10b3611e436b81b509b61364058857d009201a40fc81d50526022c6c88d771b1a325c6be8517268a0ff441e838b1b0e1edc07185d10e961b3c38185531aca019c12a408b8d8e1b5c2e680b1036a06940458ca10aaa375c08680db19b209ac06589ec821b166c0308ddb08f211342e883910162145c024803f0c364b6c6b48dc704be225a045c6d700c202c4024867d0afa1b1c2e6859b1ade022c65c810d007e4b6c1de8ca6821b02c42db84d7191609ac5eb408b844a18b2027c0b10b86022c28b804e8117166c7128d910092018433e8cc10b3632f46ed91bb26a237b2027c04f0092018433e8cc108f215f42268ded0f6e1f043dc87050e461c6c384810d0282493c97784fd2376136c26c84c10115050603084ed08f2086c11a84c723f20804a1681230c46321a086c4db09b232649a28caa809f012427680610cfa330402b8aad09ae136407185d10afa043410d8235098e0754027814102d232841d584c9101a1a9c8dd8dd682d3013c0ea80e300920e3426c84dd1bda06443db927f0aa61f84381840500ce0eb41dc8ca68283038c1c684d909ba35f46f681910f6e154c3f08703080a019c1d683b91b05043603086d7036a1b1c26b81a509ba493c97780db0219022e030867d1982166c23c8c99075233443d08d7680c313b402b8aad28fa166c1d3808b1a9233e403080b1048a18e42368d31084e13cc02b8aad09ae13646f687bd103a346c2fe4061811633e42cd83a71a92109c36c8c93009a00ac693814100c21c6c3e0801f1a610186030822f016105060458d2719f2324c01586d9009a166c1d380e31a92109c2798391059e13b423c84d709ba04f40a08d310a460e5c3db87c10f721f8438d8709080a100c0b48d2505fa0ccc058821b28b6539ca2f41698e461c1402681d50a76088c676870300be4ddc05681690cbd022e04582e91981022e2cd865d0162348c32092911bda1edc3e0871b0eaa32f436c859b1a4600dc1d380e303a60e44026822d00be369438180c50116028467b46d99a6a166c68582e91be119762cd8ddb05d2341a287c5290a1d190602b8aad07ea547ca8783a68c5b49fc41e461b807e13b436b81b50b26493c27b82350526)) (q (ReplayFast.packedGroup 6 0x4d6c1f9846709be22e45628c368e974cb408a84f509f2379a1cac91120323cf4217891886873a8c898913b22723cf40158cae849f3b841358ffc83db0d0c060863306ba2e2c126877b018218cc1a187d506ba093c1a38b8b06ca09dc14a8375040e0a1c1ca804103da1444483874a872b0a14060863306860e543ea835d068e2e2c2c9812b0a5a05543a547d586ba09345c582350ef513c621984f08ef74d6c5628d1707e51d2e3a59018872b0d0c060863306ba0d941a3824f069a0d3c1ca8009001a07b43ea823d0ef60cc447888548ef709dc14a877b0c5e0164547831690ab09dc14a8375066222843138289108217542f684e1142e04323eac0c1072a07b41a18b8b06ba0d3c127834706ca09dc14a8375040e0a1c42a89230fa90e56060834317160d741a7834d068e03042c980050a5a215414981af04ee0a5442c84f906ca18cc11e839501f20dd44508331062e0bdc949843108ee1044a1888ec872b0a4c0d7836506ea2284a3e8395066121561b28633018208d449186a920324ad43a5c91105ce443c1358f328687030405c835d06864c140e3803f025516e63a5924c86870d9406080b90c6609dc14a837506ba0d1c127834f10aa010401f81ed01b607341a1823d03f2081c10182870a2220242dc8910920f1a6420145b986ba0d342dc8b01120e377c1234343818202e406d81cd0c6609dc14a823505261b4402c884111e217b42ea8431068620dc48a826b122d20de58082b3175a20da495cecf04d63e5242ac0c10c66164c0028a11046a2154493c3e5238a091a492c425085e3d9a491c6f1058d247e0789276923b3b6477284231db9246e34f814092333cf47a38e331e7e35bc0334917933a3fb248aced91dc60ef476d49119dae09ac7ea490fa12609ac78544e189c20742482cedf04d63fe2481c4050c6d21f643e842b085a44f243ed137085e4532410c4291fa118ce31980c10a5609dc14a8593001621f409a869d11ee2084522921691ef08d41938059051d21f643e835b2a2123ae76c825d1f3d225e44b8039085e4664762917d0ffe4a0244bceaf22d6455c44b8f50917f3b7c12e8fa2912f00a4065928090e73b5c12e8f9c8c6703042958277052a0dd43198821047a080c2c9800d10e647040d4835d06ca1a7436b8c2490e714aca5946338182213ca69852b046a0e84319877b065621cc09a86910d4e1a8c2368853020e178c90094b306b20d72319c52b00b2225a317c6330c5e1442095c277052a0dd4126834d02560432060c0c1047d16fe45385f689af399c12d8e8286af184445c8788818303042df88eb064a23dc47f8459083608ec6aa8285239a3fdc103832700b2487c1c08ac104362afc3d1806706ae238402184d7291e1e241748a2689af0e04193838315820dd426b84030c6e136c0a0868d117d135e13b829506ea1114297840501624a24337817509450d5e13b829506ea47542a9947d09ae05a421a852f00160d340bc835724de127247fc8a7022a238247dce49198a2ebc3f38067809a20f4a2d87b9056a019a47bc5bf014117de5be85f691e31bb413b82950c9611e442e456d8ada0502477c6a5107d23ae2df88eb08e20b1a475c23b040608fc2df833108e60b1eabe82b3058d23a689f826920751e8e3d18ee68b730acc2dc48a58a0e18da2dfc23b040a22948ff837503964f1c02c92e3047e351426d83250706080c10381f90182086c2df474b89ee1b4a2dfc05925c6351405c8277052a0dd41f291c5151223a42df863708a604341a6817906c61b4c35284f70e96102430948e980b23514051802706ea2a2436b80b925c60b3c5e980c50a5e238c36985070c6e111c50548e384ee0a541ba824f069a144408685bb0275229611d80c1114a1e9c11f805904ee0a542d3820711c60d94472c85d2a8d238e06c832b0172169c1028203040e09dc14a837506ca0d74544885d08da175423184c5027605dc08648e1947e3b341358f86914b02e4452930525c608ec1018207047e030413b829506ea0d941ae83310cda093c328852f1011194632586510281229697186bf0476080c11f80b906ea22941ae45b9958616e463f48dfa2ea463c1dd919a91b710bc216916c91b3111423b48d78ac60bba46acf5b08463d62469c3751141231e2dd88c6919b18dc0a048cb80fe0a3a464c5670a21231e1ba82851162544408688bb803604ea45acf4b04ce4102455d01704ba3bda3fcc42d1ea11ece12d82670f6504de2df9246818308fc45a832700b20e0c45587f904760814101820706ea04dc06088bb026a1a440a081d70c6d23162cb89c89187032c03148c182820d641d38636917711741f948b9917222ec51782b518d922e62fd85f914920ad46414137864e0c941c083752382159c09b88b1021a04ec00d88b904ad04de2b3838107060dd422c9249008604dc04188bf021a1a442298140826f09dc14a837504ae04dc45748bf849a0d8a45ec00b2a2122ee4fb82b5283d22e61ad84db1902388245ac8ab0476080c11f88b506ea193432a84fd1a9651c40a048b580b20cc423988b4916f0d341ae48b5916603041f948b386ea470426388b1869a020ca8848af869a0432456c453027522ae3fc80b923fe4e8c5bb823b040608fc1ba858d026a001434888a2906f0acc63347f9847e1fe41938059106e0282453c775056a) (q (ReplayFast.packedGroup 6 0xdd410d80c10b62168c16392c72592474c0d481a1035e02f40fc820710aa4f8c80286fd1b5a4eec11a813711c635fca5880250d4e20e402483a7058a03e402186b2858b045420d824b91f622ac47b851728be135c4069047209240bc3a39044804b030416392c70b4621541f592c9017a4014a5891d30dfa06849dd8203040e06a41ba802500eb0d8c2648677260e2302012c24b01820b1c96385a310aa0fac96480bd200a52c447191d303f21bf40d093bb1b5a04dc11a93e30406081c02881a90b62086c13b8363233e35fc14a8043004a0b1420d844524020b5c47d8513115623dc62e838900ce01d2162cd7f06ee10e423b8447058910e612d82671e2a3c5c1dd8f12858b22ac47b851728be203440a87050f064fdc16280951c51092e06082c7259202f496385a310aa4014a5883eb27c60d8c08a89070872092a483c0c110aa0d8c9f181150836030416392c70b46215496480bd200a52c48e981f90dfa06849dd8dad026e08d44718d7f0406081c0d4821b04ee0a541ba845911820d2c319851311f6135c482cf1b202123ee12d826705ca3c3a26bc8ab11ee019c26b8e65078638a247bcef104ba404a471c0c1058e157e97080a081c3238c3f340759cc6413c817904b2022411482185d303b203841c780750abe013429b923491c7238c12d88f185c60ba485348e391c60b9c736906900ce4152471ce5f2062019c81a438987123dec12d8f9e87130e5c3dc87090712096c2bc48db91b633143f38baf1c92146403348db91b6238c12d88f1215e10b485a48f1885610bc85d48e391c64124216904e91c710ac217906491b72e54438825b18963dea391c723085a10ac8ba8269209d1c8e39188c791b6466a36ec6dd1d99215642a835c917b10ac2f148b38bc610bc94a485581820b1c8e98207259206a42d18277052a0dd41b286ef184a42341d38838901323ec3f392790bc60b8c7e046338ac619c428845bb820e178a29cc5bb0c6214421caccc50fce545c27343899efa517c7c243438a0e095a163c0c10b460b1c1a190050a560e241ad88bd0b250e262d1838920090d0e06082c706ca0d0c377908d0a5609dc2d186910d461a9c45894d307d60fbc1f18c410946164c0068027027a086c232846f0c66104c6088395046a2a4a1cac3950a723e42319ca2b056230ea1a1c6ef211a14ac2b38277052a168c1ba86910282189c317859306620024005800d047a5444103828511c613941f781d083db24440f69019085e0d0a1caca9129ca3e421c4c52b296907b6488839520320d0c135852303d90b1e11f823b040a080c10380c10b4618cc9f19005064e0e0416383888ff3392466287db175d0e264588375050a043437e85a304ee0a540a0838906b6231c41c4389a96a13e41c4463384760a1411f8203018218cc19885a30ff21bbc459908c8ff308ec142823f04060304319833106ea0d7c1a684c68c67081c2d1837527be159c319835f069e2282319c5a304ee0a541ba858710110e1693c85e304ce24943fc8f56858f1a441a78362849f1014222412b90aa09ac12740c1825618cc060821b04ee0a5416388f7047a081c1c293bb033a06848e080050aa22104444925706c50e163bd8059238206a40d080bd242e3d3436086f306c60d641c2865f117311bc453c04118c50e16a6b83848ef74b8c3629536858f0304095863306ea0d741b2866d0ef64d4c11e820711124b8c8e081a9017a0d649008f4d114a0b1c37686d701d62a4c2368852914b495c98181f6858f199480c85f910a6119c163488984ee0a5402c85a710ba15423bdc0c1025618cc11a9439051a222405e877a85af0b5c1ac86758cea14423eac2d706b219dc208474b921e0eac13588a523390eae7ab8f710eae38fa095c74b025608f20f6d13f22763a9c033914e82570a1c06081ed0e9618cc1ba87d5171604ac9ff852d0b26002c5e982ef04360e1498586f325790e16483841b075609ac89d8ea7229e14641c243ab9e7a3d1c719851900ce3cfa095c0c103da0a1c3ea8b8b0e9618cc453812b075616d42368906875703045c5874b03da18cc10d83ab26161bcc23788b920310eae1358907203244ec753914f0836145c1c2c067227d04ae453826b018207b414387d5050a081c3a58ac10c660dd402083ab025611b402083ab08364cb427c8b8b24be535c1c2901922763a9c8a780dd01da443c31b883d228e174c223946e914f03040f682870faa2e2c3a58633043623c431c85b50df2374c23688a70cae04547728ee11dc6389c76c86250a3a16dc01784e710261efc1cb8915078e2474a18890491e303040f682870faa2e2c3a58633043623c41ca4907914e2442478c0c103da0a1c142820715820dd4020932d09f20eac22c8637070a04ae98581c9025623b63798362870b010492f855300360e145e98140875704540e483aa8fab47fc01f8a528e9703040f68ac106ea08d41c1832700b20a4c05e84db0e9614b420192510c260d6c12b84ff1bcd1d2e0f68375064e01640608235052602f426d8a11064a2b0431987d504d62e2c3a5824f114e4d6ca19424f9256093c72a87571fc5229684991750eae3b2a3eac1ed064a030411a832700b228443198b8b15820dd414980bd09b61d2c42a88a708b21f5412b885989fe229242ac92b1dc2389c3ab8ed88fab0d6c02c8293017a) (ReplayFast.packedGroup 6 0x189602f80250982355403380bf0d46059c07f846d022a1b743d9825d1eed176e1ba828f2382014416b44c183e207bc27a80050012085c14740bf98162a5405f443980a2085a1d0c02500be033c02c828f2382068402885ed042e13d41ab8c0b058e07c46aa435788fe4012163c02500be033c05082ad86ea02e4a1c81cb03170a4426080091101033e02f8025019e0f748e992c900a2085c27a84ff03161bd421c85db2119075634881d48317009419a805f019e0f748e992c900a2085c27a818b03e212ea0c5c025019e0f7402f91d32592014410b833509ea0fac91193b91879033e02f802504ee0a541ba80b925c650e414886d10d8a001402c800910820d744409257065a195a033c783055a0abc4d3405f80ce0b1c0e4805f11a20c6c476921680bf019c16385b5004a017c02c9005031647fc07e83571012033c0f781f10bea002427a852d042e1d2a1abc06700be0b1c2da8059200a00940c591ff02ce07241ab86f3242e11bc0ab8073021623821abc5b523fe11bc1ab418b8142009403382c70b6a016405c829303161afc02f837507ca0fb49c991c505ae085c1c186f309ea14049dc860f08de133483182691356237a163c06700be1bfc1d08059200a019c37f82c707431be43f985c30c4a0d1c3468362858f019c1d091ff00be009407e82c710121ff6067816710160ab415787fd134d202e0b380cf0f061ff696581f10bea03fc2969578858f009403383a123fe017c7fb91cd045e23fc23382c68dff019c1d091ff00be009437f86f9211a1ff2404c35b03de07c400594fa8ffb1ff415784711c891ff623882c68ff34d6c1f946ff80b2401437f833325161fe41578e448ff31e0c199816703de03fc02089108dff0ccc5c446258df2486418e87fd07590e861d080a08ba30e042e843a1804a019c0c581cb074202e47e1805905261744a9b86f30dbe4ee49458a5f16de2b544d98b6c8bdb1bcc4f743a1814217b41d0806706ea02e40e58293021a0164544939308c604ea2f6c6bf00ce017c0128375050e40142f6924f2396002416b83830dfe4ee416345ed8d7e019c01283750bda1be49c982d68bdb0094033818b00be2afc1ba828508fa0f948e283332a6e1bcc9dc928b03962a249c98363042e0d1c1a684f50a020434307813b08a2218c40444d9907e0d84186c4cd099210c47d2406780ce017c097d08d0dde0d92033c02515d602e40339305004a2bac03381c70172136418688b7025d1366012847510150c36012837515d602e4033885f2726085c27f86d307da0d3426393b91c8509362bf92fe80cf019c1b2802515d61f2c126830d0dda0dd4315835d068e0d3c18b828702810c36033802515d60f948e28365049a02e406d81cd2746017c1ba832d01820a4c376883f0d26118c236814105ae13143128015288d0936012805f00ce093402c820f10162bac1b2837507ca471441f86930d3e0504430824680cf0d940128aeb018a017c13b829500f61afc54480a3272600fc013803d157e136403386ed0c56090423c8005050e169c420835d10ba2a1c1a385d50fce392466285ed152e10c43fc88e5106e15fc7ca406786ca2a249c9807b014600fc013803d09b2017c55f86bf004a2bac05c837500b2202c06c835d066e0d1c1a693b905ee043418681410de21a643f38e49198a11dc5d7841b00cd136635f807b004a2bac05c837501b2136437682d705260cb406044d9804a2bac05c80c500be0dd44058335042e0b5c9dc88e909fe1a6412b8347069a043409d8e49198a111c940424d95d60cd449342418dda0eb2096c1ef03e2002443d40c18b56222202fc02506ea159c45882410d3a1a4435386a300be0d6c93795110946002c009801b0182075ca599499000a050403f82d710c21fcc0c386352516044420c88d880bf0094120869d0d2222c402f824d0b0e07c413b82950ace0dd42d181410c5e10e419793b9025a11cc61e412d86ea4a940e3812c849b0dd4a598aeb09ea001405c81c70c5a0a4c097954080bf0094120869100be161c0f8856708720cdc9dc802507de0fac61e405f86ba009457580b92966001414982410d221a741ba8141018a14ac27a81d70d4622c41a3824d0c7218ac19682d7277201149c985cf198a1f9c8cf8e49175e017c93993f4849b009419b93b9004a2bac05c829306ea0504062824d061a04340e68e4287272a24a65424d85ae18dc9c985cf088e33148cf92b91c9109062b3837506ca04d42c8944f0b4613e41b18241049a23442da81c90e8e1362139c50b13a621545b64241804a0d9409a83ef0ace1644294852b09f2144c1f588b10ae609041b18347049a0d3c1c982ad0a1607944df89a50972026405791b704e50e4e09a85a30dfa00941f783eb07260eb428589d315aa297c5a18091097254ca1c9c1350b461bf41ba8141004a0fbc05083eb289e15cc28589d310ea0e4c5b6882d8bea22d21c9c619060a2b145b685f510aa32442518833094e20b41c948758b461bf41ba81410b620ccc31b8dad088e068454d82d70b9e39246628c49175d21563708ad510ea2d923c1c997056a29823a3c4650c6d135e14283168873168c13b829506ea1bd43138140818309dc14a83750b46161c0608c348713228419a42d783a6085a163c9d3056a2daa162c1bd13a503060a081d30c5e085a012c277052a)))) (q (q (ReplayFast.packedGroup 6 0x72c1b78025070609a443082150606050403b80cf06a21a3c33c42d3aa6e1b0c379831106260d8c169885684bf0a7453d8a8114fa2a1431088c481c303840504191a1720ad414e89fc81c303840238191249e1bcca9b8235249a001427b821b06b616e498594031b1600fc1b792f907ca4e4c544839324360fb4067813b08a60b1c12f4191808e072c070803f06de4be41f683e501ae033c927924d278e13dc90d804701c2493c01f92f906de009492684f507fa08f4192838309ee4a64002821b026a362c9c98a89032201d409d825f888e009422c845104be0f74633829d18010f765d6923f1f22304414e875b0eae205a070c0e101410cfe00494c100a50aae029821081c30fb4070802527260844134ca8702330cfc5b540e1804a08ec02393c700b208fc192838304360dbc08c8abf04d20d6ca0b855527260e4c2fb82190a7e074c163868d0e460382139c0cf00ee05e2134c23b07da0f9411f832507064f1c10d8363004a01641b7871915120e4c27a84ff0a0214fc36b860f2532486c90284c911b50466139813480bf5004348869d25f20aca023c025177e1dc402f826907ca0aac1b283dd099e157c02385a5262211bc0208119062a0d722d2c02505561dc4023823d041609a45df83e506ca017c1ee84cf0abe4e8c1ae8c250616535c2d286ed0482195c0f988ee8b4b011c1348025177e1dc41f2836500be0aac1ee84cf0abe0dcc10d805902821a640f64047804a1dc4155831f008e017c134836507ba08d45df84cf07da4e8c1ae8c2529ae04ac07f86088abf1a4c3358bf7107d133e1b993a30d221a74295839902820d74612830b060208f21eec23b047e3554348869d01810e86365834b062d0ace0e983fc855700945df877104d24e8c02f836506ba0dc43368c2507420acc1ee930505564c421eec0250ee2017c1348bbf06ca0d741b8866d274630941d082b307ba229410d94d703d90ace0128bbf0ee209a49d1836500be0d7461283710cda0e841ee920107ca0fb41599305065602d402c807308ca11fc34f84c50983230425284ff14d911fe2be883e8557010415542b3804a1dc402f8269177e0d941ae83710cda4e8c61283a1046a0f74a6b812b00e60aca1eec52b03ae222a1d0c0250476355434e81d703a6508c16e426984d2009401f92f90ee20e8411e940106ca017c5df835d184a2f1c06743a184d200fc97c802507420dcc1b2805f177e0d7461282ff019d0e86134924d09f20d9401f805f25f20d7454482dd1849097e438825f18c909a60128771177e08ec11f836504e6500402f83a1060a0c7c19082fd00b20d74163866d06b20c540b9817729960f941d985f720c6096c134958e874300943b88bbf047608fc1b282732802017c1ae866d27262a2410c814709fe140429f81d3293e0b1c34c835902e64be41f283b5007a418c2fb826905d2237a159c04716020acc09f4273a8020094348869d03a61c64060d401060a0c8402c814080e711b4237833080bf00945df8771010e017c1b280c1274609cc41f86a506ba0dc41a38073004a021c0f4823d034a04ac17380bf04d63bfc8dc8e310eae3cd20d2c041265a13dc12a948b00360692139c025177e1dc406083e506ca017c043823b047e513459f8273060a0d5e41f82c78d26246a139c025177e03041f2877104762cfca26823f27460d741a788a300cf51340d08066818300945df877100f61afc9fc92990b4a094427f84f7069a493411d823f0182283c067c0d901ae0432060c219016e228a05fc81d22320efc8904073846a091a033d48b09fe0ff202fc0250ee2159c9c5940704a6004c1a794b3026a13d429580050d3a08ec11f8141060a0862012c05f004a02fc06780670b460fac37e900523a64b849648573058e068490c8dad099e0c1403980c102cf0794455822f1c52097472d40c186c64814139407380ce017c2af4067819e02fc039806700b20c740604067817e033c03983570de6017c963802525c60a3c8e08167035206840d780bd242e0c6c1828067048a03fc349866b07720e84927883e8743355498085f686af1bcc02f83750d221a8c2e18059051e47040a081a1060a485a039c0cf017e017c09a8073030e16d4395805901d647043598041007a3552039c135019e02fc02f80730df23f0c3f985c30bc211b48ea8c270b7d01ce012805f00b24b8c09a80fd00ce01cc92787fc80e7016402f91c1004a4b8c05e8135258e355498085f7020e50cc03940cf819e04bc06780bf06ca0b1e2d18277052a0dd4156c5850dde161c34881d58c5e05020c5c6cb06960c4a067c05f004a09dc14a8aeb25c61b1436680590b56169c23880cf06ca2174354846d08ea017c0128aeb25c600140f892b5106e17da067c05f004a1fa457540bf80be009406781d50b6a016414791c100a202fc37e9005055a0d5a05fc025019e017c0ea85b500b247041478051042e13d40f880bd031602fc6aa93010bee11bc039810b02cd02fe05f86f3055b1a442ed41d5819e11d401280cf00be062c1ee92c923a6014410b84f503e214fc2808375055a35540ea802500be033c0c583dd23a64b24028847e855b033c02f802503160f7496480bd035e0684980832f02b5062e1ba80b92872071c0c540cf80be009406782ad07421be416384c11aaa18942d191d32592176c028869108fd) (q (ReplayFast.packedGroup 6 0x2a415086fd0fd6513c1098a870666538c1b784f709f211942378637298e05040c880a11afd040e02381190dfa0dbc054800f004a040c35186910b0e16143128059028218bc320804702321bf4054800f020616142c386a30c4a01641b7835b0d220504317855507d6009412980a10d4e0f8c9f1821b0b620e0409b823b29a6164c004800b001a009c2ad88ad296204340ae8179093a012441c85310c6249dc20d81a5012a46e40d983ab1e1506ce28b854b10261efc1cb88eb05ce3cd20d2c9a5146626fc091903e826f16142c386fd06de050431781d3056620e410c804900260054a5889c48207011c08c86fd004a513c2e48103047e485c11e85ab0a560674a5a83dd06c5040e02381190dfa0dbc2e4802507020c640d28141064e0faca2793e3043604dca0194d30a5608d42d385910a0e18dc2238459089e133405480250206178c91f8f91112e1dd4065842d0755040e081829b1801040e3ba8a31145e040c4dd413782320c9c18c8381008e0fac2e4944f0dfa0f8c9f1836f043602a42d88025047607e41fe8219026e06a482995751162002400a833f29621b5c6bf81b30836116405884c9049506ce08b84cd11b50696a2785630b2214ac11d83fd06a255d491e41a3920a096c1338f1283230d3c1294119808e0fac08c412b880a49da08cc0a9004a02fa070c8ab04b6099c78c40bf94d20ac45bc40a987de011a03ac1a30366036a023c0e1008e009403a80a9108e0c6497280bf0de60d6c98582090b7221cca698041265a4ffc0888115048e13dc00d85bd076d02fe0238075004a02a442392e501c204d41b188470632170c2dc860f122102a603a80e1008e0dbc01281cb1f86036c02c80b701521bcc1ad953706ce0c6c05f81ef03e24bbc1f6800d09ea14b42268215109611dc2de826a817f01d402380a90de654dc1b781cb004a03843e5835b02860d9c06d80b71f8601646aa86910282218454383ed023102a601280a907da04aa054c13501c21f2c023807506320d9c36183131f864b940e580db05a602a4020821b03d901d60708047004a01d442380bf0de60d6c98585b9032208240d288730bee08f20d2c02500ea011c05f835b108e1bcc98585b90cf2069412e83270fae09a414d89c118462852134c9ff15ee1adc5f8420984a2094c00584f70b25064602380bf06b6009403a8847047606441048e6e84bb0ad414e89b113ea06ec04c8161059605f439d87370f161e74175825b068106966ba85be8323009403a8847008e02fc379930b0b720d6c070836f0476195ca0b86a30d22074c10c85cf0f66018c12e8578817f009403a80bf008e4a2c0c840bf804a01d405f8363026a211c070804706de0e041c18327069a01643eb82350b4e17d43a540bfa9f20ad414e8a0280eb0384023802500ea4a2ca9b86f306c602fc095c119055e0b3205fd5370d82072c06d93a306de133c11e85a507f901d601280e1008e072c06d80b7025608441b787cb00ea0d6c0a18383274632741f681a51aaa14d429981f109ea13dc27c800514da02fc2af814104d2193417042698c721d1c19940bf81c2009414e82af0b6e2cd459982cb017d069601292ef04d104ae0238383278e01641b780e12746072c3e58c9d004a133c03a81a5064a0fb42af814106b6155411a814301b60ee413584c114da13fc27b8507265a18dc0958459027f04fc5d68ab4898320fc25284bf089e11da135c04706de072c01280e10f960d6c0a180db016a4e8c64e83b3107e1a94a3e874b02560b9c05f826b13950ee629a8025053a16dc40e825d0132429457782cb15d9069607083ed004a011c26793c700b20c9403a835b0706072c06d80b527460dbc3e58c9d03ae1a9c35186910a56534ca5884a30282163427f8637034a11642278c17053a31b4564813f0bc5069607083ed008e0dbc0e580250f96050c9d18c9d08b2113c0d283b914ae2ad408585e2877304fc45f85e304bf190c58541a5853a1b9c12f85bb180101d607083ed004a011c0e580db016e01d41088363026a0e0c05a93a306de0ee40f781f1001a13dc00286d704aa29b41ac867703490ee61f6802504d101d609a804706de4f1c02c8383004a038426785a707da0c940e580db016a4e8c3e58c9d00ea1a3c1f6805906c602d41dc84cd099210c422c867709810ee602c8363026a1acc222920106b219dc1dc883e8d6711dc41f847f0f26113c902468f86c60dbc043834f09b6522c27f85070c6e4c1c0d2c4c9107d01d61f68059026a4e8c99681a509ea13dc5368075107d19e6ab882b5053a266a2fbd32d0b9e1ef22dcc5b90bed195e012823b282e3552320c23d03a616aa312c3271125183e020932d29ae044427b801b01ce03a412a818b06b117deab880ff216d0d36070804706de009411d8d55069a0d3c15945c38e5622e40c345bf941a0a6c5f445b9856a0a74a3045ab847e08f429594508b4f100c92845a580ce13d4280888b06b114d62d285351edd169612e826b2179133e0e580db016e4e8c1b7823b047e086403383831762385c0e940e181c202821eec36f242e067c0c5814106160d62188c6f90b850386070804706de00940e58311007e493c92683670c8213dc36086f325324be4051836300ee2f1c1ac431187da011c07092e5004a0c449dc811886232a249c983ed008e03849728fc300b2) (ReplayFast.packedGroup 6 0x3edc404910a9017171c84142e191f21784079c0f301de0b8416d480985ce43323fec569076d1fce7d590df05ce430a3f5c3cb1f71026e3f58f230136439a3f5c7eb078e0f2479747eba20a1fa61e58f2a8fb347140c1474b868e2ec20c1c74b03051d6e3ba82bb113d1c66aaa875b0e311f5e2f086148d67407c3598faa89831bcc26047d386de1ef603588a88adb299c20145698ad215b23ddc36f00d61b5a3d9c7b317011ed603592e303111ece2458a248e3b1c7401c80351da51e960f28f788f4722a4605479d944a10541fd463f8c7e26f223cc47923ba09123c4d02521920b9487d41b78c0a06da3c1c56f0ad619421fdc26f07f51dc68998f3c8e533bfc394907a8ecb420484283c31e051d6eaaa8ce5085646620eac37303a91d2e3a593371e5d1d2e1de874a8d071b9c341475782ca1e640a0474b878a3c8a3a3c48f082d09660a08a1104b11cde5538acc8e57021c5d84723a1be1c7e7d5842f21a5162e27c858a84430884874471d9e4600c47d64719a2e610b48b541038a521a5408146ff83a61442110d06f04424082372c4f51d7d1a062e986808dbb1b4418b46c79f6e40a417190cc8d8b1b14363904907863bba363c3bb077e3bd2362cef3208a0f2482b46b7a1ae3c841df90d28d670b8c861468f87de213a33cc7890ec919d6002871c8ce3001438f40118c820042225c1bb089519860028a4e8caf00149014067850a019a168c00505a1191600288988bd30014a244271800a09c215fc005057d142e2f4850a8c5b0dd4316464380764ef2320d1f5001d18761a384f909ee1f4c12b45438b0e16141f7800f0a21136e0dd8542856b0ad430e44ab86de136a225c12308950b0600282c0890b12ac24246318dc219821c7c38f159d18be7d5901f05d2437a035c00500d5189615b89e48b4b16942598b168c1f169458545f7a04243ac1368f228bdb00147bc8fb904da3b4a2e1c6fd246516fe876902105d23eb22ddc421117a45a22dcc0130429153e252854f0d8d160e3dd85828b5b03cc086416f82de033a0b9c01b02e6536a2d5cea307963a9a2d3d07f16790d461a881ac8b4b12d425c8c6a8b03160471b83bd1c7916061e583bf1d75156e94a88b32546178a2a8ccdd0991150607884ec8a7308a483042978dde50040ee82968a6b14e40a045338dea1f62137c0fb04dd092612482d88a47168c5a4450b86960b6a273c085076513660298214899f123426144c18cd60502251c6e90dca2f821eec6e906f50ee62c08364874b2ea453983a517950eae9e88415012d0e5610981d3a802074a0dac4ff0a0e18dc0da42cd8a2e0b32194c67706510e1600d94b086cf12d456a434d96ca12bc56a434189722b5219fc6310a810ca625184a5086249da189d0d321ae0eec86c430786b20d8a175d02121da0b9486242e186e20432130c0051e464084130909885a74b2c94e42cd844e1ed2158c1f103de13d42d642afa6660c5a14ec1f103de13dc00583b48537001453f4297841616142c387f503a909ae3488c3284d3500410c8d5d0f3d099e84c8f2304ca43aa12ec5190a2a43aa12dc0050f49094e002909721ba0994790424f80723de2125cf1f0e52433a0d9d15b1fb2109c8aa404986de01242018444834b020c19441a3868e0b6c28386d28323100c12741678dce19120a4c5230a4e296c835414386b219c433a4119975e1f9c83c8e48820713f42c640e18baa06da060c8af028502fe2b7819081532b0c07f8b12812f19dc73440598dde1732023c529052e1852012c077014500160708097008e1bbc2e68059000a02a4007859f0b3a239443b8025018207c419380be8183025c07080470dde17342cf80590152003c2ce885d08ea11b408a80a10d9a00943c481030f4647347fb88e1018210bc117814881c3011c04b80a9001e009407081190dea173400281a3000a059a0d1c8270aa217840f88593047a00240a387f306c9059e0f8832706c90466023809700b240141b240e181c2009405480470dea025c00787d90b9a1b342ce81030182085454383eb1d09030611d823f01820862081c009002609545cf40e181c2025c0d28d5481c300940548047012e016480283eb010e028426c4097808e025c2c280250152040c150835b04a6161c0f880a102ce1a4435186fd06de003c07086270b920502070c025054207c41ad82531afe0dbc007805929c6050425d85f90c5e0e040a4846f0bd9025e04b8529004a02a408182a10232011c1b785910b92235a04bc10325de06cc02380250152040c15081190622513c10986390b622a1c0d280e109ce204c3df8a9d1afe17ec0d1801f107a35e404b8e288367011c08c8463004a02a408182a107d60c44a2782130b6a18e42d8938d2716159ca5a88670016006c28984f90a560444543919f08da0e5493b84cd070904de00988ba8233011c01280a902060a841b78119052e491a08cc10325de011c01280a9020604641f580a129c620b4285411982060164023802501520a8437e87eb29c60dbc08c8137296a164427e8305150e06940d941ed8e621f9a09bc0250152040c15081190702016402386fd0fd6538c1b784f7026e06940b381b39afe17d454e41a58152028209bc8b12916064408683070281046601280a902060a8402386fd289e0dbc19981190b22141c3a384fc8233040c02c8047004a))) (q (ReplayFast.packedGroup 6 0x15540ab83fb000a13ac59543519c5e089c77e408b826a4bbc1f583e30b9617243bb808b090e31041b085c706a221f49944487a89e0a8499483a32962121c009893081171ddc0458c410dc51de600293288dc750bc92383630b8e12b41a889d30ef21ffc23789aa86a312b448386e3036b00144f5408b8eee50bc923838106de513c1b18351150e06d418d8779011612123bcd4cd0ef22cac0028546890b025c1809204836b0d8c199846502a212140da80c086a3084c26c830506a11de63bc84ad000a235a475c00507f51dde3bb8c4111d30c341b14777a89e0d8c18684cd0992159404387770db6116404b920506020dc2471cc8514a11fbe27e87ee9193399c76282e51d35230e26984d518a912162378465099a0eac256890f090914e629c8ec08d8b1b149948c310d12032c4a148c18fce0fec6628e490232205c4614117807a045a457c1d3043120c623784750c2114ce28c85328ef312b44e99329120a22ba1a0c34116dd12b649f8b17095a2c42371c90726e608a411780cb1ded183e99488e9115e145c2a580392a2d16962d2860e8bef43f42119106895308ac1178e40823f12a408f40c3879e030c089411f823e238a254c4a9096631e208fc8eb11da20c48ab811f22f9179600285f68ad716143bc4533805e1792277c6e309dd03d620a80f489830dbc26040678352019a282c5050a650a262b5828890d3129c41f474583c21d12431c1df11911b2600783ef12150dc61b888c08cdf0774364454f8cde153a139c0d904e511f6a26847c8fab069c431436989aa0da21cfc38d073d157e348855e80931bf4024477983ba1de2380c1e110d10ca60bb832881eb03d43ea458b8b162fcc38088cc92bf00145e1495d9f6a0b9c86548af915e3d424adc00b2a4925662578ae492af27744f2805b01c5255604989e492a727ac5eb82bd1751091631b824492a32adc04342898512522a3b5c76b0f6d1b4636186d091d723ac75e494f8b5a0b6249fc4b9127d1c9e0de80930e4d25368268ffa80a340f4028428b87fa0a2c460494b8a1612241594949801a1cc6a4f8501294914962928731209e145c825491986e218cc450475d866224643ae8476928f0c041a58140928b0dc416c433f86de0cfa0b7c37102dd0bae2df861705d51a26618868892873ad41728e9892833cd41e19112927f12bc63c43d587aa0b6a3fac3310fea047249eca8705fa13aa49dc0930c750926a1285550516092249cceb501963d5a275c4eb07f524de17e8a86826733fc09982d8871f09e41c7492b92563ed249ac22f0456399a499d3a307f924c610a8a86867f0cfc29a479b86321e6a497ca2524020fea496c22f0456398a495ce5101963b7a493ca9101962312492c373065917962f2883c883f4394876841f21cd248e01780391c81247681090e9045a3a32472c2fd28490bb6039846d05d9097e2b6861283db239412f411983da046248dd1a707f5246618f8321023b047423b4917866e2456101823a922351d46cc490f93561ffa30dc61b1cda08bc8344907a04e440c1168e9091df215c98243df810252c2028c211169201441ef47ef91de0502341cad513a62dac59d868316d9188e3f78c2d0c4631d2482cc310d891d6657c94cc870b104493b83850eb116662cc8be491ff448c1df8f3a91e307045b348ef83a616ba292c7310a4a146c8b9449fa832127a19fc6cd067d238e47788e311e123ee00a94a491ef12d42598ada91e3313c82748efa0ca313482448eda33245ac211919091d72bd4756841f1d6923a68b58f69077e4612472c4a9096a2c42471c429083a417a470c2db14ce1552368c6cb0da21b5429a40f381e60b7246fc3bf0796462a24cc1390c6a116424c949c91b7490475983cd1c69236654591671fe6108c7f048d7867a3caa468cb0b012228aa462c91d124a2e1c7ab48bf800a3c82242c9d713b226b44e789cd090a274245ec9eb01262b9245dd40b0cee2802060d48b018122e603b9300916b025c0438fa49167434c79083c921b1169e1f585a689e7113c27948af81963aba455c005115522b61e58eae91573ee47cc82651da5169e28485a7047a21f42d3823d0b62434c74590db1e42435428c80290fb60254595487d800a2caa40ac81528bd208643e8fc910423f5a2d5c5ab1c65187e04083b6890f274c5b68b3b16a62d344e184870c3d2296040810c9103220445283c90796452a452cf49078e3d12451c66d06b9226656f809313c1225e27c8592912700fca51488b8c06182c28848159ce62052444c0770139220689d9137079a3cf22c1cea905d2392a0b4c51f0b060e5a061c0c302d121ee9cd8b2c90ef026404a89ba90eb0eec87c487383a61362438d20506c5126624c810c867b026419e485f9d2a39741368e2e90ab0f44a8e405d805e0172427c5190a3e453a423c02f0072392a421c5ad05bd20e621e84cc8e8f04340788746906f4b9c1bf88cf18fd15e62bc88f11085162e283858a8d133cd41728f5686930bfc1a4810c894b1a5434481d484e30264138417582ea1292419c3ef031201ac508482d89ea4aea3facdcf08ed1dc616f8a67089916b607785ac8bc70fbc09a433f867e1fd22ddc169022d156e2ad85e3085a16ea1f8d13307e21dc41dd8f40903b245448b83c507963f6a40bc005045630c22a0c5690761126624c85409013) (q (ReplayFast.packedGroup 6 0x11b4326847102b204cc08a847108da15cc5c094011152319c2ca8be5187504ce19381ff026619b458341598d4e01b2099c06b11a607fa093c06d00921a9c099808b064a0c7c093846502b2055c10582f10476500434e869103a60fec1248489068e0a2c26342f18a5650040ea420b80d6214c0ff855b06ea082c11d82070d3a240c454420b86ea14ac2c9800d0d3a04aa099c08b0092049c03686a702660f8422e84e5022a075c34883850dca1a742ad820b04765004178891b28020c641ad824907f50bc603588530bba22a2105c1d70d220e143ac86e50a5608d4926940110c60e640ea828f0632200c9944133824e0454045820b0476049c23b806d05e2246c18c835b02660fea178d401024e11dc03686a705db001403588a9089e0bae2ad8bc28417022c024940129a608d4295812708ee01b434e86a707321634a5988a90aca047c22783770ab628d44af8b0b01fe2a32093c46f024e0cc41b9806d0116012434e82eb0d4e0bb448a823b060a082c45484fd0b5e0f64050932885db11640248127066201b4353852b29a6164c222800d0d3a075c1cc94b3083212141ae42eb88ce012409381ff08de0bb43fc412781160124192806d0d22028437986a706b6119c18c82eb0476074c09385cf12b60864a88881e85d71164036808b00920c641b7852b03a909a653b945a83ab1b940eb83990c6e22a2093c21b0836111490088c081c73b4c79882e71e3d01b609a8049809201b432685c9280222a2036d44f009219343298463001e022c23686f507c611c4195832706421724036852b04760324a008141024e51cc08b820d07f6001407141278a56500410d8115028250bc2d88127000a0bac99441278282038e1af8bc3075248142f3855a80db513c193891906bd01262e48049011601b437783e30b0e161400783eb04d2049c11d83d5249a164c0ea800b001a038ca5884650d46534ca00812b0ab61de45e1412784d2022c03686ef07d601241f185b1043608d414b94010ad60bc42328157024e08341d38555002a150c33682070f3d049e093855b0d2210141c242f1a802161c2c2800f090d09a6353806c841b251436b40e388ee0cfc1984049811601b437783e30b62086c23380e3047650042b585c9052e01cc05086a706b615541788005009210d43ac9328809308ec37785c9052e01242a1820d040e09a2178c41b13d6049c21a87590d89038e2e4808b00da1bbc1f185870b26002ca58800d001e08d41ea924d29a6119c2c285b104360754039836f0dae0d6c03f86a70092150c298924708364ca400289eb091a137400280e305e224e44a0851705ce174c7cf838f1fb5038e1dd83c901c614cc7af44dd8eca0eec1e48f04891b24ac30787fe890f11dc36888a887ab1b2c366888c869f12cc5ed42eb8986133c1ea8a25024d047e3ae8331090a1fd2064cc410aca50541da406d86ca01b4924806d0192022c1f1942f26fe0c6408f823b27fa0fec67f949f0d0651cc994411f8a5649342c8856527fa4ca2036c0c901161bf41f1942f26fe0c9418c836f289e003c20d845908ce18dc27e85110a2614ac2e48141023e185c21f82eb004200bc1cb87b70ec654f4154942f06c60ce433b8683069e12b43c4909d00da409a08fc6fd06de513ca1783190c6e17240a0800f09fa144429584dc8193022c1f58319000a0c945ed942f26fe121c0648477178617ec2599249091a113c08f448d80d61bf41b78141091a156c45d894c891b1bf41b7806b02820014261848d13d6028449340c98632001403583eb17b61bf41b7942f289e15cc22c8637028219645ec85f50dc219fc42488350191137620d942f26fe0c642d8821b0a16049e2928cc5175e1f9c724812728bd121e04583eb000a1bf4a17937f06320dbca27852b265a164427e863708b2113c5e1811fa7fa156a045c08b0ca6022c23a811e887310a420e9100823f022c21c92ef023e11b4238864d090e2bac8f28625065a2a1c17e811509d5121e376831d05424bbc08a848709ba1ef4312c54716b113761ad811505422a1c27583810491121e97784dd098a075c1f9806b07b20f541fd4439826a047e045800f0b920a8431382a107c60fac045846308da047a150c36f1249047e326942f25de172437a8639028210e419682a118820d7c1d486770822121ca9e9329000a2cac08f862518750a8619684fd028250bc97782a106be0ea433b84110762121ca9e932888731bd432685c90282513c18e8439063a193437a85c90282513c9778213150e142c5958005022a0fea313c5850b0e189c454443998b62f4c9648439051d02ce2958398815702ac05989e28ecf257488346e38ece2f12341c565238a0ec4a58867702e5022e050808a890f156c5e1800507f60d8649b8b5881170d842438aeb01161a0c239846f02ae4bbc8f286a31702319c6348b59120e24742a483c91e591a0e19b848781160d841ad91e506de1b940eb848708e6119418d83f30c6e28f44548f010d05121e1b081d701161a4435191e5090e119c1f0845d022a0e143ac855b093a0424994800512ae2c92243c36101160d6c8f292ef06de0fcc51e8f01090e22a4341c3d92651121e1998573060a2a1c34143618116003c37785c90b0a161c1b0869103aa0cba1b0c08b0b0e16142e483eb0dde003c1b792ef0d460d6c34881d50666) (ReplayFast.packedGroup 6 0x113c045855b151a3f3c084400187ca0fb410d80430002072c18c838301b601b40d684770a8e156c035844f028220fc24a879280db47fc02183ef099a0d6c470806d0212257c0718fcf0fd63eb2036c4cd098a010c23b80c5088e01b4227848b058e0476035818280db231454888d900524a040ac81b280030fb40218477046a086c08e83310fea1d74a4e8347287201b400081ad92be026a000c043018a151c38c80050e1616dc29c928d0bf251dc8498ecb218209e4000406d89160fbc40e806d030506ae11a924e830f02d412a828909fe141c31b8258830b16040fd415b84922472098c13121cd056646a83cb22f6108c8bf406d8c12042c03641319d5e455c7a8916b0f4245b2081c3df265103d61ec8085093606b2036cc67135230ea027c3ef0f69010e23a804f0086493c036804f27725564237804300da013c9dc80d7038e00142398465151246845d1807705c21aca03bc79d16b101b60278043249e11cc07a804302a201b41b781c700ee0c6c1f7804f01ae4e4c1f28b2b02062a1a07ac47300860544036836f019e071c03b831b07de013c06b815708de4e4c23283e501ea040e4308291167e12aa07ac00506de2a1c5ac80f5098a133424781770de62894993835281eb0dbc1b3810280db0fbc027804301ae054423784732802033c036808901ea01ac0c488b72381040e5c08685181101b6021815102ae500406781c708ca11cc1f7804f01ae11bc1978131060a01b40ad84c480db0cbc002806d0c221a140818159181207b40adc17706b905660028b59123a241c0f283c7205504c60028a8716b21e743428367291e3022036c00511d62e041b0404f838e013c11e9401008608fc01f80d7004a069c036953728a619ba036c043009e08fc01f81c7280200940a780d7007e028c03d81c7249a13e42a1404f8086054418f8325009e00fc92684f9038e035c079802503564fe41dc404f88e605440e3804328020c9418f815704360224232804f0c5a009401388b7017211bc1f792e300d601b407ac15d06ba0bb40bb81ec80db11bc0e383ef018a03d403681d701e60fea07ac159053619c433087db06ba05dc2bf84c503da4412027c4650476071c0219401064a0c7c0ab846f01ae4e4c10c81470a0214fc02780f3123e23ac1b28bc3058e156a021c47508e6119407a80430f96071c06d82d32772056c05c93a308de061409881df2916021c27f84f70a0e153c0c341858f96071c0ad80db017602d49d1846f07de04d40eb94b1030249ec14c8185098a4ca2098cbb1165503d60e380db017204c402180b52716055c05d9349051603d2098c043038e036c9d1846f02624bbc0f781f1001a13dc27c846524ee29b40c28187898a20fa098c1570086071c06d80bb016a0fbc07a800517624794a58932881eb071c06d80b9016e11bc0988b2b01ea2a1c02782148263071c18d82ab150e2caa07ac299065e2cac49b83fa8087071c06d80b900ea010ca45828909fe13dc283856f02620c7c07a846109c62332098c1c70f9604c207ac1c701b6010c05c948b09ee141c05a938b010e094405d93a308de0c7c033823b0b260034232832924ee131423f404388e611940e380db017202dc05a87cb274601d4021815b047e08f4020932d0e8a13d41fe81870771010e23781c701b64e8c03a8157063e0c9407a8042870b003444b40f5817602d41f7836506ba0ee420a80f5070a11fa07ac0bb016a131434f8fa514da21643ab4043864a0c7c0e380db017202dc9d1807508de0fbc021823b093a086429e853f009e1b945d8836506ba2f0c16380f50ab512c6258912f20d60b8c80041498292489a176cbd9119e0bb22c5c085076915b645186a8869f0d3c5e1449b89360eda027c4f5009d150e5d1928701e60ee229cc8c71ff114c604c8b0a86a7490c2b686130d1613d43c688cc8107020c1a983431085149689584dd1e6d145e59f81408a2735bc28991730a3a45c2289c5150a2e45d227ed1091d8e088c84743858a560e1202ec05d005e1c5a273c5bd0161124e24984e689bb237c1e2915e893b4e8c47781df03c20ee2246c76b107901b672c81d700d9121e49a8538890b146c28b851520d50e3e1c783a6880b2d4c6068b6a87ab25645e743a9a7a249bc12b867309390e3e464838f0a6e01c4819901520ca1a0482b43a7a0c246641729126871f447482882e522f90aae1b793a323fe0aaa14cc3ef05310e160ea838480033a7400043858b52302c2c5435f8af62dba178c2f1009210fc1af86ef17de1aa21afc2f1087e11bc1b2953d00921bf4322809a861b44143f490e685e302841c2804927aa0c34039837307c60d7c377864505e10e16024835f0dde16f21afc365061b028402486fd061a16f4322836f07c64f54178430d81421bf4024900527aa1914236846f08b20dbc1f183eb061a0c641b1833f095a13242a08c52867f0dbc0bb8381067e23a42e3433f82ca04dc452430d8dfa1914186843101350c3619990050b3a1bf4846836f088a0d8c18684c902ca1b6c45a808105fe0e0408642f18a82060a176cba9291a2b92145c0050fb22ec2124c92d16a9082e1e383bd1fd107ee7598eab078a38d20acc1fb2042146c8744133846a246a093c06b0d6a07fa045c6a706de0bb2036c6e50c6e040a024c0490d4601b2024c06d024e022c19583270092))))) (q (q (q (ReplayFast.packedGroup 6 0x2eca4e81bb1676230c5b0836d024650fc19d817b02c6046c5b2405f80864ad2010c02106de00f49d181cb0f96327401e8043022a4e8ca3e803d001610d423f402186de0fbc01093c70c7a017a010c3ef026a010c08a800b007a47fc9c5836f2746072c3e58c9d008200341f786f306b61a8c348877110e62a1c1f6803d083601040628021165509461b793c70c22017a126c2d905b6006c1a1424990ce0fea102c3eb07de274a0fdc141060215520f6c02d13d107a68668e89045a40720f2c3050425077e7748e2f045a3cb20e6c05310c1071e126887a837311b45c08b588367115423b4187955643aa0acc3050a2d02de05b886c828f543427e413380be0004021806788da0452010c00504c22a64134802080bf051c00083ef00ce1b94a69813303960c6402f413380860cc4000806729a60fbc09a86910d3a2454099823a826329b441f40678002019c020859309ee08d40a387cb0086256ca6b813104aa47fc50886dd066104c6021800100ce535c020859309ee051c3e593a30772072c0868a6d256a20fa033c23b028e0004021895b0262056425b8067122a0c14043835680cf010c198806723f905660008147047604c402185cf2746056418c82fd0771056611d87cb2746010c19881cb070647fc3cd8c9d0abe0562098c23b028e1f2c9d180c506ca0d8c0e58319070647fc0988339021a327415980670cee2fdc5d88d17099212b40c383a6835b44340d1cf31079643b20acc141060a1e7a0a3c0010277010c1c940cd95ca29cc5ec86fb171d02fe0028ba9019a2f5a03dc0bf070e050202fd1ff0275000603d83ef000208ec0ac81350d3a1a4402f8133860a0f943f7405f80f60fbc37281d700be4e8c000823b02b2051c1fe8013002a072c9c5949f0771017e0ac807b07de000402180d9026a08ec02f831906420c14454806b0265017e0a3800900bd05660d191ff000201ec1f7891523ca010c09a81d70d220cc41ae83e50d06056499441a3800201ec1f789150172036407081d701e6068c0ac83fa834702e41f7813501b2075c079804306620d6c44e92e302ef01ac1fd4147828e086429f87a2827724cc11d408385fe020a07bc84b0272020e041810c81632dfc5db8bcf07aa510c5cd407b81620c640e580010476031407b919f23fe036c0338bb100f604c61c1894a80f701ec1fd40f781620c640e58001047603141c180f7129605da07bc0b10632000411d820507da0e0c06b81cb008606b40d1848901ee253c2d680f3041a4b1c067835b0a0e103c09d88650faa12b433a8130835b03140bbc3fb000a39241fd87e7005e01ea098c44505d502c61f680b081c31b3435f92e2816304c4000823b03ba14bc05883210c9a1954231846d035a0814103804306ba0d9454480e1027613140bb80ce835b0d749c983650cda1e7a058c0010476010c8d380b0830f12141c74131800208ec0fc804302620b2417e8187169e06e40e6835d0e960d1c9718a730f4e2e3c4da87910f520de45d441878262000411d82fd0a16010c8d393a3030e073437b82b2830f000411d80430262469c17e850b11ca1d2c0ac846d02e724bc5e1415980d62282098c001233e0fec062800500f502c609980050e1633142db84b080f739246628baf00e21dfc4b240018002500c03d408b89be2e0203dc07b0116000401f804301ae0364058844501e20d9418c9393142e0092058c00101b201ec045924d09f213dc01f836527760fb406c80d7008611dc1f292f92436033c08e84530ab6127c256895f07ed01ee0458001249a13e401f836506c6072c18c804301ae03cc9c98a89004a028c09d807b012e132c22b84c88117000492684f909ee08d404592930baa284494c8131088a035c06c80f102e605641c1835b098209cc22880b082e7116c32a84e682b3010c1988159034e0aba0acc0cf05fe0ee2098c0010116493427c84f7007e0fb406c80d707de4be4067811d0ab6046c5e18c67242200142bf8cfa823b114448f408b8d3e1a4c000803f014601ec11a955f25f2493427c804307de033c0458319026e114c3ef814081170d741dc82ff02e5000600093a307de022c29591e50b2603e6222800d073204d40eb858d04d622a42b2844f144502ce28e85152215022e10d82350002022c0e593bb06320e0c05980db27461f2c8ff841b08b2119c07c8445240204741b18187012d047606284ad02b204c46b7811c82b33b1474d82e71ca103e60e58c9d07060c649dd8235008613244748363030e124453684ff067e0dc2059c1cb01b64e8c3e58c9d23fe076c1f7835b0b7a238405a83b3107e02d41d9841b0f964e8c21880f910ae009c0c180c5030a20740f482e70e52149416685330b6e4462045c0010f9608d402180b308d2138c26f808a81670d9400087cb046a010c1ae866d0166171404586df08b2026c021800515ca0e9408fc0ff14e50476a2d804d0096422a059c46d0d3e12fc021833105e60d7420d83e501660d1c8e28183018a20740f4818505ce00ac39485250a6609f488840b380860cc41ae93a307720c044a385410239022e198835d06ca0e84354400187da0fbc00093c706ba0d9433688a1016601ac1f785d5098a01b45e18c670a621c42036c7b3030500061f6823500860fbc23b800123ca04d434e81d70dca14ac34888630b1a0e640a08565023e) (ReplayFast.packedGroup 6 0x4743a3405da2be0f1c8c282491fd6147c87b800500ba095607f811080bb3ae4062805d009a45da124cdf9007a092414880e781d2039ca394249807a37e41ab414da80205320e6c6d5039906e637881b880ef0fbc03b4241820e3f3a095c4f30255088606b847c843b0874110420f8a5212920e4ca590086271a0dcc66b13f5054602485cc80f74f8c80781b9200a148c03d8a87249e054203dc47300f64f8c92781b9200a054637e85a10c8a07bc0058165030501ee0e493e30372170c0a893d50dfa42341b783ef00f62cac0508bb083730b6c2e14189867a044404989c6826706ec0de81bf134103de48b833080ef0fb4099818923fe01dc002806b026a0dd4021868f01ee06e4009820f2a2219b41c48216837304d4099868f01ee02e403b806b052600140dc8217a7722caa0dcc13300d60dd443088a8831304cc05c807700d60a4c09a850f01b202dc372818880ef04cc03b868f01ef04cc1ba850f062501de2b3813501ee01dc099828707ca315c353932880ef4bbc09980f723fe143c0218a8712a201dc19b86b680ef11b4231811500ed03de09a813301720dd42878043113a0364a0181d7016e1b945448313059e06244a88a87054203dc2318329098a06e207bc47701ee0b741fd4189a8060dd418980b9050e085c44e866d0482036402182a108ee1a7424c4133826a143c992835b0ace0954021895b026606240059347280e0c4a0c4d349031218ba099c50f264a0d6ca03856702664d240c4824881e3503c24585070f26105c68780f080ff3f9403f9001078e3fec26f8e571fce3ffc03f90011fca0cbc7dd82eb805e16dc3bf885506d901fe03f838f06e63e247dd8005065e395c11f813506e20314575835b05d501fe1c783731f123eec002832f070e04d403f8aeb018a0dc472b438f86e63e247dd82291cad0e1e690813300910dce2958fe5065e500c77283bf0b1a15947f743719ffe01c47f3432f9cae0cbc8008fbb06e23b947ff87a11fcd0dc61b88fef065e40041de8fe486e30dc47c4803f07de528a197cfbb065e395c1178ffe865f3ffc7dd80051cae16c41b9832f1f110dce1b994031dc90dce72b85b11ffe3eec0658fe5112a3f9a1b8ce571ffe16c47dd8005065d0db628c822f1886529a197c32f1fcd0da62b2848b1aa6287400d841709da13e434d85cb28110d9e026870727ed0646377858507de003c2c3804906ce4cb42d385c928021a9c34881910dfd0d9e1f78049047d04762ef811c86c30f1c43a42d3887e0f3a148c43f022508e600287511e5609b488241d5a0ee3bf41e5906e823343147d682e721d903e60218133066d02c622c934480eb046407c823908da1a7423382a10d4e0fbc1f286e503ae01d4189823d0a561a3c1cc858d0aca4b6422c81d505a61de405840f98232119c35383e503020fbc14894010a56534c07c8b82852315cc9dc887d03f70fbc2028b4c823311b4021841b05420a44199837325de1a7434883ef018a0f9419b838106b647fc4398afd150e07ec02f8118862704cc11f42a186260a8419ad40102650a86236831300860a84a01841b07de031419b838106b6035c0eb83932726210c19a8a8702310cd6021833710c21f4c1fd4313a80611649dc9403047e0cd41ad846d00860c4c0028a59164204445978545164d0c4e35383611d4a0c4a1b0d4030c5d0cd60c0835c83cb010c182886103ca0cd49c991fe86b303fc9e041e58d961b0c0e981e485ab1a8421e82d5285e513c2b094350a520bbc2b1866686af010c0aa814f11110d4e21785fc868700141148806867f14a45f985a90ca2396217dd0d105f60cfc79d80cb1d410cfe17d80c501410bee75082fb20724344002912d00e2447a197c51b045a205217dd11b05f63cec01f9403225e0ef496d912285f7022488d83cb079223fc89791290a5651b2178c0a10d4e178a0a9c48b1bbd0536a9e8153029a22e2176c13505b70fbc024407f80920d6c03580050086296416d88cb00fe20cc58d836f03021bcc97786a30d22017c08880ff03f615e413c878485b7001403582f105da50043e981cb0de61a4418281cd05b60e52178c00503020bb602785670da646bca8142eb800a01ac4e38aeb1e0217a44658b2b0de64a2c0e786911152073418282db9162176a169c63310c61c041ac42cd8ffa006c27642c9846a0cda157d1091d2a1234879421f82820bbc9a687f683db33a41bf404b8096087c0f6420b98ca082c7ef83c11fb50a6e08e810c8533107c21c85f6852301d409940e781ce033a019c033005a38ba144c6fd211909f625a8bc284e72ea404c8b0284d70dbc02180210aa509a627c84f511f6527a130d20127a24dd202bc39100ad09661f782f0836f50040ee81b682232b940888473149904460888ae482f7070c503411182f60fac573847115d21b9c22e8ae3038204420bdc3ed135d059e57d87b10e4a1f7432d80d282c715240b3411188ce54ac57040ed8792434a05dc56505f5017e1f6805f004203ec0e5836f0086297c0bd8b6d063a2d0c09081150222154ca8d8ad501d203b422d80a7017202ec0dd8b3b16a6230c0b18b6f06b6046c5958b4716ca2d14331836882c706ec18e8b4309724d7426d8b4702c622d45b2417b8086017c010863906660fbc5b586e70c72010c52f80fb03960dbc088855315aa03a407680a70172)) (q (ReplayFast.packedGroup 6 0xfa422b8bb2873b13442698bcb1f2e2f3a194c0a104de142409a804309aa0fb41f282a1176e3144002842f0d5a33f2189c429085e345213cc077014109be65d8def1c3e09e46a3839b0f9a1d541378da484f3363c0028279051b13541f583e3176d09e66c7800509aa09e41f283ed176d09e61468e230a5652cc6b98d8f0b1a15947008005075e1f443b4880f04f2358413b8f0103fe08d494580a1117a33d20ccc6bd09a2063c0cc86b1179e28e415a8c76851b0a346a3831319ea00fc6ec83bd25b63802189c3cb1bb10a361468d8e85f713542698e76851b376465d852104be37ba137c0051b1d097e002803b09aa134c114804d03d611ec1ce4241a49e47fc158422385c60ba417d415f8e6e057c13b81aa843b3004238821d07d6300210ecc03043a2a0c60081ab13f2070460286e707c22fec0568597056a2dea10ec473180107967e78ab28357020c0c6c37700860fbc1f683e50f1e2f0c633882b18a105de0a0866b0885020e0f280830932072c0218a35044e05dc0c086f306b60c645bd8af117da08745f18005031905de0f281ab02ee088a113c0430229088e308831283cb010c08a80831672051c021817703564ee419982fd180a0fbc60185490d8e00145bd41ab8356020c0bb8c0507de300c24c854916720f940f2928b180107961f78251066a1bcc296825e8357078c0418177180a12640d581e503020cd418c835b0bde2f8caa58bec83cb06ac0418177180a18446038335093506ae0418b390562051a0bbc08309324f1c59c81cb02ee022490c82ab028d05de0418043146a2bc407f811509324f1c59c81cb243205dc1558ed31c4e088c76741778106010c51a8af101fe045459c924f16f600143d240838932072c0218a35017205dc04181ab039602e49e380db0df2038490c952d25f2014e02982d68357072c05c93c701b61be492780e1243205dc1f7800905ae2844146932700d601dc1ad81ab044e0d620d5ce471f723e2c0e341778086123401e80da810712640218a3502ee06ac30880b90396010c06d81e504a20ccc927824114220a34035808304dd09060e580b901b60944927804305fa4164002826e83cb4a2c12041ab835617bc0219059000a0d6c0c080b90396036c05b8335264e2a24398924f04dd06ae021905907de227c1ad81810172072c06d9327151206ac0f2804320b2001419a859b06b107962bf80050d46367c27d41778172072c06d83e506520604379835b264e05dc03f934d28f61a8c90d820a82ef02e406d81ab151202dc07085ef066a0794398817702810ca61f7861100fe127409a9543000a0ca224ed41f18d9126e2fa915089330fb461d4491a94e013468f448f85fa142a131d40104c503c6a0080f080635004018421da802087208ed40102390da6a008368891b50042dd4313a8020c4a07cd40101f1087ea00821e85ab500416a4001a8020002242d4011295020ea00808282b350040ac425fa802097a23ed401128d11a6a0084d8855b500415640c3a802030a095d40102551186a00887288b750043fe4455a8021e0a229d401123d1136a008770888f50042b44443a8021502023d401008d107ea008534858f50041634025a8020092067d401019d105ea0088908567500415942d7a8020b5a20ad4010ca11016a00856a80a750040294403a802223a177d40105dd0ff6a00855487b3500426343d5a80211321d3d40108050e96a008c9c874350043424399a8022112100d40104010506a008140821b5004086429ba8020a6a1cac10b0bf201fa1c8c1bd0c75059e0e282bd0b2e02b40b3870e871f210497143898376331a1c3d40111410dd60e9823c86a330e4729433fa8020cfa112c4650829051e543822706a2089410d92ef0796051a112c227044a08bc1119086844b089c75882251ce90d461a88227150e086c1ba8225249e38aa1baca870436493c71d4351844e2a1c10d924f1e0d089e543821b044e0d449278f2c86a3089c1a8821b150e496497783cb2211089e1a8821b150e089c1ba924f1df90dd61a8821b150e496411383cb25de41da1b9c5df09e10d461b983511d290dce543821b25dd0d467498a8706e600fc1a883cb1d190dce10d81ef150d0dc60ab878686df209c9ef4357846a09a405242f985f24b8a060d40101810d2656b809116590ce643b895502210cbe257850c865315fc7dc42d98b4654a2167c1090216292a025c13d009504ce09989b711c5081610289d4859b00fc9d54291809a14ec11194dc806310c4078402b806200ac01c8e3484c7122c50e82cc843b0fbc16c848911c203bc64e40f389be0922073c5e10d4a185202ec05d077a0f147a9806f852201741de80e7001a009c01e8fe12802148417482e322e6445c89c85e11b3e23e4999834705fe42c4067826300dd039e02e83bd28020b3c1488521065245cc19780e71fc200dc171911722724eac2f090b100de036406b8843069203ca037c5e103c651cc6cf949f0672087403740e781ce110a197c00521d10ca602e83bd05220ca41748fe08653500416780e7087e50041ab8112859f01741de83c122d50a4602e83bd209601741de83c51ea650046c580a11512010c92f91390002493a02ec05d1ebe15cc26e405d80ba0282124c6a5107101768af83c7230a09247f580d901ae01746fc841b085e10948c691830bbe) (q (ReplayFast.packedGroup 6 0x7c6bd82791ace0a441d78d511b8a0774a0985651dd6125414681d28063011c018801d0866177c30986531b6d011e018801d0866177c28c853707361c144068613008e18e43298d2b2a0e326a037c01d1b16007a023c01f003a184c911863904361532018c01d086600c400e8529003e386c03783c701e23842018c01d0a5a14a427b84330bbe007c1cd87050f6e011c6a18643013a37f403e9211243600c424b83db08560a6c68e80d92601027600e83bb01e63852023c01d077a0f1c01880f31be900c61cd8705101a1edc3e6871b0a6e007429685290866007c35d818f032e1ac40788d3d0076190c0189507045a1804a1640038006007404e8d050882011a04ec0a31cf21f8c3e280030139028e001801d0836011c682842101e63732023c00307ea007c1f4804704de1f8c3e2809d85f6327a023c0fb003a13442698d95228203ac6fd949d008e4f442398c70808f007c08b8d048007000c20e842508360274023826e813b027405181991a2a137c17d87050a6e203400e88390d4234748dd8cfc8333007c01e83e918c6366a051c01f1a320fa4708409d803e32341f48cac8007000c3db87050145000e26884d3008e10041ff800309d20e5a023c7e30f8a028a00fc24909be007c0cc83c9008e345419481991c2202746f243298332007420d83290856109470285df078614a4a428db28653011c0cc801f07923452124c32904920072194c01f06520fbc1f184d51612024c5144329803a0e7405d83c2808f066400f801d008e0ca41e083bf07960e746fe86a109990e760cc801f077e0f246fa4329808e0fac0cc801f003a0efc1e583c91bfa0ca46fa40e7a8f20ed2023c0e707860074220801d073a0074073804707c602ea146c5290d2a172c2c440478aca14a43ac80470b11039e00f828d003a17c40738199003e0f2c6f58e0b1b4209bc3f187c505f632da073c01f003a134c8a083c1078a17c4631800b01ce0f841f2949d1466024c58740e7876a13dc07343c5803e0a341e1c199003e0f2c1e48e148783110400e439d8876177c43c43298d4204d2189c09502210a7e3e684910eaa02546d24199803e37046e8839b0f8e1f3c0cc8dc50e0a203429b8c9f051a3d3c6ea428d803a14a42b2828d0b19066600e83af078a0f0c6b38dd51b9a14a435094b481470e6c17d8cb0803f335c00f8cbf0146055c66940a3803a0f7c67883c719ce336c64482fb0f921c3426f801f197e11040518ce3033211dca4e9141199e09be2ec80e5080d066600e865319a505d6023863e803f335c00f8ce7078e33c400e817519be159429483e71995007e00f843d003905d600f801d02ea10f467341758776335a00fcceb003e339c66d8cd70856027200fccd7003e109467180a389be00742ef80a319e20ef466f8437091650c400d84c3089e1a5c22d40a389be177c350863f286a133c2e482ee803f007c644409d873a37b200fccdb19ae0bec38287b71bda33aa00ec01f003a02740508174813b007c00e8329033209bc66b8dd51b9a0f046e2807d053e02740518d04803f007420f842700860074194801f19ae0e4c682401f80860ca4137842d003e10a4211831319ce381401e8786803f00bc13783c71bca0bec8f3801e885b066468e8199065233c401e8043085a1e1c705442d9f2609ba213c42707de00740cc826f08a237546e68da7085a0cd46bd8dd109a616dc1178b6b16b6115c5b1445184de114422983c71bc9114e0cc8dea88a30bec8f38352884f007420fc1990062327a0bac329033233c41e38ce6806332b41e38cb6803b00c420f83e91a0a007413780a3807e028a00ec031083e0fa4682826f09a200742188dc91f8e1f943e793ab1ace0ebc96d8dc481470ba4697401d89be1314266866b0062107c21380a3002600740ba80a109a603641cc8d7b08a200145e540a38146107a213c031083e0fa468284df04de135403e80f1013a37241f2842718a100c620f803107d300f421f94968063107c137847b1cfe1264137847b1cfe137c1f4845300623442229c42f06a6114c24e87b687d309bc23d8199093610bc1f4449d8e0a0bec654449b9a3a0ef468643e9833209bc1f4806f1c35126626f819904de34246f08deb085e114c246c3bd1bb911ee01780391919107e1948cd7083e32fc194803904de10bc66d83e919d5114e26884310916318220fc32928fa334a194c199065237546e08dd1193e1e846bd4329865209bc01a8199079637ac1f4842f085236ec68e947d1c290ca60cc83cb1c3506661378329091a066420f8035077e0a3473f8df30aca1634704852b1a7237846548537073608b43828686883f338c73f802f19110666194819907bf0f7c0248cd287bf13541f683e508f62eda0ccc48d09aa107c14683c903320fb41f28bb701322c220ccc1d700920f7c1f08199091636ca1efc3f307be119c22e84e508a50a3626a83ef051a0f8c1f580951451107e24683bf0932107c1464499891a0efc09a83c90d4e37d2246c4d51ba2327c6d38049066a0fb41f292ef16a608b4697447b800a332a20fc0051b010f9e035800509aa134c2c685910b62172c364847b0cd6107c5d983e7179511ee26a84d1176a0f9c5e743e9803e0e768f3839a86530ca4a1b83e501410ca60508509026a010c1948d7b000a0e7435690591a090e7626a84d3073a) (ReplayFast.packedGroup 6 0x11e00f803d000a01440234055803e2caa028c051003a007c00291ff249e085a028c01f007a0074035800500aa011e1eb887d003f0074035928b008e014400f805580aa284200fc047007a007c15d800508e6266202ac04325c602e42e8833280a300f42d88f0100862042023c467008e00f400f85b107da03f42fc8278808f00f400f82a30b6200741bb804708ce020c13c4047827a007c00e928b00d6106c08380470c220ccc0cc8146808f01fc00f92cb0c35007e01e8005165e1b9c00f8b3108e629642338b250be60fb44e381c1020e564a00fc005165e0074945835b02222c7c023813d00860c6c23581c9003e2c741c88054808f001400e8111251600f459786e700d6296419981bb01fe011c4e3805f2b0a17e4a95807f032e2c9a023c005003a044452c80ff06b62c7c03580c5031e02840918b270c6a115c0a58b25022a239a01ec01d00a24a2c01e8005008e2cb403d833308e20146002803d1655011e0028111000a00f400e8b2d008e2cc4364806b055a4012023c67b003a001401e8b2d0dfa01ac0239219075a0c740cf818b06c5011e002803d003a2cb403d8a5901fe19ec1f789c703821bf40358b2f0dc217d40cd943f16522c9c31a8870807b001400e806b002a011c01e8bdd06b62f7c08885f50dc201441c18067063629d40cd80ff03762f44a1f92050c522f32033c047007a014400e80150666010c2398e4480a3007400280470aae00f600e835b0dfa00f403585cd05da4ee2023c0050222011c050801d000a014403d83eb14e60014023805107d627ac02d8067003a1bf4035815080cf024c7194051808e007400a800501fa014453a8211000a27b40de8b9d003a4a2c18d8363172211ac49d805480a3001402389ed00b600144f68f01003a01ac06891c1052649bc108928b0ba201445dc80ad00cd08460028bd681a300140538bd700cf00144f681bd01260344390872f25e211745e64047800a0fbcaae401d808e0fbc00e83ed008f2bac002944b000a011c1f58aea80a7051c10d812d2772086c37c838100a604b432980150b6a019a029c50b0912014a033c06707f5005637c82130396086c2da8275063a051c155821104de0054a6587bb0ca613aa109c6f9049209d418e821304de16d4236825e84f30014371425fa492097a109c21b0a0a42341098146806b00d4017803b1c5109d69dc826f8436051c9a58311025909862c18e6084bf1d6c254835084230b5c07082108493086c124824fa5de4ee2124c31d05b6086c372806b028e084c10a8048846f07e40a3421fa1d609d4871421580ee4b8a0f0c0eb2975015603d800500861bcc985805483bb0714a49413986b2292c0858a5c81f71ba48f440ef805a29ba034c00510bd013e07d804f0bc24ccc35286a303ba362c06780d901ae04e418480ef05fe08f455483a100d2046c1f68b2b069a19d20eec04f0d4a1a64351816f107e0774035847d1101077607d85e126661a9484182df00360f942be416f8d4a1a8c04d40fb8d46028435288810d4605bc1ae80a1009e1a9434c80fa82df1a8c050804f0d4a1a642f0835b293234fc00d816f0602068622d883e82df1784a4c800d03ee005400d835b0d46028434c9217251606840b78d4f17622aa411b8b2a82df013c185814b05b208fc55e40fb81f611f2027c5e105ba50149b5804f02de0282027c1dd0c0e182c2f082dd001a50140fb801b06b60d1c90093330d4a1a64351868d042a0b7400a81e100860cc41c79255115e08dc02741dd8bc20b74006940503ee006c352826126d6450499986990d461a340f0821f019e1d2c021905903ba082a10fc5e105ba006c352920126661a8c050821588fe0854a02835b01421a9410f82e109ca11bc0e8421f87b620fa10ac5e105ba006c35282610142078435286990d1a20fc0eec3b7143a13dc10f41d383a608520edc277052a21020ccc3050295065e31a814a8007000c19d418f80064e020a5c6990d1a050208bc117049e408208bc03b006e3eb207dc06b013503ce7d68fb1077a3ee206ed1d720c5028e2098385082102761fd82fd0c5d01be002809a808f27ac15b8b2a807b4bbc3224031a4de2ec200fc33d01260442000c00513d600c4080813d0002106c00283ef003e3f0c18c811516562f5c5ec82a30a9217e40a58b7f00fe08a48ff8d8b1f09007e1f7800100d6007c49480be803f0fbc00ec0052a6a2caa000c005003e00140008b2b00d604f44f583ef17ae0ae41518ba916fe4b8c8ff83331a8a19342554001806200144f58b8f000a0fbc5eb813d083601ac08a801d17b20c9c1b2835d000219b420a4031800a007e4f5804314e5007637388f48007000c6e0806f000634cc6f4809d003e028c00e8d09007a0fa40ab8de506e200c420e8de0803b028c0018de9013a00740238de1086603746f294830d460f1c6f540dd8006007421985df0146194c00f943501e212346f540a3800636aa04ec0031945011e2128e7d107900c628c802f072e1edc3f0801f09a2134c40b8d8508020374a654003800600c46e48d85008e34e4293825f1951011e00180311b0a011c6f9809d1c1632a417d8705101a208c704409d803a14b42b283e6808f076c00180311b9200741de8e0b05aa0eec70240318062327c17d87cd0e261f1c3e780471baa1c144068d7b10463742023c01d0bbe)))) (q (q (ReplayFast.packedGroup 6 0x10cc1ad9083055100c659586f306b616f49a5803110d105c60b089d30126069c52f92a7296e2cac05083a902e24d2c5d8807b0175069e335813d048612840ae80ff058a05f439d878b0cd612840d393d1168e52dc95388dd165602841d481710bde4d2c69f86030e862ec45a180bb1e723bac10781b7279505c6001866b094205c49e886f30b7a4bbc1549499196617240eb42438816103412b860701120284a4c800325de0aa20b0c04314be097c595809901fe090c2048b6102460d6c5a38161153d095e52f840916c2048c04a82570fe21ccc743424387de2dac595857f0132010c52f81bb0cd64a9ca5b83a927a212845a3815d02fa1cf43b7827104860be459d425f8086297c0dd83ef16d62d340018b2b25d202643d8873f04be057407f817c84bf0fbc5b5800325d21eb43f6804314be046c12b809500ea022212bc3f508124f145b040ad849212d41f68473015a119c52e40ad88ce02b41f08b50815b119c2388095139a06ec05683eb16b61b9c2cb82b51649092656a847104922b542398a4b012a2b441ac85f907da0fac22e89ad15ae23c4569424988ce2b52117caff045e08ac735421391b638e44568ec2839b073410940dd84220372028c21100a103be320838e8113181c044403b807603ba08ec4330239088649e93b88187509c0614217871a0d9a03ac6a300e908561bb8836842711e4230420d800a09fa0fec2a70b31077600281fc81eb111c07a411d835e0472033c20d0616019a04acb2f16da0fac5b881dd16ea0fb44eb809508e6298c0e084ef042507765b683ed07d62dc4597846715b22d7404c84b50afe02840ee866b097a3dac1f0845d03ae2dca0eecb6d07d62dc41f689d7165e15fc56c800316d20774109c3e116ad07762cb80ad065e1aac39341aba94e43a2087c1af09ad033663382bd187500860018041047e0084925833480430084066810f0082000c11f81ab01ee07fc9258258835711b4066d249008206aa010c02100060c94020823e8043000c020823f0006008419380cd03ba084c05e41dd83ba084e233811483bb00842eb4035806a35e473180291ddd06de2d1859f0b4216e40b241b5826e0432093c46508c60cda076c005117e049c07690d8824f094c00286a7097614ac06cc5910aca1ada00ed0590039009e002802717b10336024827a804f02f4000800300d60014066833104061cd414781af004e2f6c4f58ba90bea350418b861903b9033605e80d904f502f600180bd064a0c641938027000a2f6c00280cc817b000403140558002000c0358331024e080c17b8635017a0a3c0a0856f00a90376002946714e9009e000802726b60fcc024889a80c700144a9402780020124013404780d60e1a013c0270006018c1018207008d009e00180630656009c0ab806b00b200043328005022211bc1ca885280c7009c001806b0406081c19886ed00c615b432682c680c7192c0db404780d61a640a583a7008d009e000800300d60ddc18c83250de6009c06c835b07fa037411a81b50142144c13b80030436084c8cf8cc51c92018c25842138006086c002895b022a106c2de879703161a2477c4063819616dc160806281bb0364000935b00d640141f940d980020122013c6a30d4a0d6c01340b99cd630c47594027800201ac80280a1107e49bc40f400184ee000c10d806b000a031402182151252284405c92e30002009c06c8235066a0cc41bb81cb04d60d6c15f86a524de1df43a7820b157e03720d5c23f0005009e03592e30006284410386410002009c236800500860512013c33508aa2172000c1ab00d6000c50883ed23fe4b8c1108277018a086c1bb82bf0efa1d3c3c087bf042208540028111059a294c01380030436001411f8abf000207ac1cb80ff1ef506ae0d5800300d624a4021833101b301ac971821507ca471410980d9048d084e03592e3169e000c166823e835706ac108c3ed0086001453941ab88da089c13b81ab00d608541f68005069e044408083ef099a48ac7fc41d3a49e362c19a41cf81fe048431082cb26f60e220e4c3c71d29066e9d6954283330b8c72341978506221a0c7c9111079062e049831282a306c45814145822a416400f40fd809e1122078c47318cd039e0e280ad0d5e47a2068c03b124500de01c80371031022637685bc8107074c0a3406782820d2c1ea40578a6e015a028c0050901007e7e48fd31f56020c00f8fd51c96019c76b8051019608bc1df8fcd0aca284c04482f5009a3f2a044c051003e3f5420d83691525020e0338ed71c9616c47d580cb045e22547e5406780a2007c1788fd4803f211c7258fd3003e1ee43848fab10463f2a02ac35504ad01460288ed71fa20f247e440519fa23f240288fc91fa202841dd83e5286e3f32028c3c71fa9011e2328828803f147c1cb801f083601fc7e483cb077a0f1c76b8fcd1fa201f43cc840f05de137c7e58e4b1fa615cc7d585b705d60db402c83d101cd007e2f7841b1f922a4c41083cb077a3b5c0788fcc803b045403f4003800a01ac00e801f0b6a1be400a8a591656073c9459219163a0484001835b02222cc40dd80ff028a1cb439c8345165219349024003800a007400f8015163e16d452c8b2b039e486458e812106d604440dd8161153e03fc04480030312029c06d403d8bf601fa00fc00500aa00f4023801f290d) (q (ReplayFast.packedGroup 6 0x78c40d823b12422dfa023c115003e011606f81e4805700641f68043154226341f78c471752000403a857f1f720fb400c8ba907de311c2bf82730086000403a83931e5d000600c83ed07de000405f402586ca006603a83ed07de072c02f805d003200940158045000a011c030833504a22d2c20d80b903a6036c536818480c301d400c8ea7008f011400283ef008e00ac1f69228808b00ac1f783ed00ea017400c802500be3a3474a83c71d22490c19a8e8a80570fbc1f6807500ba006401281cb03021bcc19a8319016e1a94346821303a608ec45780011d22072474640258206000c74a857f1655006602e807500860fbc062802b07260094022800300c2033c0e390eb22120064879406180ba0114018800307de040c015802507ca074c021839300ea0314379835b1512018422683fb0a061a942bf807080c300ac544835b0de601140018043004a017c19983e503960e4c06b805d00ea0fbc070932702b207348e0807902f2103c09180f3097e0412022c02507ca00ac0e981cb00ea0cd418c823b008a1bcc352868d016e22bc00081a7024613dc28391c501dd0116015802503a608ec18c833500ea2afc1f2805f07da0fbc062882d1696490c90d81a720c602f40228342804b072c015805d00ea0fbca9b81810d8202d4044924f007e08f497c80b700c20092044c23f0006022205ac18100ba01d41f7877b000202d411f8088816b0b340154061a49a13d410c806106120c1a015c02b0396036c05a87cb27460e9403a8043256a026c41f857d026300843c3402b8056072c06d80b50f964e8c1d2805d00ea0fb409883350006060c1da8b2b09ee07c414541318396036c02f807507da056c5a588390261056e0e580db016a1f2c9d183a523fe01d4379855f0d4a026c41f857d00060dcc18c8210819f106c02e805f00ea0fbc12886110006071c0c3402b8396036c05a87cb27460e9402e805f00ea010c0628181048e0ed41d98b4b0a2600ac20d87b3000a0072015c15b10b6007c067913100561f6a0add45b009a3cfc1e5913e826f00bc1cb40cf90b649542d585b710a101761178147026e010c10d805f06660c0c1f2807507da0fbc001924f160a056c1de805d078e033c0e7405d841e0172117c1470436072c03a93a301b647fc23484ff14da089209bc147043609049dc405f839648640298c15278e017c37c83e5039648643268463026e11b403a8043020a000c07942258006060a110c0490436093a107d025045a3a3a038d1031d2243c4038902683db08bc9df4045808a086209bc0430886111c1da8137073106ee02e933a82ef42a478883cb2155032644083f10aca22cc001806b047a04a42c685910b960f8c14b81770a7e032201ec1070079037e08380de82db21bc306415f838a27aa01bc0371ef503c607f801e819f0fcc24980ce819b05b40a5401581e2024400a8c3b0dd628ac066813d03da1ec439f8b0b01fe2f0c5858a2b038a15c446892c281e311d4559401581e211c42da811506ee28d458580ff003e03fc193801516b103c62da80f1063a06ea078c1bb064e083c4e64015802a2212048c0e902be02840788b0d02be28b40488005022a04fc769415f87da319a00ac01502bd087e2e3835c84234e8c159823a841f014c19641fba54e0ed20e7c487120d06ee08a8775003d069e091921b013505c605e85d6803b066c00e41418a5a1f5a091c3f706c2087a089c0031c8e3a2417382e31d2e4d2c72e41038aba29840818b5b15ae040408989d5022a000c1a480a11da5044e1f68b6a8207119c5b5404980ea0122076c5b7013f0014023407788de089203ac3ef013e0fbc09a80750206010c03b8113028a08fca0180ec82270f9400183ef026a040c1f692ef277215cc34e953703f5040e09181cb0bc6044c19a80030d4e050406d83e5020505062f1812307de075c089833525de000c544813b29320fea091c5e30226048c03ac2a1274601d2091c043022a178c353869102260cd403b8337065a0d7418a84630756104c089833500860cb41f692ef0ab608845ac41138d460fbc19f400986ae00244a440e997ae11c47388a75008e555ca918bcd17ba36745d58111096a040420d81bb0246045474385f900fe1cb43088739121a21aa023c06b00062f5c02380e90632044c5e6863502e21bc4451814082e3000c02380e906320d92089c003008e03a418c8bab063e29d4a0d811317b903a6a0d8bdd17ae4a2c5d580e903fe0844a918bcd0227151408840e98006011c101806b052606bc1878bd7251653cc9a9404797ae044c0888b910006011c5d5931d11fa0d6c53a8bdd039e2e72023c11306ee0d74336806b17ae044c37881410c3204440df837701d2011c5ee833108d62f142fc94928227044c074914317ad044e5ef8b9117ae000c98e88fd14ea2f7437d8ae681d33a045eb846717ae4a2c5d5813d02222f14080801f00424fcc08980e908e211743a08bcd0c462f7c2258fbd2a1505866378bc518de15ec5e4410586b20b3a056c549020a0dfc35c8fbe8113071c86e4031811200c447b8ad109722d7a044c03108ce0d02018c4a7049212d4056834d16b200c40d3816113a6024c050817101120d7412b93d0834f092405684b508de2d620b8c00300923c82018c4a7049202b41a684b516b205c40b089d30126000c050803125de) (ReplayFast.packedGroup 6 0xac02885bc81a7019c06940db80ce0fac01584cd0b4a0c32033c06701b5037e190832b08c603840da40db87d604a407940d7a27a3d2c1e5915281a700ac92a40c7824a085a021c089008600ac0dd404387c64714063811107d6034c01585b101ae0ddc021812b1ede38ec78c8f530ab200bca90816881af0f8c8e280c707d604ac0638f2d00d603d45d440d38056142442d40c78056195a062c00d08ce05d2052c2e9003d015602a8ea702b6004202ac08900a9024e1a3824d041218740f88ac106b901562b985aa80a30804076404380a2015402883770086033a028c377012601ac15e82a501d2037c1f580ad0dde009c02887411709024e04980a5018a0fac07440c5831612d40b386eb0e1e47a43d883e103261cfc0bf8a6a814b0ddc0218a72812712d401081bf02d9015623980d48087044425a811b0202015407480930dde037c021864706f1010e08884b5018a03bc59b873d0b1e010c1f18ba08127044408084b50236024c0778b370e762ea4397926312cd024e02a80e9022212d408d8093166e1ce43d5837d06f2019c25140938222062c3a080d680ab044408084b5083601544f3809280ab16c40888101096a046c05280c501de2cdc5d4873b0e7a1bc4397858f24c62e9422f8805032a034c02a80da814b044408084b513cd024e044804901de024c08a8ee280cf01ac056403f80e222ac217825a801f003c329823f277200fc30384750272007a01fc60708ea0452007c605007e362c35180a5001e1a942ff86490296019c0ed8653018e07cc41f403f8c921a9401f86a300ce002c0a58165107d003e2ff86050056003a021c1bd008501862238060825300ac13d40dd80420372028c02100a1047601591ec81eb00ac80240df8056191205fc02b211902ee0cf811c814300ac32e405980562fba013c0270043000c0108325009201640108003064a018c18f9142804311d4010807b005604bc05d402188e602840108062814311cc006800508de20c40cd80a0817702d4945800500064f8c09d80e8816b036c015805980d601641b2403b81be00ec09a4099801a012426f801181120322006c00d0132012411f400d816a00ac31e804700561a9c29580990022012434e869129a6111422c83750b26003405d81d7083102ee02380110056102c05f85610aca4b640d480f4816b11b40084099a5de012400180990112048c790409980924ee2008c011008d0086379923280231a9c04480110056008458580b503163cac7919329085202ec798402181120084008804901323c82010c0d500560044044811123ca09f40c58f2a802301240028145000600ac024815d01b60044103823c802300ac0eb802b01b6000c024812910c600440d4865f0042318c1dc415d80064c2c379804682b700ac8f2415980560a22068c80b032d03362458e9f0a0e1b6c6a9861f082e0b4a01dc1c5016900de068803b006d003e007836e80cf003c06640018002019a0a8c00102bd053600081708287000444940158002005209dc00119dd018e0008062826b00040a8413380022c1a095c0011179048e00081888237000409941058002081207cc001029903d600087fa81e700040ee40ab800202aa061c001018503be000889881db003c44540eb801e050a070c00109c1037e00081b081b700040ff40d98002074206bc00113e1035600089ea819f00044cc40c58002278205fc00f0a2102e600089d2816f00044e040b5800226fa057c00107e5003e000800e815b00ac9ef406d805601b437786450a121a9404d406d805601ec5f791ed256a02b40158bef23da1bbc322850907de0fac12c84c5015e01b419c40af80f6011476940ad80f600ac37786452516485c0cf887f00b216845f791ed27aa14240c18b99091612fc0d9408380562fbc04140a980564f52043c087077102868a980ed22a101f6050807d024502860008f4c812715fca2040898002028203cc02b00b101d600290cf1e3e099484a4071800a099a033cba913d603545db405f85e6063a004c2350011011e01581348087024c9a1402b87c601242e485cb0056142402183eb01921a9c02485a70252100c29f86cb0b221594a1783ef009215440ce81a9242e00440ee4043809200ac09480430a121a9c06c40438056012428481290b961724994856511065334a5885910236006c0c8812a80574bbc02480030b9617242d3802b0092172c2e485a7074e1014a44846d26fd00ae317816b01d6019a012c2ff05c100661c9895b03410006012800100ea0fb40218019008e017c015406181ea162a02fc547008a131402ec7b301e500ae00c818d0055011e1138019803210fc03a80190276000404d40198032007c015800100ea0fb402183ef21ba434c054857f078e1bac5398a0902210066012801908da03e2012c043004a01743038115003201d41f68045008e013c32586a506ba052c1058a1d29a2025a02ec5ef00ba0fbc015800107da010c5618c7f02f60f7463987b10e7e0fb400c83ef119e03a401580431586070c01280a91626026416880af122605f463b84a701220574975405d87ca17bc0158001003201d41f6804329c21eb43d487af0f161dcc412805d0afe083460681fd0b82165462c8bfd0a922d4c494833121b9017601586eb07ca000400c83ed008629cc5db8bd9038602b459581112a8a))) (q (ReplayFast.packedGroup 6 0xe404380c50072021c6c58001248601ba01cc039018e362c02e8005291e026a02ec00524a9015e02b80ae80730014029846508de031c00280771012017423a8473023204f4002803906a610bc17387c101223a24863871b285a1524634405d800a004c0598e471f5a01fc7d48faf03b2174c29b80c9144a017405140c98716024409b857724e101de002846f018e004c03b8a25015d031e239800c8153024c86640018002194c007864f0192485c0ce80a90a5a07dc0f8800b018e0d8a054c0010ca60324945800f000a004c9dc823f06be02a2064c001001e0d92063c23d08da14b40a08df7184e03ac25b83a680030014009847108ea11b401f800081830a1406040b7800a02da05fc44100ad02e600292b5013500fe0028573007e02fc0028041017102fe2b980050bca00ac05ec3cb1dd100fe5c08a25007e054c0c140bb8bda10bc2f240b988364ad49f98298816f40741368f1e8163004c057c57f0121021e04c80af0162006404380050afe004a058c089000a05ba057c0b1003e02bc04480050092019c00940afa49602ba058d1d5015f006408a40ad8136012445940ab8af6004a00acb4d16c230ac05c400180020052048c001012102a60008102814f00040b040a1800203a204fc00101b9025e00080bc810f000409f40858002071a041c001042902060008b1280fb000405b407b85d2014a02bc46700ad01e6000945480af000400c804700ae01cc915801280af015c00c806d808e01a6044925480af015c01080050222047c00f405780420e4c21f80c8803301a4233805700da018c3798021001a53dc949801880db119c02b8069001a0224a7b809a80af119c006808900f24954233807900ae11bc5398111011203fc0958ed280af119c03c8053001a004c044806900da060c6ef88ab00e2195c1a983cb0f6e3ca478680571e4901e60008467013e018c1ad8133027501ce000814c80db01240098431086a01a405880e3079a1d9a031c00100c501a6036806900920034945807280d3000403681b90b7a1bcc031806880e701cc000800500420374088813101e101ce0368069886a01a2036c66b097e4f44250835d033a1bcc90b80490b7901a625f806d00e602642de85d525261bcc10f8093116e01a2039c3fb297a0342036c09900da12fc22285bf0232102404c867d0286026a036c41b097e16f4379835d27a21034205809724020bcc03683c7002501b686c949f22063a44839818f21cd01a6236846f0fe60ee404380730592043c14940679f5a017e1e58ed280a7014c86f4059859a068a029c049002643b41e580891e6100ce00080ae805f0224015802d001a137c459402d809203e4015c02b1e4251f404d402b80560b940f1925502ae00b410d814703d20bf41968053066500b60168012805700ac0d6924b0026078c9dc802d97761d3438280130796026c0138e8c805700ac01980130a42078c71781df1e5a07ac79191b51e4900ae0f1801304da00ac33c924b1e4100ae009826d1e4217bc0f18013276601a413682a928fa08e400984830e9617ac0f08f23049a10e402f8efc804f000426f80af21c20f440d5401780260f2c0c180cd1e51004e74a8017000240ac01681ed2212004c797809b09be02bc87983d1053e529a009c1ed002603e41f4823f00624412009d1091d2a009c04480010e9a1c1404d84df002602ba013c01721d6009c044801703062ec4a5e8502804f40ac293802f160a07aa00bc001002e43ac20d80890306026c26f80af07b6009c3b684170229009e7dc8aab084a43fc1b990dc802f000487582af07a202bc26f807d0135004e1e894a721e500060098509000200ac112401387c6009c00980011575004e02c93b9000247140018027074616c40338017066e0cb437a862b088e0ed400980812592020c0828b230246039c590401780ce000401380f5036e05944ad81470222000400185090246005c52c406788ea01ec0008003004e16c403385a3036e051c0828b1b02462c8404a80ab01f5019e03c836480c351ec9a681fa80b3000414e405180aa010e59580d5006b016c5394027804e14240158bb1000207c40f784f700160f8c1da402787c64712000c08900a2028401a83eb004e000201ac0550002014413b821b005616c412383e3238a05dc01a913b1e7a032c16140358056000412380c900a20f8c3e1848b238a05dc02a8043043616c41c5884f005e00d479f8f491e8614dca2f880d10261c1436787bf27ee0fe41cb4035805e00ac4278043043616c41e580cb0fb644fa000c00100a200ac1f18035238a474c11a9254806b00ac0c1400180b208ec0fc8051122a00d405f86df014205641f5804300560f8c14581830746471496480a7175205441bf80d512022f645c78001176e1eb43d891e9011a1e543ee93b52792031c1e94059847e014405083eb004d01461f180e100ce00ac021825d01a60fac10d85b1238a016411a805100160214040859307b213dc29683b104b20f3c38e87b303aa42b440987bf17860e5c038405181c201440698165076a02b45a5825901b501661d1806707d600ac11d872b03f22dfc1408bb680a3038406983eb00f216840b2808101521bbc030806d07b20364086859f143a014402c80bb023a098c06f8477293a0cc205dc65327f602ec5a040e18056019c0c140518dde) (q (ReplayFast.packedGroup 6 0x2e0168004800f005c01180070002000c02880a10dd600541bd87ad0ebe277c595814700ca07e40048bd9007a0c8c0054023800e000c00a92ef0037493c92a4015802a005e0088364802b001c001801b002e007c093846f0029006e23a8017800e000c018800b800e00040214007801611cc00b800b004204f410d801b000e00cc08b8046802f0034005802100d1002e005804f0052018a009c255004d002e01f80130072002c009803f002e0cc41b9949d1b1611dc21e80ac802700fc00380490026008c00884670116029a011c00700a600fc0248013002e00045ec85f517b6022400c8044802f00fc000832108c611b42388a730046041c5e1400b807e001c02480130002028410d800b047600c402080170b6607e4026804b0662015c01b841b08ce0bd44178ba88097001c00083210ca611b42388172807f00fc0364045808a019a01bc0370096184400880448097027411d4033846a012c0194047801600c400b942d0e2a1c143a48032802b001c00a8036803709dc00d4029808e00a202bc0f70051013e13b80b480974d6c014400b801640a2020c00b204100f600582308077002c119403780163de2018c00b1cb9007e005901e802f002c811401580a200ec0418015002e042c04080651629005e028801716b1002e04c800b003e000a005c031000e002a018c0130002007c04280111655002e0058229045600c2005c00b03c600dc0f4822d0331007e0f1823f000e007a01bc00b03c61b1a00fc01f006e01cc01cc0112b0d00de003801f291e0224056401f8092022400f4031801639ea00fc00b0446078c258807f0fce0b941e58ed4802f024401d808300ca31a2005c007002e007c32980fd009e520c01b883108b2002c134803080170e040058383009e20b42f0933303c608ec18c848f048a121201bc04f06c9007e00b804f03c608fc9dc8831005d005e0448037003e01240f18039002e08ec0014039802601ec02f403783c6007c02481490b7e00dc00bc2fd00720e041c18017090900e617e914300e500de01b81e30b7e08a4000823b0072012c0174039a1120ba47c740379c9a0ba475a401f807202640f1801f04c208a4317401f8002078c01b852703d61d4c3df801f06a6035a01cc0a5227900c60a3802f806200e407f802e807302240918003000e3b4a018c00114b1006e000803100222cac23a846f003600040188011007602d401c8001016a004418f8465000e03545d48bd917862f2c38f8c2a80732ea45ec8b8f1786188401c403186ca006e018801b00022caa00dc03d03ce006a01ec005006200f4000811101aa2f04014403d80022f6a018c473003500a60208029002200c401484710022015c10e8611000e00f202bc467005101060008a6508e62dfa018c001170900be0008110805b0034055402b80b6006a014c00116fd009e003801e802b02545ac85f90029008e0508a73273e008c5d44017808e025a003c0bf000e008408a4007800e005c020846708e6011c1f084e50185001e0448007001a026a00bc02f002e4ee411f80070062409a00bc007009200b40099027078e4082003c4df087e00ac4538089001a004c0c1824b006603340ec83d10db2015c12e80171d1a3c8c01390e521c200a43e687c50bb2039429b804d000e2004046808f0aea01f200bc00d002600ac044805704ba10fc453824b03b2005c1e585d91c5e3c9429b804d294e0e7c38285750ab220342a580911e1a086c21181f500b1015e87483cb1e5900ae006801307d200ac05e9020808f0224238845d0022011c27184df07c220fc04d91c5000601ac1478c57040e080c2838637088d014602880011751014600880470006000403c8012807f00fc008806300220034479814324a900fe0088001047e014201cc5f929010076308801c8037001400d8001270e29ca00dc057007e00e415e805d0022006a02ec057007200fc0008111262e29e202bc57b0afe29cc0088a78807300e402b800114e5015e233801100ae000453c4057821200440238639007e062c04484b30be63daca3d8f72807300fc528809f1542004455284b9007100fe00080ce807321bc2bd884d0c610096310816280370034009401189be006c02480108037119c378808907c211c422e8669004a20fc1d883b500c2006ca2e40258abe1aa2005c1af0049001605080018072021c02380890002002c01c808700ae106c00286110cf1001601c8005002617bc01f4057801601742f68039000a004c0438001257e015a02ec00b0bca2ec4002801300ba02dca5e818280bb002c00283cb05c63ba201cc46f011200e4005805d018e01bc05d867880df11d430880c70016022401c85ed00ba1a9411c842b0bc9017600280c7016100e604480c70016055c381400b8016022401c805d02ae053c0aa8253265a4b2c27b823d034a030420b405d801600e404480b88073534c005c05d0072021c0028089008e002c03880930231002e0028039010e0174044804700163edc885865705ce02a2005c00500ba022401c80a300ee086c11081470016007c86f806f04a5002e09681ef00160ac401c808900ba00241828001066e001402980af11560b9c03a40af850e12aa051c0050e4600fc024801280ef146400280890e3a00e404383970f721c240238013079615fca2f8f2480df0b9c04990c280bb) (ReplayFast.packedGroup 3 0x423980028003000c00280070002119c00e400788e2000a002c0110007000c00080d48007001c002800100060034004800b063616d40108b2b17b22e3c2a4802510761d8411b803a8017008400d801e8013001c001930b0de6001c00080030b6a00845ed8bd90bea20c40294003801600bc007802b000600c49658003022600c40048146801f0004005802f006a0152005c007000a00040098319001e002c5398bdb17b22e3c0e086e702421884088860101fe2f0c48485ef0031004e000801314e5003e0008007064e002c5ed800f00320512005c005001a002c03980aa8017001400680550016032c044957b1e91)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39686 : (runProg 6 (evenMask 217) (s39686,get4 s39686 0) p39686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h48 h78 h86 h88 h90 h94 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,Z7172,(R u1 Z3 1)⟩,⟨Z941,Z4811,Z941,Z941⟩,⟨Z2105,(R Z5490 u48 48),Z2105,Z2105⟩,⟨Z2994,Z6627,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z233 65),(R Z4034 u48 48),(R Z7354 u98 98),(R u65 Z233 65)⟩,⟨Z1154,Z4958,Z1154,Z1154⟩,⟨Z2315,(R Z5870 u48 48),Z2315,Z2315⟩,⟨(R Z3200 u30 30),(R Z6785 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z472,(R (R Z4297 u48 48) u86 86),(R Z7556 u88 88),Z472⟩,⟨Z1371,(R Z5141 u78 78),Z1371,Z1371⟩,⟨(R u113 Z2531 113),Z6120,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3316,(R Z6920 u28 28),Z3316,Z3316⟩⟩,⟨⟨(R Z694 u30 30),Z4706,Z7804,(R Z694 u30 30)⟩,⟨(R u94 Z1644 94),(R Z5324 u86 86),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u38 Z2773 38),(R Z6371 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3550,Z7047,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R (R Z7205 u88 88) u98 98),(R u65 Z31 65)⟩,⟨Z974,(R Z4855 u48 48),Z974,Z974⟩,⟨Z2143,(R Z5604 u48 48),Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R Z6708 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4098,(R Z7409 u88 88),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1188,(R Z5008 u48 48),Z1188,Z1188⟩,⟨Z2344,(R (R Z5992 u68 68) u98 98),Z2344,Z2344⟩,⟨Z3220,(R Z6817 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z518 15),Z4360,Z7610,(R u15 Z518 15)⟩,⟨Z1429,(R Z5197 u86 86),Z1429,Z1429⟩,⟨(R u49 Z2548 49),Z6166,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3394,(R (R Z6947 u28 28) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z744 79),Z4740,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),(R Z5365 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),Z6443,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3593,Z7074,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3869,(R Z7237 u28 28),(R u65 Z69 65)⟩,⟨Z1023,(R Z4899 u48 48),Z1023,Z1023⟩,⟨(R u108 Z2178 108),Z5740,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6731 u68 68),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4164 u78 78),Z7488,(R u79 Z346 79)⟩,⟨Z1204,Z5050,Z1204,Z1204⟩,⟨Z2386,Z6032,Z2386,Z2386⟩,⟨(R u127 Z3248 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z576,Z4532,(R Z7663 u28 28),Z576⟩,⟨(R Z1468 u30 30),Z5221,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6224 u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3458,(R Z6974 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z763 15),(R Z4765 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1932 38),(R Z5398 u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2882 u40 40),(R (R Z6535 u98 98) u99 99),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3641,Z7101,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z3980 u78 78),(R Z7287 u116 116),(R Z165 u36 36)⟩,⟨Z1082,Z4934,Z1082,Z1082⟩,⟨(R u108 Z2275 108),(R Z5843 u48 48),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3139 63),(R (R Z6752 u28 28) u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4244,(R (R (R Z7522 u88 88) u98 98) u99 99),(R u1 Z414 1)⟩,⟨Z1287,(R (R Z5081 u78 78) u86 86),Z1287,Z1287⟩,⟨(R u108 Z2493 108),Z6072,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3265 63),(R Z6898 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4656,(R Z7746 u98 98),(R u15 Z621 15)⟩,⟨(R u94 (R (R Z1550 u78 78) u86 86) 94),(R Z5299 u48 48),(R u94 (R (R Z1550 u78 78) u86 86) 94),(R u94 (R (R Z1550 u78 78) u86 86) 94)⟩,⟨(R u113 Z2727 113),Z6291,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3515,Z7014,Z3515,Z3515⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4788 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5417 u86 86),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2947 113),(R Z6579 u99 99),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3697,(R (R Z7134 u98 98) u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R Z7185 u116 116),(R u65 Z19 65)⟩,⟨Z951,Z4832,Z951,Z951⟩,⟨Z2110,(R Z5495 u48 48),Z2110,Z2110⟩,⟨Z3005,(R Z6663 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z247,Z4046,(R Z7361 u98 98),Z247⟩,⟨Z1171,Z4963,Z1171,Z1171⟩,⟨Z2321,(R Z5955 u68 68),Z2321,Z2321⟩,⟨Z3208,(R (R Z6793 u68 68) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u26 Z476 26),(R Z4301 u86 86),(R (R Z7564 u88 88) u116 116),(R u26 Z476 26)⟩,⟨Z1381,(R (R Z5168 u48 48) u78 78),Z1381,Z1381⟩,⟨(R u113 Z2535 113),(R Z6135 u99 99),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z6930,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),(R Z4718 u48 48),Z7814,(R u15 Z726 15)⟩,⟨Z1659,(R Z5344 u86 86),Z1659,Z1659⟩,⟨(R Z2800 u102 102),(R Z6388 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3564,Z7052,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R (R Z7212 u88 88) u116 116),(R u1 Z36 1)⟩,⟨Z982,(R Z4879 u48 48),Z982,Z982⟩,⟨Z2153,(R Z5647 u48 48),Z2153,Z2153⟩,⟨(R u127 Z3050 127),(R Z6714 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4112,(R (R Z7424 u28 28) u98 98),(R u15 Z302 15)⟩,⟨Z1192,(R Z5032 u48 48),Z1192,Z1192⟩,⟨(R u38 Z2353 38),(R Z6007 u68 68),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3224,(R (R Z6828 u28 28) u68 68),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z531 15),(R Z4456 u48 48),Z7629,(R u15 Z531 15)⟩,⟨Z1439,(R Z5203 u86 86),Z1439,Z1439⟩,⟨(R u113 Z2572 113),Z6184,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,(R Z6953 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z748 79),Z4749,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1875 38),(R (R Z5369 u48 48) u86 86),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2849 127),(R (R Z6456 u28 28) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3614,(R Z7082 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R Z7253 u98 98),(R u1 Z90 1)⟩,⟨Z1046,Z4903,Z1046,Z1046⟩,⟨Z2203,(R Z5748 u48 48),Z2203,Z2203⟩,⟨(R u108 Z3100 108),(R Z6735 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z359,(R Z4180 u78 78),(R Z7493 u88 88),Z359⟩,⟨Z1235,Z5054,Z1235,Z1235⟩,⟨(R (R Z2398 u78 78) u102 102),Z6044,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3252 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4542,(R Z7677 u28 28),(R (R Z590 u28 28) u44 44)⟩,⟨(R u94 Z1479 94),Z5255,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2665,Z6232,Z2665,Z2665⟩,⟨Z3465,(R Z6980 u28 28),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z790 79),Z4769,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1942 38),(R Z5402 u86 86),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u104 Z2888 104),(R Z6547 u98 98),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3647,(R (R Z7108 u28 28) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3986 u86 86),(R Z7291 u116 116),(R u1 Z195 1)⟩,⟨Z1089,(R Z4941 u86 86),Z1089,Z1089⟩,⟨(R u108 Z2280 108),(R Z5848 u48 48),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3152 127),(R (R Z6761 u68 68) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4266 u86 86),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u65 Z437 65)⟩,⟨(R u26 Z1308 26),(R (R Z5086 u78 78) u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2511 49),Z6088,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),(R Z6903 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4664,(R Z7758 u98 98),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5305,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6312 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3525,(R Z7031 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u26 Z882 26),(R Z4794 u86 86),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u104 Z2065 104),Z5440,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2956 113),(R (R Z6591 u99 99) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3704,Z7148,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R Z7192 u98 98),(R u65 Z23 65)⟩,⟨Z964,Z4842,Z964,Z964⟩,⟨Z2130,Z5501,Z2130,Z2130⟩,⟨(R Z3014 u90 90),(R Z6691 u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z261,(R Z4058 u86 86),(R Z7396 u116 116),Z261⟩,⟨(R Z1179 u88 88),(R Z4987 u48 48),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2329,(R Z5963 u68 68),Z2329,Z2329⟩,⟨(R u94 Z3212 94),(R (R Z6802 u68 68) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4306 u86 86),(R (R Z7588 u98 98) u99 99),(R (R Z506 u78 78) u90 90)⟩,⟨Z1389,(R (R Z5183 u48 48) u78 78),Z1389,Z1389⟩,⟨(R u113 Z2540 113),Z6147,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R Z6934 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),Z4728,(R Z7837 u116 116),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5349 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6400 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3572,Z7062,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R Z7218 u99 99),(R u1 Z40 1)⟩,⟨(R Z991 u28 28),Z4888,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u108 Z2163 108),(R Z5702 u48 48),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3061 127),(R Z6718 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4126 u78 78) u86 86),(R (R Z7450 u98 98) u116 116),(R u15 Z318 15)⟩,⟨Z1196,Z5037,Z1196,Z1196⟩,⟨Z2358,(R (R Z6019 u68 68) u116 116),Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4488,(R (R (R Z7643 u28 28) u98 98) u99 99),(R u79 Z550 79)⟩,⟨(R Z1443 u90 90),(R Z5207 u86 86),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2594,(R Z6196 u98 98),Z2594,Z2594⟩,⟨Z3437,(R Z6958 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z753 79),(R Z4753 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1918 u102 102),(R Z5390 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R Z6472 u28 28),Z2859,Z2859⟩,⟨Z3618,(R Z7087 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R Z7261 u99 99),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),(R Z4910 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2219 108),(R Z5819 u48 48),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3110,(R Z6744 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R Z375 u40 40),(R Z4192 u86 86),(R Z7500 u88 88),(R Z375 u40 40)⟩,⟨Z1261,(R Z5066 u78 78),Z1261,Z1261⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6052,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6886,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4624,(R (R Z7686 u28 28) u116 116),(R u108 Z601 108)⟩,⟨(R u94 Z1483 94),Z5285,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2673 u36 36),(R Z6255 u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3491,(R Z6997 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R Z810 u78 78),Z4779,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1977,(R Z5409 u86 86),Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R (R Z6559 u98 98) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3670,(R Z7114 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4002,(R (R Z7311 u88 88) u99 99),(R u1 Z211 1)⟩,⟨(R Z1100 u30 30),(R Z4947 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5853 u48 48),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3163 127),(R Z6766 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4282 u86 86),(R (R Z7535 u88 88) u99 99),(R u65 Z447 65)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R Z5095 u78 78),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u49 Z2517 49),Z6095,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3293 127),(R Z6908 u99 99),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4680 u48 48),(R (R Z7766 u98 98) u116 116),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5310,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),Z6344,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3534,(R Z7035 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z4798 u86 86),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u104 Z2076 104),Z5451,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u26 Z2969 26),(R Z6600 u99 99),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3724,Z7159,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,Z7200,(R u65 Z27 65)⟩,⟨Z969,Z4851,Z969,Z969⟩,⟨Z2135,(R Z5505 u48 48),Z2135,Z2135⟩,⟨Z3018,Z6700,Z3018,Z3018⟩⟩,⟨⟨(R u38 Z267 38),Z4093,(R (R Z7401 u88 88) u98 98),(R u38 Z267 38)⟩,⟨Z1184,Z4999,Z1184,Z1184⟩,⟨Z2340,(R Z5980 u68 68),Z2340,Z2340⟩,⟨(R u94 Z3216 94),(R (R Z6808 u68 68) u98 98),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4328,(R Z7595 u98 98),(R (R Z510 u78 78) u90 90)⟩,⟨Z1425,(R Z5190 u78 78),Z1425,Z1425⟩,⟨(R u49 Z2544 49),(R Z6159 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R Z6943 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z739 15),(R Z4735 u86 86),(R Z7850 u116 116),(R u15 Z739 15)⟩,⟨Z1783,(R Z5356 u86 86),Z1783,Z1783⟩,⟨(R u63 Z2815 63),(R Z6416 u99 99),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3578,(R Z7068 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,Z7226,(R u1 Z44 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4894 u48 48),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2169,Z5729,Z2169,Z2169⟩,⟨Z3071,(R Z6727 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z334 79),(R Z4146 u78 78),Z7484,(R u79 Z334 79)⟩,⟨Z1200,Z5041,Z1200,Z1200⟩,⟨(R u38 Z2368 38),(R Z6024 u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3241 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4504,(R (R (R Z7649 u28 28) u98 98) u116 116),(R u79 Z557 79)⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨(R u49 Z2598 49),Z6211,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,Z6969,Z3452,Z3452⟩⟩,⟨⟨Z758,(R Z4760 u78 78),Z758,Z758⟩,⟨Z1923,(R Z5394 u86 86),Z1923,Z1923⟩,⟨Z2874,(R (R Z6484 u28 28) u116 116),Z2874,Z2874⟩,⟨Z3633,(R Z7093 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z152,Z3884,(R Z7269 u116 116),Z152⟩,⟨Z1075,(R Z4921 u86 86),Z1075,Z1075⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5833 u48 48),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3124,(R Z6748 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u104 Z394 104),Z4230,(R (R Z7508 u28 28) u88 88),(R u104 Z394 104)⟩,⟨(R Z1282 u90 90),(R Z5071 u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6064 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6891 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4640,(R (R Z7739 u98 98) u99 99),(R u108 Z610 108)⟩,⟨Z1499,(R Z5294 u48 48),Z1499,Z1499⟩,⟨(R u49 Z2707 49),Z6272,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3501,(R Z7003 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4783,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2006 104),(R (R Z5413 u48 48) u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2932 49),(R Z6567 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3683,(R (R Z7128 u98 98) u99 99),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4020,(R Z7329 u116 116),(R u65 Z225 65)⟩,⟨Z1130,(R Z4951 u86 86),Z1130,Z1130⟩,⟨Z2300,(R Z5865 u48 48),Z2300,Z2300⟩,⟨Z3175,(R Z6777 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z455,(R Z4287 u86 86),(R Z7544 u88 88),Z455⟩,⟨(R Z1364 u28 28),(R Z5100 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2527 113),Z6104,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),Z6915,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4694 u48 48),(R Z7783 u99 99),(R Z669 u78 78)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5316 u86 86),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2762,(R (R Z6356 u28 28) u88 88),Z2762,Z2762⟩,⟨Z3542,(R Z7039 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z917,Z4806,Z917,Z917⟩,⟨Z2086,Z5461,Z2086,Z2086⟩,⟨(R u26 Z2981 26),(R Z6618 u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3739,Z7168,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R Z7174 u88 88),(R u1 Z5 1)⟩,⟨Z948,Z4812,Z948,Z948⟩,⟨Z2107,Z5491,Z2107,Z2107⟩,⟨Z2997,Z6628,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z237 65),(R Z4036 u48 48),(R Z7356 u98 98),(R u65 Z237 65)⟩,⟨Z1155,Z4959,Z1155,Z1155⟩,⟨Z2317,Z5872,Z2317,Z2317⟩,⟨(R Z3201 u30 30),(R Z6789 u68 68),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4298 u48 48) u86 86),(R (R Z7561 u88 88) u116 116),(R u26 Z473 26)⟩,⟨Z1375,(R (R Z5144 u48 48) u78 78),Z1375,Z1375⟩,⟨(R u113 Z2532 113),(R Z6124 u28 28),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z6922 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z695 u30 30),Z4708,(R Z7805 u116 116),(R Z695 u30 30)⟩,⟨(R u94 Z1645 94),(R Z5325 u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2775,(R Z6372 u88 88),Z2775,Z2775⟩,⟨Z3551,Z7049,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R (R Z7206 u88 88) u99 99),(R u65 Z32 65)⟩,⟨Z976,Z4856,Z976,Z976⟩,⟨Z2144,Z5605,Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z6711,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4100,(R Z7410 u88 88),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1189,Z5009,Z1189,Z1189⟩,⟨Z2345,(R (R Z5995 u68 68) u99 99),Z2345,Z2345⟩,⟨(R u94 Z3221 94),(R (R (R Z6819 u28 28) u68 68) u98 98),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z519 15),Z4368,Z7611,(R u15 Z519 15)⟩,⟨Z1430,(R Z5200 u86 86),Z1430,Z1430⟩,⟨(R u49 Z2549 49),Z6168,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R (R Z6949 u88 88) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),Z4744,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z5366 u86 86),Z1871,Z1871⟩,⟨(R u127 Z2841 127),Z6444,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3594,Z7078,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3873,(R (R Z7248 u98 98) u99 99),(R (R Z87 u68 68) u98 98)⟩,⟨Z1025,(R Z4900 u48 48),Z1025,Z1025⟩,⟨Z2181,(R Z5743 u48 48),Z2181,Z2181⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6732 u68 68),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z349,(R Z4170 u78 78),(R (R Z7489 u28 28) u88 88),Z349⟩,⟨Z1205,(R Z5051 u48 48),Z1205,Z1205⟩,⟨(R Z2395 u102 102),Z6035,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3249 127),(R Z6879 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4536,(R (R Z7664 u28 28) u116 116),(R Z586 u28 28)⟩,⟨(R Z1470 u30 30),(R Z5243 u48 48),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2652,Z6227,Z2652,Z2652⟩,⟨Z3460,(R Z6976 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z764 15),(R Z4766 u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1933 38),(R (R Z5399 u48 48) u86 86),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2883 u40 40),(R (R Z6536 u98 98) u99 99),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3642,(R Z7104 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3982,Z7288,(R Z166 u36 36)⟩,⟨Z1083,Z4935,Z1083,Z1083⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5844,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3140 63),(R (R Z6754 u68 68) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4252,(R (R Z7523 u88 88) u98 98),(R u1 Z415 1)⟩,⟨(R u26 Z1296 26),(R (R Z5082 u78 78) u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6079,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3266 63),Z6899,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4660 u48 48),(R Z7747 u98 98),(R u15 Z622 15)⟩,⟨(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),Z5300,(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94)⟩,⟨(R u113 Z2731 113),Z6292,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,Z7015,Z3517,Z3517⟩⟩,⟨⟨Z864,(R Z4791 u86 86),Z864,Z864⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5436,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2952 113),(R Z6580 u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3699,(R Z7135 u98 98),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R Z7188 u88 88),(R u65 Z20 65)⟩,⟨Z952,(R Z4834 u48 48),Z952,Z952⟩,⟨Z2115,Z5496,Z2115,Z2115⟩,⟨Z3008,Z6667,Z3008,Z3008⟩⟩,⟨⟨Z250,Z4048,(R Z7366 u99 99),Z250⟩,⟨Z1174,Z4964,Z1174,Z1174⟩,⟨Z2326,(R Z5956 u68 68),Z2326,Z2326⟩,⟨Z3209,(R (R (R Z6794 u28 28) u68 68) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u26 Z478 26),(R Z4302 u86 86),(R (R Z7565 u88 88) u116 116),(R u26 Z478 26)⟩,⟨Z1382,(R (R Z5174 u48 48) u78 78),Z1382,Z1382⟩,⟨(R u113 Z2536 113),(R Z6136 u99 99),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,Z6931,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z727 15),(R Z4720 u48 48),(R Z7815 u116 116),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5345 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2801 u86 86),(R (R Z6392 u88 88) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3566,(R Z7054 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R Z7213 u88 88),(R u1 Z37 1)⟩,⟨Z983,(R Z4885 u48 48),Z983,Z983⟩,⟨Z2154,(R Z5648 u48 48),Z2154,Z2154⟩,⟨(R u127 Z3051 127),(R Z6715 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4116,(R Z7432 u28 28),(R u15 Z308 15)⟩,⟨Z1193,Z5033,Z1193,Z1193⟩,⟨Z2355,(R Z6008 u68 68),Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R (R Z6840 u68 68) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4460,(R Z7630 u116 116),(R u79 Z539 79)⟩,⟨Z1440,(R (R Z5204 u48 48) u86 86),Z1440,Z1440⟩,⟨(R u113 Z2574 113),(R Z6187 u28 28),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3432,(R Z6955 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z749 79),Z4750,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1887,(R Z5370 u86 86),Z1887,Z1887⟩,⟨(R u127 Z2850 127),(R (R Z6459 u28 28) u99 99),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3615,(R (R Z7083 u28 28) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R (R Z7254 u98 98) u116 116),(R u1 Z91 1)⟩,⟨Z1048,(R Z4904 u78 78),Z1048,Z1048⟩,⟨(R Z2212 u44 44),(R Z5749 u48 48),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3101,(R (R Z6736 u28 28) u68 68),Z3101,Z3101⟩⟩,⟨⟨Z365,(R Z4184 u78 78),(R Z7497 u88 88),Z365⟩,⟨(R u26 Z1236 26),Z5055,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6047 u88 88),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3253 127),(R Z6883 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4544,(R Z7683 u28 28),(R (R Z591 u28 28) u44 44)⟩,⟨(R u94 Z1480 94),Z5261,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2670 u36 36),Z6236,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3467,(R Z6981 u28 28),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z792 79),Z4773,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1943 38),(R (R Z5404 u48 48) u86 86),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u104 Z2899 104),(R Z6548 u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3649,(R (R Z7109 u28 28) u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3987 u86 86),Z7292,(R u1 Z200 1)⟩,⟨Z1092,(R Z4944 u86 86),Z1092,Z1092⟩,⟨(R u108 Z2281 108),(R Z5849 u48 48),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3153 127),(R Z6762 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4270 u86 86),(R (R Z7529 u88 88) u98 98),(R u65 Z440 65)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R Z5087 u78 78) u86 86),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u49 Z2514 49),(R Z6091 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),Z6904,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4668,(R (R Z7763 u98 98) u116 116),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5307 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R Z6316 u99 99),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3528,Z7032,Z3528,Z3528⟩⟩,⟨⟨Z887,(R (R Z4795 u48 48) u86 86),Z887,Z887⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5441,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2958 113),(R Z6595 u99 99),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3716,(R Z7149 u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7193 u99 99),(R u65 Z24 65)⟩,⟨Z965,(R Z4845 u48 48),Z965,Z965⟩,⟨Z2131,Z5502,Z2131,Z2131⟩,⟨(R Z3015 u90 90),(R Z6692 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4060 u86 86),Z7397,(R u38 Z262 38)⟩,⟨(R Z1180 u88 88),Z4988,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2330,(R Z5964 u68 68),Z2330,Z2330⟩,⟨(R u94 Z3213 94),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4308 u86 86),(R Z7589 u98 98),(R Z507 u78 78)⟩,⟨Z1390,(R (R Z5187 u48 48) u78 78),Z1390,Z1390⟩,⟨Z2541,Z6148,Z2541,Z2541⟩,⟨Z3328,(R Z6936 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),Z4732,Z7838,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5350 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6404 u28 28),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3574,(R Z7065 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z7223,(R u1 Z41 1)⟩,⟨(R Z992 u28 28),(R Z4890 u48 48),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u108 Z2165 108),(R Z5703 u48 48),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3062 127),(R (R Z6719 u28 28) u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4128 u78 78) u86 86),(R Z7451 u98 98),(R u15 Z320 15)⟩,⟨Z1197,(R Z5038 u48 48),Z1197,Z1197⟩,⟨(R u38 Z2365 38),(R (R Z6020 u68 68) u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3237 63),(R (R Z6846 u68 68) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4496,(R (R Z7644 u28 28) u98 98),(R u79 Z551 79)⟩,⟨(R Z1444 u90 90),Z5209,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2595 49),(R Z6199 u99 99),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3439,(R Z6959 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z754 79),(R Z4755 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1919 u102 102),(R Z5391 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2860,(R Z6479 u28 28),Z2860,Z2860⟩,⟨Z3619,(R Z7089 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R Z7263 u99 99),(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),(R Z4914 u78 78),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2225 108),Z5820,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3113 108),(R (R Z6745 u68 68) u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z377 u40 40),Z4196,(R (R (R Z7502 u28 28) u88 88) u98 98),(R Z377 u40 40)⟩,⟨Z1273,(R Z5067 u78 78),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6055 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6887 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z603,Z4628,(R Z7687 u28 28),Z603⟩,⟨Z1490,(R Z5288 u48 48),Z1490,Z1490⟩,⟨Z2700,(R Z6256 u98 98),Z2700,Z2700⟩,⟨Z3495,(R (R Z6998 u98 98) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4780 u48 48),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1999 u40 40),(R Z5410 u86 86),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2921 49),(R (R Z6560 u98 98) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3675,(R (R Z7115 u28 28) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4006,(R Z7316 u88 88),(R u1 Z212 1)⟩,⟨(R Z1101 u30 30),(R (R Z4948 u48 48) u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5857 u48 48),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3164 127),(R (R Z6767 u28 28) u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4284 u86 86),(R (R Z7537 u88 88) u99 99),(R u65 Z449 65)⟩,⟨Z1341,(R Z5097 u78 78),Z1341,Z1341⟩,⟨(R u49 Z2524 49),Z6096,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),Z6909,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4684,(R (R Z7767 u98 98) u116 116),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5311,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2753,Z6347,Z2753,Z2753⟩,⟨Z3536,Z7036,Z3536,Z3536⟩⟩,⟨⟨(R Z913 u86 86),Z4800,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5452,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2977,Z6607,Z2977,Z2977⟩,⟨Z3733,(R Z7160 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,Z7201,(R u65 Z28 65)⟩,⟨Z970,Z4852,Z970,Z970⟩,⟨Z2136,Z5506,Z2136,Z2136⟩,⟨(R u63 Z3019 63),(R Z6703 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4094,(R (R Z7402 u88 88) u99 99),(R (R Z294 u78 78) u86 86)⟩,⟨Z1185,Z5005,Z1185,Z1185⟩,⟨Z2341,(R (R Z5983 u28 28) u68 68),Z2341,Z2341⟩,⟨Z3217,(R Z6814 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4352,(R Z7596 u98 98),(R (R Z511 u78 78) u90 90)⟩,⟨Z1426,(R Z5193 u86 86),Z1426,Z1426⟩,⟨(R u49 Z2545 49),(R Z6160 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,Z6944,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),Z4736,Z7851,(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),(R (R Z5359 u48 48) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2826 63),Z6435,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3579,Z7069,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R (R Z7229 u28 28) u99 99),(R u1 Z45 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z4895,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2172,(R Z5734 u48 48),Z2172,Z2172⟩,⟨Z3073,(R (R Z6728 u68 68) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z335 79),(R Z4148 u78 78),Z7485,(R u79 Z335 79)⟩,⟨Z1201,(R Z5043 u48 48),Z1201,Z1201⟩,⟨Z2375,(R Z6027 u68 68),Z2375,Z2375⟩,⟨(R u63 Z3242 63),(R Z6861 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z562,Z4512,(R (R Z7650 u28 28) u98 98),Z562⟩,⟨Z1464,(R Z5218 u48 48),Z1464,Z1464⟩,⟨(R u49 Z2610 49),Z6212,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,Z6970,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z759 15),(R Z4761 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1929 38),(R Z5395 u86 86),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2877,(R Z6487 u28 28),Z2877,Z2877⟩,⟨Z3635,(R Z7094 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z158,Z3886,Z7270,Z158⟩,⟨Z1077,Z4922,Z1077,Z1077⟩,⟨(R u108 Z2271 108),Z5835,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3125 63),(R Z6749 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4234,(R (R (R Z7509 u28 28) u88 88) u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1283 u90 90),(R Z5072 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6067 u99 99),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3262 127),Z6893,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z612 u68 68),Z4644,(R (R Z7740 u98 98) u99 99),(R Z612 u68 68)⟩,⟨(R u94 Z1530 94),Z5295,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2717 49),Z6280,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3505,(R Z7008 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4784 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2007 104),(R (R Z5414 u48 48) u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2940 113),(R Z6568 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3684,(R Z7129 u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4024,Z7330,(R u65 Z226 65)⟩,⟨Z1141,Z4953,Z1141,Z1141⟩,⟨Z2302,Z5866,Z2302,Z2302⟩,⟨Z3177,(R Z6778 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z459,(R Z4288 u86 86),(R Z7545 u88 88),Z459⟩,⟨(R Z1366 u28 28),(R (R Z5123 u48 48) u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2528 113),Z6112,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),Z6916,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z689,(R Z4696 u48 48),(R Z7785 u99 99),Z689⟩,⟨(R (R Z1628 u28 28) u30 30),(R Z5320 u86 86),(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨(R u38 Z2767 38),(R (R Z6363 u88 88) u98 98),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3545,(R Z7043 u98 98),Z3545,Z3545⟩⟩,⟨⟨Z922,Z4808,Z922,Z922⟩,⟨Z2095,Z5481,Z2095,Z2095⟩,⟨(R u26 Z2984 26),(R Z6620 u116 116),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3741,Z7169,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3769,(R Z7176 u28 28),(R u1 Z8 1)⟩,⟨Z949,Z4827,Z949,Z949⟩,⟨Z2108,Z5492,Z2108,Z2108⟩,⟨Z3002,Z6659,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),Z4038,(R Z7358 u98 98),(R u65 Z238 65)⟩,⟨Z1167,Z4961,Z1167,Z1167⟩,⟨Z2318,Z5886,Z2318,Z2318⟩,⟨(R Z3202 u30 30),(R (R Z6790 u68 68) u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z474,(R (R Z4299 u48 48) u86 86),(R Z7562 u88 88),Z474⟩,⟨Z1376,(R Z5145 u78 78),Z1376,Z1376⟩,⟨(R u113 Z2533 113),(R Z6131 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z6924,Z3318,Z3318⟩⟩,⟨⟨(R Z696 u30 30),(R Z4712 u48 48),(R Z7812 u116 116),(R Z696 u30 30)⟩,⟨(R u94 Z1648 94),(R Z5326 u86 86),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2781,(R Z6379 u88 88),Z2781,Z2781⟩,⟨Z3559,(R Z7050 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R Z7207 u88 88),(R u65 Z34 65)⟩,⟨Z977,Z4857,Z977,Z977⟩,⟨Z2145,Z5635,Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z6712,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z4104,Z7421,(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1190,Z5011,Z1190,Z1190⟩,⟨Z2347,(R (R Z5996 u68 68) u99 99),Z2347,Z2347⟩,⟨(R u94 Z3222 94),(R (R (R Z6826 u28 28) u68 68) u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z524 15),Z4428,Z7622,(R u15 Z524 15)⟩,⟨Z1437,(R Z5201 u86 86),Z1437,Z1437⟩,⟨(R u49 Z2550 49),Z6172,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R (R Z6950 u88 88) u99 99),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),(R Z4747 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1873 38),(R Z5367 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2846 127),Z6448,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3595,Z7080,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R Z7249 u98 98),Z88⟩,⟨Z1044,Z4901,Z1044,Z1044⟩,⟨(R Z2187 u98 98),Z5744,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6733 u68 68),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z353,(R (R Z4174 u48 48) u78 78),(R (R Z7491 u88 88) u98 98),Z353⟩,⟨Z1207,(R Z5052 u48 48),Z1207,Z1207⟩,⟨(R (R Z2396 u78 78) u102 102),Z6036,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3250 127),(R Z6880 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4538 u48 48),(R Z7665 u28 28),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1471 u30 30),Z5253,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2656,Z6228,Z2656,Z2656⟩,⟨Z3462,(R Z6978 u28 28),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z766 15),(R Z4767 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1934 38),(R Z5400 u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2884 u40 40),(R Z6539 u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3644,Z7105,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3984,Z7289,(R Z167 u36 36)⟩,⟨Z1086,(R Z4937 u86 86),Z1086,Z1086⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5845,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3149,(R Z6756 u68 68),Z3149,Z3149⟩⟩,⟨⟨(R u1 Z426 1),(R Z4254 u86 86),(R (R Z7525 u88 88) u98 98),(R u1 Z426 1)⟩,⟨(R u26 Z1297 26),(R (R (R Z5084 u48 48) u78 78) u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6080,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3268 63),Z6900,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4661,(R Z7755 u98 98),(R u15 Z630 15)⟩,⟨(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R Z5303 u48 48),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94)⟩,⟨(R u113 Z2732 113),(R Z6296 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3519,Z7023,Z3519,Z3519⟩⟩,⟨⟨(R u26 Z875 26),(R Z4792 u86 86),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5437,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2953 113),(R Z6587 u99 99),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3701,(R Z7136 u98 98),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,Z7189,(R u65 Z21 65)⟩,⟨Z953,Z4835,Z953,Z953⟩,⟨Z2116,Z5497,Z2116,Z2116⟩,⟨Z3012,Z6668,Z3012,Z3012⟩⟩,⟨⟨(R u38 Z251 38),Z4054,Z7387,(R u38 Z251 38)⟩,⟨(R Z1176 u88 88),Z4965,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2327,(R Z5959 u68 68),Z2327,Z2327⟩,⟨(R u94 Z3210 94),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z481,(R Z4303 u86 86),(R Z7566 u88 88),Z481⟩,⟨Z1387,(R Z5175 u78 78),Z1387,Z1387⟩,⟨(R u113 Z2537 113),Z6139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z6932 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),Z4722,(R Z7816 u116 116),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5346 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6396 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3569,Z7055,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R Z7214 u88 88),(R u1 Z38 1)⟩,⟨Z986,Z4886,Z986,Z986⟩,⟨Z2155,Z5650,Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R Z6716 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4120,(R Z7445 u98 98),(R u15 Z309 15)⟩,⟨Z1194,Z5035,Z1194,Z1194⟩,⟨(R u38 Z2356 38),(R Z6015 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3233 63),(R (R Z6842 u68 68) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4468,(R Z7631 u116 116),(R u79 Z543 79)⟩,⟨(R Z1441 u90 90),(R Z5205 u86 86),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2576 113),(R Z6188 u28 28),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3433,(R (R Z6956 u88 88) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z750 79),(R Z4751 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1891,(R Z5371 u86 86),Z1891,Z1891⟩,⟨(R u127 Z2852 127),(R (R Z6460 u28 28) u99 99),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3616,(R (R Z7085 u88 88) u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R Z7255 u98 98),(R u1 Z92 1)⟩,⟨Z1063,(R (R Z4905 u78 78) u86 86),Z1063,Z1063⟩,⟨(R Z2214 u44 44),Z5750,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3107 108),(R (R Z6738 u68 68) u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z367,(R Z4188 u78 78),(R (R Z7498 u88 88) u116 116),Z367⟩,⟨(R u26 Z1239 26),(R (R Z5057 u78 78) u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6048 u88 88),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3254 127),Z6884,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z594,Z4548,(R Z7684 u28 28),Z594⟩,⟨(R u94 Z1481 94),(R Z5264 u48 48),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2671 u36 36),Z6244,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3488,(R Z6993 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z793 79),Z4777,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1944 38),(R Z5405 u86 86),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6555 u98 98),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3651,(R Z7110 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3988 u86 86),(R (R Z7308 u28 28) u88 88),(R u1 Z201 1)⟩,⟨Z1095,(R Z4945 u86 86),Z1095,Z1095⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5850,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3154 127),(R Z6763 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4271 u86 86),(R (R Z7530 u88 88) u98 98),(R u65 Z441 65)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R Z5089 u78 78),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u49 Z2515 49),(R Z6092 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R Z6905 u28 28),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z643,Z4672,(R Z7764 u98 98),Z643⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5308 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),Z6320,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3530,Z7033,Z3530,Z3530⟩⟩,⟨⟨Z906,(R Z4796 u86 86),Z906,Z906⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5447,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2961,(R Z6596 u99 99),Z2961,Z2961⟩,⟨Z3719,Z7150,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,Z7198,(R u65 Z25 65)⟩,⟨Z966,Z4846,Z966,Z966⟩,⟨Z2133,(R Z5503 u48 48),Z2133,Z2133⟩,⟨(R Z3016 u90 90),Z6695,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u38 Z263 38),Z4072,(R Z7398 u88 88),(R u38 Z263 38)⟩,⟨Z1181,Z4995,Z1181,Z1181⟩,⟨Z2338,(R Z5968 u68 68),Z2338,Z2338⟩,⟨Z3214,(R (R Z6804 u68 68) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4310 u86 86),(R Z7591 u98 98),(R (R Z508 u78 78) u90 90)⟩,⟨Z1392,(R (R Z5188 u48 48) u78 78),Z1392,Z1392⟩,⟨(R u49 Z2542 49),Z6155,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,Z6938,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z735 15),(R Z4733 u78 78),Z7839,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5351 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,(R Z6411 u98 98),Z2806,Z2806⟩,⟨Z3575,Z7066,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R Z7224 u116 116),(R u1 Z42 1)⟩,⟨Z998,Z4891,Z998,Z998⟩,⟨(R u108 Z2166 108),Z5705,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3063 127),(R (R Z6721 u68 68) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4140 u78 78),(R Z7452 u98 98),(R u79 Z328 79)⟩,⟨Z1198,Z5039,Z1198,Z1198⟩,⟨(R u38 Z2366 38),(R Z6021 u68 68),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3238 63),(R (R Z6847 u68 68) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4498 u48 48),(R (R Z7646 u28 28) u98 98),(R u79 Z555 79)⟩,⟨Z1445,Z5210,Z1445,Z1445⟩,⟨(R u49 Z2596 49),(R Z6200 u99 99),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3445,(R Z6961 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z755 79),(R Z4756 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1920 u102 102),(R Z5392 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2870,(R Z6480 u28 28),Z2870,Z2870⟩,⟨Z3620,(R Z7091 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z146,Z3882,(R Z7264 u99 99),Z146⟩,⟨(R Z1072 u86 86),(R (R Z4917 u48 48) u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2241 u99 99),(R Z5824 u48 48),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u108 Z3116 108),(R Z6746 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z378 u40 40),Z4226,(R (R (R Z7503 u28 28) u88 88) u99 99),(R Z378 u40 40)⟩,⟨Z1274,(R (R Z5069 u48 48) u78 78),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6056 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6888,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4634 u48 48),(R (R Z7735 u98 98) u99 99),(R u108 Z604 108)⟩,⟨Z1491,Z5289,Z1491,Z1491⟩,⟨(R u49 Z2705 49),(R Z6260 u99 99),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3496,(R Z6999 u98 98),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4781,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5411 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2929 49),(R Z6563 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3680,(R Z7116 u28 28),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4008,(R (R Z7317 u88 88) u116 116),(R u1 Z213 1)⟩,⟨(R Z1102 u30 30),(R Z4949 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5860,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3165 127),(R (R Z6769 u68 68) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4285 u86 86),(R Z7542 u88 88),(R u65 Z450 65)⟩,⟨(R Z1362 u28 28),(R (R Z5098 u48 48) u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2525 113),Z6099,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z6913,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4688,(R Z7768 u98 98),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5312,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u38 Z2756 38),Z6348,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3538,Z7037,Z3538,Z3538⟩⟩,⟨⟨(R Z914 u90 90),Z4801,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2083,Z5457,Z2083,Z2083⟩,⟨(R u26 Z2978 26),Z6615,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3735,Z7162,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7202 u88 88),(R u65 Z29 65)⟩,⟨Z971,Z4853,Z971,Z971⟩,⟨Z2141,Z5507,Z2141,Z2141⟩,⟨(R u63 Z3023 63),(R Z6704 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4095,(R Z7407 u88 88),(R (R Z295 u78 78) u102 102)⟩,⟨Z1186,Z5006,Z1186,Z1186⟩,⟨Z2342,(R (R Z5984 u28 28) u68 68),Z2342,Z2342⟩,⟨(R u94 Z3218 94),(R (R Z6815 u68 68) u116 116),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z512,(R Z4354 u48 48),(R Z7601 u99 99),Z512⟩,⟨Z1427,(R Z5195 u86 86),Z1427,Z1427⟩,⟨(R u49 Z2546 49),Z6163,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,Z6945,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),Z4738,(R Z7852 u116 116),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R Z5360 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2834 127),Z6436,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3589,(R Z7070 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R (R Z7235 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z4896,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2174 108),Z5735,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3082,(R Z6729 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z340 79),(R Z4158 u78 78),(R Z7486 u116 116),(R u79 Z340 79)⟩,⟨Z1202,Z5044,Z1202,Z1202⟩,⟨Z2377,(R Z6028 u68 68),Z2377,Z2377⟩,⟨(R u63 Z3244 63),(R Z6870 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z565,Z4522,(R (R Z7651 u28 28) u98 98),Z565⟩,⟨Z1465,Z5219,Z1465,Z1465⟩,⟨(R u113 Z2633 113),Z6219,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,(R (R Z6972 u28 28) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z760 15),(R Z4763 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1930 38),(R Z5396 u86 86),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2880 u40 40),(R Z6488 u28 28),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3637,(R Z7097 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3976,Z7279,(R Z163 u36 36)⟩,⟨Z1079,Z4930,Z1079,Z1079⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5840,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3127 63),(R (R Z6750 u68 68) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,(R Z4238 u48 48),(R (R Z7510 u28 28) u88 88),Z406⟩,⟨(R Z1285 u90 90),(R (R Z5073 u78 78) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6068 u99 99),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z6895,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,Z4646,(R Z7744 u98 98),Z618⟩,⟨(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),Z5296,(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94)⟩,⟨(R u49 Z2718 49),(R Z6284 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3506,Z7012,Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4786 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2013 104),(R Z5415 u86 86),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2943 113),(R Z6571 u99 99),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3686,(R Z7131 u98 98),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4030,(R (R Z7340 u28 28) u116 116),(R u65 Z227 65)⟩,⟨Z1151,Z4954,Z1151,Z1151⟩,⟨Z2313,Z5867,Z2313,Z2313⟩,⟨Z3194,(R (R Z6779 u68 68) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u26 Z462 26),(R Z4292 u86 86),(R Z7553 u88 88),(R u26 Z462 26)⟩,⟨Z1369,(R Z5124 u78 78),Z1369,Z1369⟩,⟨(R u113 Z2529 113),(R Z6115 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),(R Z6918 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4700,(R Z7793 u99 99),(R Z692 u30 30)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5321 u86 86),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2768,(R (R Z6364 u88 88) u98 98),Z2768,Z2768⟩,⟨Z3546,(R Z7044 u99 99),Z3546,Z3546⟩⟩,⟨⟨Z935,(R Z4809 u48 48),Z935,Z935⟩,⟨Z2099,(R Z5484 u48 48),Z2099,Z2099⟩,⟨Z2986,Z6623,Z2986,Z2986⟩,⟨Z3756,(R Z7170 u116 116),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R Z7178 u98 98),(R u1 Z18 1)⟩,⟨Z950,Z4831,Z950,Z950⟩,⟨Z2109,Z5493,Z2109,Z2109⟩,⟨Z3003,Z6660,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z239 65),Z4040,(R (R Z7359 u98 98) u116 116),(R u65 Z239 65)⟩,⟨Z1168,(R Z4962 u48 48),Z1168,Z1168⟩,⟨Z2319,(R Z5918 u99 99),Z2319,Z2319⟩,⟨(R Z3203 u30 30),(R Z6791 u68 68),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4300 u48 48) u86 86),(R Z7563 u88 88),(R u26 Z475 26)⟩,⟨Z1377,(R Z5146 u78 78),Z1377,Z1377⟩,⟨(R u113 Z2534 113),(R Z6132 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R Z6929 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z697 u30 30),(R Z4716 u48 48),Z7813,(R Z697 u30 30)⟩,⟨(R Z1657 u88 88),(R Z5341 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2790,(R Z6380 u88 88),Z2790,Z2790⟩,⟨Z3563,Z7051,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7211 u88 88),Z35⟩,⟨Z980,Z4858,Z980,Z980⟩,⟨Z2146,Z5640,Z2146,Z2146⟩,⟨(R u127 Z3049 127),(R Z6713 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,(R Z4108 u48 48),Z7422,Z300⟩,⟨Z1191,Z5029,Z1191,Z1191⟩,⟨Z2348,(R Z6000 u68 68),Z2348,Z2348⟩,⟨(R u94 Z3223 94),(R (R Z6827 u28 28) u68 68),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z529 15),Z4444,(R Z7627 u116 116),(R u15 Z529 15)⟩,⟨Z1438,(R Z5202 u86 86),Z1438,Z1438⟩,⟨(R u49 Z2551 49),(R Z6180 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,(R Z6951 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),Z4748,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1874 38),(R Z5368 u86 86),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2847 127),(R (R Z6455 u28 28) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3613,Z7081,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R Z7251 u98 98),(R u1 Z89 1)⟩,⟨Z1045,Z4902,Z1045,Z1045⟩,⟨Z2189,(R Z5747 u48 48),Z2189,Z2189⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z6734 u68 68) u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z356,(R (R Z4176 u48 48) u78 78),(R (R Z7492 u88 88) u99 99),Z356⟩,⟨Z1208,(R Z5053 u48 48),Z1208,Z1208⟩,⟨(R Z2397 u78 78),Z6040,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u127 Z3251 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4540 u48 48),(R Z7676 u28 28),(R (R Z589 u28 28) u44 44)⟩,⟨(R u94 Z1478 94),(R Z5254 u48 48),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2658,Z6231,Z2658,Z2658⟩,⟨Z3463,(R (R Z6979 u28 28) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z789 79),(R Z4768 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1941 38),(R Z5401 u86 86),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2885 u40 40),(R Z6540 u98 98),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3645,Z7106,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,(R Z3985 u86 86),(R Z7290 u116 116),Z194⟩,⟨Z1088,(R Z4939 u86 86),Z1088,Z1088⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5847 u48 48),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3151 127),(R Z6760 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4264 u86 86),(R (R Z7527 u88 88) u98 98),(R u65 Z434 65)⟩,⟨(R u26 Z1298 26),(R (R Z5085 u78 78) u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2509 49),Z6087,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z6902,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4663,(R (R Z7756 u98 98) u116 116),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5304,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),(R Z6311 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,Z7026,Z3524,Z3524⟩⟩,⟨⟨(R u26 Z881 26),(R Z4793 u86 86),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u104 Z2064 104),(R Z5439 u48 48),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2955 113),(R Z6588 u99 99),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3703,(R Z7144 u99 99),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R Z7190 u28 28),(R u65 Z22 65)⟩,⟨Z960,Z4836,Z960,Z960⟩,⟨Z2125,(R Z5499 u48 48),Z2125,Z2125⟩,⟨(R Z3013 u90 90),Z6672,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u38 Z256 38),Z4056,(R Z7395 u116 116),(R u38 Z256 38)⟩,⟨(R Z1177 u88 88),Z4984,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2328,(R Z5960 u68 68),Z2328,Z2328⟩,⟨Z3211,(R (R Z6798 u68 68) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z500,(R Z4304 u86 86),(R Z7576 u28 28),Z500⟩,⟨Z1388,(R (R Z5179 u48 48) u78 78),Z1388,Z1388⟩,⟨(R u113 Z2538 113),Z6140,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z6933,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z730 15),Z4724,Z7817,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5348 u48 48) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6399 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3570,(R Z7058 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R Z7217 u98 98),(R u1 Z39 1)⟩,⟨Z989,Z4887,Z989,Z989⟩,⟨Z2156,Z5690,Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R (R Z6717 u68 68) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4122 u78 78),(R Z7449 u98 98),(R u15 Z315 15)⟩,⟨Z1195,Z5036,Z1195,Z1195⟩,⟨(R u38 Z2357 38),(R Z6016 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3234 63),(R (R Z6844 u68 68) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4472,Z7632,(R u79 Z544 79)⟩,⟨(R Z1442 u90 90),(R Z5206 u86 86),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6195 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3434,(R Z6957 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4752 u78 78) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R Z5372 u86 86),Z1897,Z1897⟩,⟨Z2855,(R Z6464 u28 28),Z2855,Z2855⟩,⟨Z3617,(R (R Z7086 u88 88) u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R Z7256 u98 98),(R u1 Z104 1)⟩,⟨Z1064,(R Z4906 u78 78),Z1064,Z1064⟩,⟨(R u108 Z2218 108),Z5751,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3109 108),(R Z6742 u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z370,(R Z4190 u86 86),(R Z7499 u88 88),Z370⟩,⟨(R u26 Z1245 26),(R Z5058 u78 78),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2401,Z6051,Z2401,Z2401⟩,⟨(R u127 Z3255 127),Z6885,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4552,(R (R Z7685 u28 28) u116 116),(R u108 Z595 108)⟩,⟨(R u94 Z1482 94),Z5265,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2672 u36 36),(R Z6248 u28 28),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3489,(R Z6995 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z794 79),Z4778,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z5408 u48 48) u86 86),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2912,(R Z6556 u98 98),Z2912,Z2912⟩,⟨Z3665,(R Z7112 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3992,(R (R Z7310 u88 88) u98 98),(R u1 Z206 1)⟩,⟨(R Z1098 u30 30),(R Z4946 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5851,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3162 127),(R (R Z6765 u68 68) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4272 u86 86),(R (R Z7533 u88 88) u99 99),(R u65 Z446 65)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5090 u78 78),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u49 Z2516 49),Z6093,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3292 127),(R Z6907 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4676,(R Z7765 u98 98),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5309 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),Z6336,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3531,(R Z7034 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4797 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5450 u48 48),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2965,(R Z6599 u99 99),Z2965,Z2965⟩,⟨Z3722,Z7151,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R Z7199 u116 116),(R u65 Z26 65)⟩,⟨Z967,Z4847,Z967,Z967⟩,⟨Z2134,(R Z5504 u48 48),Z2134,Z2134⟩,⟨(R Z3017 u90 90),Z6696,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u38 Z266 38),Z4080,(R (R Z7399 u28 28) u88 88),(R u38 Z266 38)⟩,⟨Z1183,(R Z4998 u48 48),Z1183,Z1183⟩,⟨Z2339,(R (R Z5976 u68 68) u88 88),Z2339,Z2339⟩,⟨Z3215,(R (R Z6805 u68 68) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R Z509 u90 90),(R Z4312 u86 86),(R (R Z7594 u98 98) u116 116),(R Z509 u90 90)⟩,⟨Z1393,(R (R Z5189 u48 48) u78 78),Z1393,Z1393⟩,⟨(R u49 Z2543 49),Z6156,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z6942,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z737 15),Z4734,(R Z7841 u116 116),(R u15 Z737 15)⟩,⟨(R Z1736 u36 36),(R Z5352 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2814 63),(R Z6412 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3577,Z7067,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z7225,(R u1 Z43 1)⟩,⟨(R (R Z1017 u68 68) u88 88),Z4893,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2168,(R Z5728 u48 48),Z2168,Z2168⟩,⟨Z3068,(R Z6723 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z331 79),(R Z4142 u78 78),Z7466,(R u79 Z331 79)⟩,⟨Z1199,Z5040,Z1199,Z1199⟩,⟨Z2367,(R Z6023 u68 68),Z2367,Z2367⟩,⟨(R u63 Z3239 63),(R Z6859 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4500 u48 48),(R (R Z7648 u28 28) u98 98),(R u79 Z556 79)⟩,⟨(R Z1446 u90 90),Z5211,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u49 Z2597 49),Z6204,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,(R Z6968 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z757 79),(R Z4757 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1922 u102 102),(R (R Z5393 u48 48) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2872,(R (R Z6483 u28 28) u116 116),Z2872,Z2872⟩,⟨Z3632,(R (R Z7092 u88 88) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z149,Z3883,Z7268,Z149⟩,⟨(R Z1074 u86 86),(R Z4918 u78 78),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2269 108),(R Z5832 u48 48),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3119 u116 116),(R Z6747 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u104 Z383 104),Z4228,(R (R Z7504 u28 28) u88 88),(R u104 Z383 104)⟩,⟨Z1280,(R Z5070 u78 78),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6063 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6889 u28 28),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4636 u48 48),(R (R Z7737 u98 98) u99 99),(R u108 Z607 108)⟩,⟨Z1493,Z5290,Z1493,Z1493⟩,⟨(R u49 Z2706 49),Z6264,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,(R Z7000 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4782,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),(R (R Z5412 u48 48) u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2930 49),(R Z6564 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3682,(R Z7117 u28 28),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4018,(R Z7318 u88 88),(R u65 Z221 65)⟩,⟨Z1129,(R Z4950 u86 86),Z1129,Z1129⟩,⟨(R u108 Z2291 108),(R Z5863 u48 48),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3166 127),(R (R Z6776 u68 68) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4286 u86 86),(R (R Z7543 u88 88) u116 116),(R u65 Z452 65)⟩,⟨(R Z1363 u28 28),(R Z5099 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2526 113),Z6100,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R Z6914 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4692,(R (R Z7773 u99 99) u116 116),(R u79 Z660 79)⟩,⟨Z1606,(R Z5314 u86 86),Z1606,Z1606⟩,⟨Z2757,(R Z6352 u88 88),Z2757,Z2757⟩,⟨Z3540,Z7038,Z3540,Z3540⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4802,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2084,(R Z5460 u48 48),Z2084,Z2084⟩,⟨(R u26 Z2980 26),Z6616,(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3737,(R Z7167 u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3826,(R (R Z7203 u28 28) u88 88),(R u65 Z30 65)⟩,⟨Z973,Z4854,Z973,Z973⟩,⟨Z2142,Z5508,Z2142,Z2142⟩,⟨(R u63 Z3024 63),(R Z6707 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4096,(R (R Z7408 u88 88) u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1187,Z5007,Z1187,Z1187⟩,⟨Z2343,(R (R Z5991 u68 68) u98 98),Z2343,Z2343⟩,⟨(R u94 Z3219 94),(R Z6816 u68 68),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4356 u48 48),(R Z7604 u99 99),(R u15 Z513 15)⟩,⟨Z1428,(R Z5196 u86 86),Z1428,Z1428⟩,⟨(R u49 Z2547 49),Z6164,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,(R Z6946 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z743 79),Z4739,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R Z5361 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6440 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3591,(R Z7072 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R Z7236 u28 28),(R u65 Z67 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z4898 u48 48),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2175 108),(R Z5739 u48 48),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3093 u28 28),(R Z6730 u68 68),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4160 u78 78),(R Z7487 u116 116),(R u79 Z343 79)⟩,⟨Z1203,(R Z5047 u48 48),Z1203,Z1203⟩,⟨Z2380,Z6031,Z2380,Z2380⟩,⟨(R u63 Z3247 63),(R Z6873 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z567,Z4524,(R (R Z7658 u28 28) u99 99),Z567⟩,⟨Z1466,Z5220,Z1466,Z1466⟩,⟨(R u113 Z2635 113),Z6220,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R (R Z6973 u28 28) u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4764 u48 48) u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1931 38),(R Z5397 u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2881,(R Z6492 u28 28),Z2881,Z2881⟩,⟨Z3639,(R Z7098 u99 99),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3978 u78 78),Z7282,(R Z164 u36 36)⟩,⟨Z1080,(R Z4933 u48 48),Z1080,Z1080⟩,⟨(R u108 Z2274 108),Z5841,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3128 63),(R Z6751 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4240 u48 48),(R (R Z7511 u28 28) u88 88),(R u1 Z411 1)⟩,⟨(R Z1286 u90 90),(R (R Z5077 u78 78) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6071,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3264,Z6897,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z619 15),Z4652,(R (R Z7745 u98 98) u116 116),(R u15 Z619 15)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5297,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u49 Z2719 49),Z6288,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,(R Z7013 u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4787 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2029 u99 99),(R Z5416 u86 86),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u113 Z2946 113),(R Z6572 u99 99),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3688,(R Z7133 u98 98),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4032,(R Z7341 u28 28),(R u65 Z232 65)⟩,⟨Z1153,Z4955,Z1153,Z1153⟩,⟨Z2314,(R Z5869 u48 48),Z2314,Z2314⟩,⟨(R Z3199 u30 30),(R (R Z6784 u68 68) u99 99),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4296 u86 86),(R Z7555 u88 88),(R u26 Z471 26)⟩,⟨Z1370,(R (R Z5134 u48 48) u78 78),Z1370,Z1370⟩,⟨(R u113 Z2530 113),(R Z6116 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),Z6919,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z693,Z4704,(R Z7796 u99 99),Z693⟩,⟨(R Z1630 u30 30),(R (R Z5323 u48 48) u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u38 Z2769 38),(R (R Z6368 u88 88) u99 99),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3547,Z7045,Z3547,Z3547⟩⟩,⟨⟨Z940,Z4810,Z940,Z940⟩,⟨Z2104,Z5486,Z2104,Z2104⟩,⟨Z2992,Z6624,Z2992,Z2992⟩,⟨Z3763,(R Z7171 u116 116),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39686 ok39686)
