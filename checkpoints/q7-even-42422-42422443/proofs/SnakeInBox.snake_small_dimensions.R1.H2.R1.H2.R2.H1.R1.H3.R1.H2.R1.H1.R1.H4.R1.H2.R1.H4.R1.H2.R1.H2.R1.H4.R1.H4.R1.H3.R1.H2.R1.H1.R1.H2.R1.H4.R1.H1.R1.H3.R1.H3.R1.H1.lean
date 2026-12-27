import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s34696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050817) (lf 846751504521461768) (lf 57349)) (node (lf 1826971) (lf 7084252365015470014480) (lf 101162049732664) (lf 1826971)) (node (lf 4094124061) (lf 8043744282121173909550) (lf 4094124061) (lf 4094124061)) (node (lf 105181121531399715726917660) (lf 1062972117538930708) (lf 105181121531399715726917660) (lf 105181121531399715726917660))) (node (node (lf 9740061023700435124228) (lf 3326265) (lf 8707754992490189996044) (lf 9740061023700435124228)) (node (lf 31338833174565) (lf 9150566924451595370512) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893165191) (lf 954876376337989708) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 1062972118746890278) (lf 7047258149) (lf 7047258149))) (node (node (lf 82209907356971112272592904) (lf 3228003) (lf 8117333094534983532580) (lf 82209907356971112272592904)) (node (lf 7449468967) (lf 927825093638864920) (lf 7449468967) (lf 7449468967)) (node (lf 1071978770998018190) (lf 9150593984532266614870) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 1004410481660166204) (lf 16040943823) (lf 16040943823))) (node (node (lf 3825410069) (lf 783718705078321192) (lf 8707745999584586399782) (lf 3825410069)) (node (lf 103366442385556) (lf 8264961092519480180776) (lf 103366442385556) (lf 103366442385556)) (node (lf 121510330671253) (lf 860280996711710732) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615707) (lf 122609103437898) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1204359) (lf 3260681) (lf 7305649320498383061004) (lf 1204359)) (node (lf 6509830161) (lf 7084333429808762830864) (lf 909830485801779260) (lf 6509830161)) (node (lf 16980091037) (lf 100063074943030) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 882795693293994020) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3342661) (lf 7231862348601457147924) (lf 1138699)) (node (lf 7046897705) (lf 9297861658262689251352) (lf 7046897705) (lf 7046897705)) (node (lf 58829979639883) (lf 1117010363385823308) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911015) (lf 945860936517435434) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3277173) (lf 7453331372673524531236) (lf 10134659219)) (node (lf 7583686697) (lf 1116976278525575192) (lf 7583686697) (lf 7583686697)) (node (lf 12396716473473078755344) (lf 122606552866852) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8255332403) (lf 891820484734795844) (lf 8255332403) (lf 8255332403))) (node (node (lf 3959660571) (lf 107214598438966) (lf 1062940779310055462) (lf 3959660571)) (node (lf 1515577) (lf 927833887450169384) (lf 1515577) (lf 1515577)) (node (lf 5839167513) (lf 1004411577950584844) (lf 5839167513) (lf 5839167513)) (node (lf 68727329366109) (lf 115456506323026) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483200005) (lf 3440925) (lf 7231889365801174908940) (lf 2483200005)) (node (lf 1351843) (lf 7822284257551779889168) (lf 107759119499332) (lf 1351843)) (node (lf 869299194305118368) (lf 1008908578629353530) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709958095008) (lf 90166933315620) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 42333143965709) (lf 3244369) (lf 6936777493816350752788) (lf 42333143965709)) (node (lf 102816082649227) (lf 7600842268271616311320) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132727140427) (lf 9150539936938691559502) (lf 51132727140427) (lf 51132727140427)) (node (lf 7181262891) (lf 909824987639660594) (lf 7181262891) (lf 7181262891))) (node (node (lf 10182981046451145187332) (lf 3473791) (lf 1062939679261327396) (lf 10182981046451145187332)) (node (lf 32439284424723) (lf 864776895462899740) (lf 32439284424723) (lf 32439284424723)) (node (lf 133604958691475) (lf 860285394489851912) (lf 133604958691475) (lf 133604958691475)) (node (lf 2023543) (lf 107764958265412) (lf 2023543) (lf 2023543))) (node (node (lf 85835946946058649289785356) (lf 981897979403911246) (lf 882798993238163498) (lf 85835946946058649289785356)) (node (lf 16711622839) (lf 963862686750916648) (lf 16711622839) (lf 16711622839)) (node (lf 51133398212635) (lf 76973599350796) (lf 51133398212635) (lf 51133398212635)) (node (lf 1139548160517701820) (lf 14966227048) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 8707691942095406694412) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 8265069165716397735952) (lf 115456506396754) (lf 88859811120685952419553314)) (node (lf 11953940561512599404548) (lf 8265096213702441074752) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876131) (lf 1004403883113906214) (lf 1876131) (lf 1876131))) (node (node (lf 9731956871) (lf 3391835) (lf 1062930883705405460) (lf 9731956871)) (node (lf 4093992973) (lf 8043645190834743672856) (lf 4093992973) (lf 4093992973)) (node (lf 51132458639373) (lf 8265105231896812109908) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930637) (lf 1004411580903374904) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3691192343) (lf 79172353679376) (lf 801732000116785190) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 954848890426392604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158341) (lf 74773770788872) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147449) (lf 1062958370959122502) (lf 8121147449) (lf 8121147449))) (node (node (lf 6936696433977169445004) (lf 1117015860944044099) (lf 1062947375842918450) (lf 6936696433977169445004)) (node (lf 33539064487979) (lf 837765195719196718) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294605) (lf 1004410478975811604) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023647) (lf 6936714436824497684488) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 548869) (lf 1157563659344150720) (lf 6272559594774731063308) (lf 548869)) (node (lf 1564815) (lf 9150287701274697891856) (lf 990893080071340088) (lf 1564815)) (node (lf 8389140541) (lf 9150566940944269787182) (lf 8389140541) (lf 8389140541)) (node (lf 139103053766869) (lf 860278799299035172) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 92918464454791) (lf 3522875) (lf 990868890010124300) (lf 92918464454791)) (node (lf 2751782921) (lf 1116971880479064080) (lf 2751782921) (lf 2751782921)) (node (lf 8486466157489704943750) (lf 113257214492748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 860285396771553322) (lf 7852564549) (lf 7852564549))) (node (node (lf 720655664502898824) (lf 3211625) (lf 7231925407792333471780) (lf 720655664502898824)) (node (lf 131403384938639) (lf 954846691403137048) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523155985) (lf 9298276023513268551766) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040714415) (lf 945860937725395004) (lf 16040714415) (lf 16040714415))) (node (node (lf 84122774184073) (lf 92369916395560) (lf 8707773021182350671910) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 8264979106917989695528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 801717705861644300) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599019) (lf 14966128720) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335435) (lf 3457297) (lf 738667311682322444) (lf 1335435)) (node (lf 12953329821) (lf 783705507516235792) (lf 1062952873400860732) (lf 12953329821)) (node (lf 516155) (lf 9150566945342316298294) (lf 516155) (lf 516155)) (node (lf 778319) (lf 1004411579561197604) (lf 778319) (lf 778319))) (node (node (lf 5033517067) (lf 3260743) (lf 738671710534139924) (lf 5033517067)) (node (lf 92919941079177) (lf 7084306412609045069848) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 1117012562409111628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720617126) (lf 122606955855914) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12013723795) (lf 3449251) (lf 8707709969688055742500) (lf 12013723795)) (node (lf 532521) (lf 8264898035527627112476) (lf 532521) (lf 532521)) (node (lf 63228026216531) (lf 860264503768612872) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 107764957970500) (lf 16309182643) (lf 16309182643))) (node (node (lf 12550643867) (lf 102265521045562) (lf 7231952432688632627242) (lf 12550643867)) (node (lf 31339772715033) (lf 1116985074618302504) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120967253) (lf 945860934504169484) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658419772) (lf 1062970471157170268) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 8707628891700623392780) (lf 10000343173)) (node (lf 1351717) (lf 864770300809052176) (lf 1062957271984472132) (lf 1351717)) (node (lf 1153027620231119008) (lf 927847081589702720) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 843877) (lf 1062939679261188132) (lf 843877) (lf 843877))) (node (node (lf 86321394720907) (lf 3162451) (lf 828743703081713684) (lf 86321394720907)) (node (lf 837765199679471754) (lf 9150368770466037219352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551710789) (lf 9150548944137946316878) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 105015306682418) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537312403) (lf 878285499884830736) (lf 945846089486581796) (lf 10537312403)) (node (lf 11289668611578869858322) (lf 954848888547278876) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8929206034056162730178) (lf 846751503112175624) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130791) (lf 1004413780866187334) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663780156267462668) (lf 113260637323342) (lf 1062942977796210730) (lf 85837127663780156267462668)) (node (lf 136901614297257) (lf 1008898683024703528) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733373595) (lf 1004392886789505044) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007711) (lf 5460866824533992112136) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9597689991) (lf 3195187) (lf 7453331359479384997900) (lf 9597689991)) (node (lf 96218610196615) (lf 7896161305839299887120) (lf 96218610196615) (lf 96218610196615)) (node (lf 14295801989) (lf 8043744292016778559552) (lf 14295801989) (lf 14295801989)) (node (lf 1892515) (lf 882796792805621798) (lf 1892515) (lf 1892515))) (node (node (lf 13892706443) (lf 3244381) (lf 7231871364596804927524) (lf 13892706443)) (node (lf 303117) (lf 9298023787849274884120) (lf 303117) (lf 303117)) (node (lf 100344827939109294114897932) (lf 8265123246295321624660) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501005) (lf 1004418177973239864) (lf 8389501005) (lf 8389501005))) (node (node (lf 12282175639) (lf 1116999919636250640) (lf 828753596270444582) (lf 12282175639)) (node (lf 12685041829) (lf 9150566931048665137180) (lf 12685041829) (lf 12685041829)) (node (lf 7852499029) (lf 1062972116733624328) (lf 7852499029) (lf 7852499029)) (node (lf 66528306077753) (lf 122608835002438) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270363) (lf 6420151563962208682000) (lf 846777891995222072) (lf 270363)) (node (lf 103916399648939) (lf 8265006131814288850990) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 909808494965243924) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445859000902036996286) (lf 6936723444023752441864) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 8707529812508821061644) (lf 286739)) (node (lf 2214830105) (lf 7084306408210998558736) (lf 1062950674914705464) (lf 2214830105)) (node (lf 106115557187741) (lf 9298276001523035996206) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890928797) (lf 860285396368900132) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 9731907717) (lf 3440961) (lf 8707809035685718540300) (lf 9731907717)) (node (lf 57727112241161) (lf 6420169582758764707864) (lf 57727112241161) (lf 57727112241161)) (node (lf 13289160840) (lf 981901273039798348) (lf 13289160840) (lf 13289160840)) (node (lf 15906676901) (lf 882810541734133802) (lf 15906676901) (lf 15906676901))) (node (node (lf 87970662154376) (lf 3342697) (lf 7305739405685070168100) (lf 87970662154376)) (node (lf 1071961176664227982) (lf 963853890657894424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192781) (lf 1117012562409291866) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194641) (lf 122608163815484) (lf 7584194641) (lf 7584194641))) (node (node (lf 101715631349897) (lf 864786796906020910) (lf 945847188192903206) (lf 101715631349897)) (node (lf 101717107859607) (lf 7600923341861002149928) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 860290892316508172) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 1004423677276291154) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3277077) (lf 6789149493632830849036) (lf 1089541)) (node (lf 15100813465) (lf 819734304535265296) (lf 8707854098070271393852) (lf 15100813465)) (node (lf 1564855) (lf 7822284280641524072506) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 105014366961700) (lf 1827023) (lf 1827023))) (node (node (lf 13624254603) (lf 3244363) (lf 747678907372978196) (lf 13624254603)) (node (lf 101166412513444) (lf 7895963151853741735960) (lf 101166412513444) (lf 101166412513444)) (node (lf 120410416439435) (lf 1135030259721961548) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282160193960349040680) (lf 122606955954218) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14161436819) (lf 3391869) (lf 8117450188125295378468) (lf 14161436819)) (node (lf 925761) (lf 783712104586002460) (lf 925761) (lf 925761)) (node (lf 102158438002440724053245970) (lf 1004384089891045384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415253) (lf 990899676537126980) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12550627467) (lf 105564055928896) (lf 7231970447087142141994) (lf 12550627467)) (node (lf 66524816023593) (lf 927833889731887144) (lf 66524816023593) (lf 66524816023593)) (node (lf 1549304248956272724) (lf 1004423672578670604) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139105067180221) (lf 122610311397468) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 8707664920497642422284) (lf 11074117765)) (node (lf 11342749829) (lf 954842291477512208) (lf 111058459885642) (lf 11342749829)) (node (lf 680003) (lf 1116998268757835840) (lf 680003) (lf 680003)) (node (lf 843843) (lf 105014367256612) (lf 843843) (lf 843843))) (node (node (lf 79174300680324) (lf 3293523) (lf 846758101591228436) (lf 79174300680324)) (node (lf 8633913991695749628042) (lf 9150404799263056248856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551710733) (lf 9150566958536455831630) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 1062972119552196658) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537345173) (lf 837759150552727568) (lf 90167738957860) (lf 10537345173)) (node (lf 92487031319406406267060242) (lf 85769423781916) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8929206034056095482002) (lf 1004411577682149384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 1004418178912763974) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386186381) (lf 117658683834454) (lf 93466273841194) (lf 103914386186381)) (node (lf 12416524441) (lf 1134999473396514856) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 1004396185324437524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 6936606350433440595976) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 846753702739410956) (lf 11208351879)) (node (lf 100617059360903) (lf 9150539902853831098384) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630687948871) (lf 981890279399964736) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990851) (lf 105014501179430) (lf 1990851) (lf 1990851))) (node (node (lf 7600842263877932630150) (lf 3408225) (lf 747687705076613156) (lf 7600842263877932630150)) (node (lf 892941) (lf 981868287690899480) (lf 892941) (lf 892941)) (node (lf 44535523139599) (lf 1008922872280514644) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906717924) (lf 1062954527768805432) (lf 15906717924) (lf 15906717924))) (node (node (lf 12282159239) (lf 783715955561054232) (lf 7231970444888118886438) (lf 12282159239)) (node (lf 12685090965) (lf 7084333443002902364200) (lf 12685090965) (lf 12685090965)) (node (lf 7852433429) (lf 860268902083624972) (lf 7852433429) (lf 7852433429)) (node (lf 17181909238) (lf 1004423676739420234) (lf 17181909238) (lf 17181909238))) (node (node (lf 1319067) (lf 684626313297985552) (lf 882806689014251576) (lf 1319067)) (node (lf 7010609527555859234970) (lf 95665028431918) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 945837291984273428) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067521) (lf 8707628889501600137224) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 6567779557548658819084) (lf 1204357)) (node (lf 2214797329) (lf 756683909751963664) (lf 882808888037507132) (lf 2214797329)) (node (lf 139100906021021) (lf 7600923349557583544374) (lf 139100906021021) (lf 139100906021021)) (node (lf 1008927827197329564) (lf 860290893927120932) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 10268844169) (lf 3195205) (lf 76973599424524) (lf 10268844169)) (node (lf 31338833158153) (lf 8043483061248158040088) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 1135023662652096588) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1004411579963850794) (lf 7047274567) (lf 7047274567))) (node (node (lf 3422740499) (lf 3457393) (lf 8707691955289546227748) (lf 3422740499)) (node (lf 385041) (lf 9150566928849641881624) (lf 385041) (lf 385041)) (node (lf 12396716473473078771788) (lf 1135030259722092640) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1990771) (lf 1062972120223285308) (lf 1990771) (lf 1990771))) (node (node (lf 828746454143238280) (lf 95668451278894) (lf 8707854085975643488294) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 8265006128515753967656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 882782499154460684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 1062964973599031378) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 8707610877302113878028) (lf 4630585349)) (node (lf 303139) (lf 837748703044780048) (lf 909834882237677636) (lf 303139)) (node (lf 96718788228421268288241696) (lf 9298023806540972556346) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510223393) (lf 1004418176631062564) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624369291) (lf 3457359) (lf 6936741465019331723284) (lf 13624369291)) (node (lf 1400875) (lf 9297915701458217795608) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 7896161339924160348238) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 1004410480989077554) (lf 1925227) (lf 1925227))) (node (node (lf 83418980732527781374738436) (lf 3359103) (lf 8707755005684329529380) (lf 83418980732527781374738436)) (node (lf 7583637521) (lf 8264979100320919928860) (lf 7583637521) (lf 7583637521)) (node (lf 133605092925651) (lf 860278797419986952) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681444) (lf 122608700686404) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 33537050976269) (lf 117658683621452) (lf 846770195413827626) (lf 33537050976269)) (node (lf 11511308769138242289688) (lf 954855487496159272) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1549304248956256280) (lf 1062954524816015372) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1153060609606910172) (lf 129757338239080) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 7453313345080875483148) (lf 13221798021)) (node (lf 1368103) (lf 1116971880478769168) (lf 129749620686928) (lf 1368103)) (node (lf 1728707) (lf 927847083871420480) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1004396186532397094) (lf 1892581) (lf 1892581))) (node (node (lf 1140973575) (lf 3227993) (lf 1062930883168305172) (lf 1140973575)) (node (lf 892971) (lf 864774696439644184) (lf 892971) (lf 892971)) (node (lf 59929625501773) (lf 1117005965339525198) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129722712141) (lf 882810542673657912) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14295441557) (lf 954852740864573456) (lf 765703203097755686) (lf 14295441557)) (node (lf 12550824083) (lf 8043708243428550230044) (lf 12550824083) (lf 12550824083)) (node (lf 7852433491) (lf 1004418174752014344) (lf 7852433491) (lf 7852433491)) (node (lf 9150697582724241866934) (lf 108864469794886) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386137229) (lf 119857707090010) (lf 846774593460338738) (lf 103914386137229)) (node (lf 136902151184553) (lf 819750797209681966) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555817045) (lf 860290892853379092) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056431) (lf 6936642379230459625480) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13356032135) (lf 3178809) (lf 882782498147827724) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 9150548910053085855760) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736546106338197510) (lf 9298167925027583557696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 105014501376038) (lf 1876069) (lf 1876069))) (node (node (lf 1140957193) (lf 3514795) (lf 6936741473815424745508) (lf 1140957193)) (node (lf 7315365901) (lf 1134990677303197720) (lf 7315365901) (lf 7315365901)) (node (lf 131405532684431) (lf 8265123247394833252438) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 101162855161912) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 1116999920173121560) (lf 846767997195878438) (lf 1253401)) (node (lf 103366442500260) (lf 8264925063722461151272) (lf 103366442500260) (lf 103366442500260)) (node (lf 64327135043605) (lf 738667311078342668) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754200477880) (lf 1062960569982378058) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1826977) (lf 684626315713904656) (lf 909828286778523704) (lf 1826977)) (node (lf 9224227823600260169882) (lf 927837188266770478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556749) (lf 105013293416468) (lf 68725718556749) (lf 68725718556749)) (node (lf 8657969249) (lf 7231970428395444469768) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 90117) (lf 17249018081) (lf 1062924286098735112) (lf 90117)) (node (lf 1237135) (lf 7895909104260166680592) (lf 1062950674377605176) (lf 1237135)) (node (lf 8389107771) (lf 963865985285799982) (lf 8389107771) (lf 8389107771)) (node (lf 123709890978005) (lf 105013293514772) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 9740061028098481635332) (lf 3359035) (lf 909804095912099852) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 1008885488885170192) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 963883575726948428) (lf 15503909063) (lf 15503909063)) (node (lf 7852630117) (lf 105014501474342) (lf 7852630117) (lf 7852630117))) (node (node (lf 79724190736521) (lf 3309923) (lf 765702103586127908) (lf 79724190736521)) (node (lf 96218744414351) (lf 9150512885654113337368) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 9298167937122211463254) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 891817742196850748) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825475609) (lf 864783498371137576) (lf 882796794214907942) (lf 3825475609)) (node (lf 1499191) (lf 819747498674798632) (lf 1499191) (lf 1499191)) (node (lf 120960574963908) (lf 765688908842614796) (lf 120960574963908) (lf 120960574963908)) (node (lf 8389615675) (lf 122609640030288) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335431) (lf 3293449) (lf 7453223273088327909388) (lf 1335431)) (node (lf 6510092321) (lf 783705505100316688) (lf 8707773033276978577468) (lf 6510092321)) (node (lf 1135012671898730652) (lf 954863184077553718) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 794719) (lf 1004410480049553444) (lf 794719) (lf 794719))) (node (node (lf 2885787659) (lf 3162439) (lf 8117306064141126238228) (lf 2885787659)) (node (lf 7046766601) (lf 6420223625954293252120) (lf 7046766601) (lf 7046766601)) (node (lf 50033081278475) (lf 1135024762163740748) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781959) (lf 1004418177033715754) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403094675) (lf 3309941) (lf 846766895268331556) (lf 10403094675)) (node (lf 4362461201) (lf 1134990677303492632) (lf 4362461201) (lf 4362461201)) (node (lf 1728595) (lf 105014367084580) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 1004411581708681284) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107144219) (lf 864793393975787578) (lf 6936777505910978658346) (lf 6107144219)) (node (lf 35737953558569) (lf 963862685006004264) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967255) (lf 909804096918732812) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366077) (lf 122609640308818) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 765688907835981836) (lf 4630683653)) (node (lf 1368227) (lf 7896071233846752313360) (lf 1062957271447371844) (lf 1368227)) (node (lf 1153027620231151800) (lf 9150593969139103825978) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564941984) (lf 105014367158308) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5167521805) (lf 3260753) (lf 828743700665794580) (lf 5167521805)) (node (lf 129205167055019) (lf 7895990173451506008088) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928820162635) (lf 8043744299713359953998) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 122607492530226) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657363) (lf 3506559) (lf 8117513238520078680100) (lf 86321931657363)) (node (lf 63225878470707) (lf 8265006121918684200988) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361377491) (lf 1004400582565707784) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 107759924928580) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127537679366701088780) (lf 1008919577168183374) (lf 909820588586516522) (lf 85837127537679366701088780)) (node (lf 106115288719529) (lf 9150548923247225389096) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357961242) (lf 122604942688268) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060608667254972) (lf 129755190820972) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 828739305035202572) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 927820695592353808) (lf 120954064535644) (lf 88859811084653856798556166)) (node (lf 11953940565910645915652) (lf 954868681635692608) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925351) (lf 860290894061338662) (lf 1925351) (lf 1925351))) (node (node (lf 11745239183) (lf 3440987) (lf 6272640672762163413028) (lf 11745239183)) (node (lf 7315365931) (lf 8265006119719660945432) (lf 7315365931) (lf 7315365931)) (node (lf 59928551661581) (lf 963886876006727764) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389533805) (lf 105015709139000) (lf 8389533805) (lf 8389533805))) (node (node (lf 5838921751) (lf 89619862257680) (lf 8707664934791293583398) (lf 5838921751)) (node (lf 12685090995) (lf 8043744272225569259548) (lf 12685090995) (lf 12685090995)) (node (lf 46734814781461) (lf 122604674154504) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621122665) (lf 1062972120894373958) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 8117288054694580748428) (lf 136352529055856) (lf 97864320352306) (lf 8117288054694580748428)) (node (lf 33539064487963) (lf 864786791067549742) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718605909) (lf 891817739512496148) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 738665111048454152) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 90119) (lf 3162371) (lf 6789068428839538032652) (lf 90119)) (node (lf 1826959) (lf 6420223621556246741008) (lf 8707854095871248138296) (lf 1826959)) (node (lf 68723839311901) (lf 1008901981559586862) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 1004393987374891044) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 9731907719) (lf 3350935) (lf 76972793921548) (lf 9731907719)) (node (lf 7046766631) (lf 1134986279256981520) (lf 7046766631) (lf 7046766631)) (node (lf 13356277897) (lf 1117005965339246668) (lf 13356277897) (lf 13356277897)) (node (lf 7852564517) (lf 860288695306485802) (lf 7852564517) (lf 7852564517))) (node (node (lf 79724123619464) (lf 3228009) (lf 801730900605157412) (lf 79724123619464)) (node (lf 855780147877691534) (lf 9150539907251877609496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192783) (lf 1008926170815397978) (lf 62128917192783) (lf 62128917192783)) (node (lf 1076488969238724782) (lf 1004418178241675324) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 101715094462601) (lf 107213658914856) (lf 91266445082662) (lf 101715094462601)) (node (lf 93696104730989123407757334) (lf 837761897184313384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120960574849172) (lf 1004400582834143244) (lf 120960574849172) (lf 120960574849172)) (node (lf 16980599003) (lf 129757338239056) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597579) (lf 3490065) (lf 8707601870102859120652) (lf 1597579)) (node (lf 15100813469) (lf 9150368766067990708240) (lf 103361878294588) (lf 15100813469)) (node (lf 516151) (lf 1008906379606097974) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 909832139095752740) (lf 1843423) (lf 1843423))) (node (node (lf 9597722763) (lf 3293511) (lf 6789149498030877360148) (lf 9597722763)) (node (lf 101716168335497) (lf 756688305382555672) (lf 101716168335497) (lf 101716168335497)) (node (lf 99740291233316286277107722) (lf 1135026961187029068) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642281) (lf 1062954526829281322) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 3187075) (lf 846766897684250660) (lf 14161207443)) (node (lf 335889) (lf 756690506821730332) (lf 335889) (lf 335889)) (node (lf 50033618214931) (lf 630578720997998600) (lf 50033618214931) (lf 50033618214931)) (node (lf 1126035163082014898) (lf 122608700489796) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14698127515) (lf 105564055633984) (lf 828755796904312874) (lf 14698127515)) (node (lf 66524279136297) (lf 7822347321140702724136) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510256153) (lf 945832893937762316) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672121417788) (lf 1062970465587028060) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 765688910251900940) (lf 11074084997)) (node (lf 2751766533) (lf 9150449830861283524624) (lf 1062960569982255178) (lf 2751766533)) (node (lf 565315) (lf 981890277923455040) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1062954526426628132) (lf 942181) (lf 942181))) (node (node (lf 86321394720901) (lf 3195219) (lf 7231970434992514236436) (lf 86321394720901)) (node (lf 1053944579064422562) (lf 9297942723055982067736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 42336231399437) (lf 9298122896727891165262) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 122607492726834) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670547) (lf 756694357259911184) (lf 990882084955062308) (lf 117108525670547)) (node (lf 11289920815357227327522) (lf 963856087936237596) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8043744303020015894674) (lf 1004406080123928584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 122608834707526) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736230924) (lf 1008922875703066708) (lf 93466273644586) (lf 85837127663781805736230924)) (node (lf 12953526441) (lf 9150593959243499175976) (lf 12953526441) (lf 12953526441)) (node (lf 120410684874907) (lf 860278798225293332) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 6051162634893771505672) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10134560903) (lf 3309875) (lf 846753701128798220) (lf 10134560903)) (node (lf 127005338443943) (lf 8043735258429244735504) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369543813) (lf 963875880890449984) (lf 15369543813) (lf 15369543813)) (node (lf 1990891) (lf 1004410480183771174) (lf 1990891) (lf 1990891))) (node (node (lf 11745222791) (lf 3277149) (lf 7453232293481722200100) (lf 11745222791)) (node (lf 892965) (lf 927825091357147160) (lf 892965) (lf 892965)) (node (lf 1695823) (lf 981901274516242516) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 1004423675531460664) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14429659287) (lf 756688302966595608) (lf 828753597881057318) (lf 14429659287)) (node (lf 12685041813) (lf 1008892085954936860) (lf 12685041813) (lf 12685041813)) (node (lf 6241820693) (lf 105012488208392) (lf 6241820693) (lf 6241820693)) (node (lf 8121131065) (lf 122609103142986) (lf 8121131065) (lf 8121131065))) (node (node (lf 778273) (lf 6715299469142098378768) (lf 8707709980683172020280) (lf 778273)) (node (lf 103916399583387) (lf 864786793483468846) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 1004413777510744084) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 8707610875103090622472) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 666609718449569804) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 7600815242275805528080) (lf 7453367414664683094076) (lf 2214830097)) (node (lf 139101174472891) (lf 837769591349788726) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218653) (lf 1004400584444756004) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 10268778629) (lf 3506497) (lf 990868890815528972) (lf 10268778629)) (node (lf 3825541157) (lf 7084252369413516525592) (lf 3825541157) (lf 3825541157)) (node (lf 13289160840) (lf 1008922871206674508) (lf 13289160840) (lf 13289160840)) (node (lf 15369543845) (lf 882798991828877354) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 3195245) (lf 828752496758816804) (lf 1204243)) (node (lf 8781505959233624260750) (lf 9150548914451132366872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 1135026961187209306) (lf 53331750395921) (lf 53331750395921)) (node (lf 8657969257) (lf 1062952873400721468) (lf 8657969257) (lf 8657969257))) (node (node (lf 6789122479188201341064) (lf 954858789453594670) (lf 8707809049979369701414) (lf 6789122479188201341064)) (node (lf 135802102669479) (lf 7822284270745919422504) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 846753702135431180) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 115461539561554) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 872488965) (lf 3293461) (lf 6936723446222775697420) (lf 872488965)) (node (lf 12953329809) (lf 9150404794865009737744) (lf 1062952873401057340) (lf 12953329809)) (node (lf 1564847) (lf 8265006138411358617658) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 122606553006116) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3375437) (lf 8707610881700160389140) (lf 11476787339)) (node (lf 92919873962120) (lf 8264898033328603856920) (lf 92919873962120) (lf 92919873962120)) (node (lf 129207314768011) (lf 136347495825484) (lf 129207314768011) (lf 129207314768011)) (node (lf 13282196222757368004648) (lf 1004403883919212594) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 882795693897973796) (lf 7748434236364146507923)) (node (lf 925713) (lf 9150368772665060474908) (lf 925713) (lf 925713)) (node (lf 102158438020455122562727954) (lf 860277697908342792) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867109) (lf 1004423676336767044) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14698373275) (lf 107215269527616) (lf 7305757423382114566186) (lf 14698373275)) (node (lf 66524816023577) (lf 9150512894450206359592) (lf 66524816023577) (lf 66524816023577)) (node (lf 1549291054145634328) (lf 76972794044428) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304224653533) (lf 129749620686911) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 801717707270930444) (lf 13221601413)) (node (lf 15369314469) (lf 963849490866470928) (lf 1062960570519355466) (lf 15369314469)) (node (lf 1614019) (lf 7822347334334842257472) (lf 1614019) (lf 1614019)) (node (lf 843811) (lf 90167738884132) (lf 843811) (lf 843811))) (node (node (lf 85771571798154) (lf 3342675) (lf 882786897804951572) (lf 85771571798154)) (node (lf 352293) (lf 7084387477402337886232) (lf 352293) (lf 352293)) (node (lf 51132727140421) (lf 9298140911126400680014) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224444023324234301610) (lf 97864320278578) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525703317) (lf 864780748316999696) (lf 1062939679798427684) (lf 117108525703317)) (node (lf 12550856883) (lf 1116978477548535836) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 1004413776705437704) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 990900782491205702) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230797) (lf 1117010363385823267) (lf 1062942978333311018) (lf 121506572230797)) (node (lf 16711622825) (lf 9298275998224501112872) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 1004400583371014164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 8707493781512778776584) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 8707709956493916209164) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 8043744265628499492880) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834057990151) (lf 9150566950839874437184) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990819) (lf 122606687223846) (lf 1990819) (lf 1990819))) (node (node (lf 1187857) (lf 3440993) (lf 8707610890496253411364) (lf 1187857)) (node (lf 4093943821) (lf 1008889885857775640) (lf 4093943821) (lf 4093943821)) (node (lf 100949364644900102929465358) (lf 9150593983432754987092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16913375466) (lf 1062950674377728056) (lf 16913375466) (lf 16913375466))) (node (node (lf 14429642887) (lf 864780748853870616) (lf 846767994779959334) (lf 14429642887)) (node (lf 12416491669) (lf 783718699239850024) (lf 12416491669) (lf 12416491669)) (node (lf 64327672045637) (lf 666609717040283660) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754200477880) (lf 111057654505546) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1319063) (lf 7600743184681767469072) (lf 8707746009480191049784) (lf 1319063)) (node (lf 9224227824150620029098) (lf 1116988373153185838) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057741) (lf 1004418175557320724) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034801) (lf 6936777487219280986120) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 6789140486433576091660) (lf 1335429)) (node (lf 4362346521) (lf 9150341744470226436112) (lf 8707746011679214305340) (lf 4362346521)) (node (lf 12953559197) (lf 8265006136212335362102) (lf 12953559197) (lf 12953559197)) (node (lf 9298167940976811344028) (lf 846766896274964516) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 11342585993) (lf 3227973) (lf 1062926485658894348) (lf 11342585993)) (node (lf 57728185999397) (lf 8264843990133075312664) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033081294923) (lf 981902372551442508) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274535) (lf 909832139498405930) (lf 7047274535) (lf 7047274535))) (node (node (lf 5570224147) (lf 3482023) (lf 828752499174735908) (lf 5570224147)) (node (lf 925743) (lf 1008889886931681304) (lf 925743) (lf 925743)) (node (lf 12396644407632502292496) (lf 9298276029010826690656) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7852679251) (lf 105015977869372) (lf 7852679251) (lf 7852679251))) (node (node (lf 828750302635278472) (lf 1116988376039227438) (lf 990883185271996454) (lf 828750302635278472)) (node (lf 9076653869361651925142) (lf 864783494948585512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 1004410478438940684) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732084829) (lf 1062964968028889170) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 747674511742386188) (lf 1409392645)) (node (lf 319523) (lf 9150422809263519252496) (lf 8707773037675025088580) (lf 319523)) (node (lf 106115557171361) (lf 9298113878533520130106) (lf 106115557171361) (lf 106115557171361)) (node (lf 106390194929471084095471648) (lf 990896932388569124) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 13624500363) (lf 3490127) (lf 8117333085738890510356) (lf 13624500363)) (node (lf 3959808043) (lf 6715398552731947221016) (lf 3959808043) (lf 3959808043)) (node (lf 1053962173196812426) (lf 8043735292514105196622) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 891817741525762098) (lf 7315742795) (lf 7315742795))) (node (node (lf 10182981046451145187346) (lf 3383707) (lf 909817291662245924) (lf 10182981046451145187346)) (node (lf 7583834129) (lf 837755300114546716) (lf 7583834129) (lf 7583834129)) (node (lf 118211795902611) (lf 1004393985495842824) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724918087124272316500) (lf 1062957277017636932) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 51129237020685) (lf 119857706909772) (lf 8707709972986590625834) (lf 51129237020685)) (node (lf 12953526455) (lf 9150539916047970631720) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 1062926485121916940) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910140) (lf 7785480255) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1105927) (lf 3326245) (lf 828739302619283468) (lf 1105927)) (node (lf 30239724216359) (lf 7822347307946563190800) (lf 7785480272) (lf 30239724216359)) (node (lf 1613893) (lf 9150512907644345892928) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 860285396503117862) (lf 1925349) (lf 1925349))) (node (node (lf 5301739535) (lf 3277145) (lf 81371645739028) (lf 5301739535)) (node (lf 4093992997) (lf 7600923333064909127704) (lf 4093992997) (lf 4093992997)) (node (lf 51132727140365) (lf 1135020364117442638) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194667) (lf 882806688410271800) (lf 7584194667) (lf 7584194667))) (node (node (lf 14295474325) (lf 954870333050617872) (lf 8707628905994274553894) (lf 14295474325)) (node (lf 16308986035) (lf 9150512887853136592924) (lf 16308986035) (lf 16308986035)) (node (lf 5704933397) (lf 990866691188293640) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 108858631249990) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 1117012567442522202) (lf 8707709977384637136946) (lf 121506572181645)) (node (lf 136902151184537) (lf 9150404811357684154414) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332555817037) (lf 1004406080929234964) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056415) (lf 8707529810309797806088) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1122313) (lf 3211577) (lf 882782499758440460) (lf 1122313)) (node (lf 8486322024707295297670) (lf 9298122862643030704144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 1116998268758130752) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 91266445205542) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361882121) (lf 3539297) (lf 7231889378995314442276) (lf 44531361882121)) (node (lf 11068532865973654683660) (lf 7896134288639582126104) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1071978770998051014) (lf 981902374027870294) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211051) (lf 122607895478328) (lf 7584211051) (lf 7584211051))) (node (node (lf 3825410071) (lf 783715955829489692) (lf 7453367402570055188518) (lf 3825410071)) (node (lf 103366442500244) (lf 783718701655769128) (lf 103366442500244) (lf 103366442500244)) (node (lf 121510330785989) (lf 1004392886252634124) (lf 121510330785989) (lf 121510330785989)) (node (lf 17181909176) (lf 1062972121162809418) (lf 17181909176) (lf 17181909176))) (node (node (lf 1269911) (lf 9150269686876188377104) (lf 8707773031077955321912) (lf 1269911)) (node (lf 1548349) (lf 9150512897748741242926) (lf 1548349) (lf 1548349)) (node (lf 51132995575837) (lf 81370840555540) (lf 51132995575837) (lf 51132995575837)) (node (lf 8657838145) (lf 846751502105542664) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 155653) (lf 17249018049) (lf 1062924286635638792) (lf 155653)) (node (lf 1564823) (lf 8264843985735028801552) (lf 101162855039032) (lf 1564823)) (node (lf 68723570860061) (lf 8265123225404600696878) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 81371645861908) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 9740061028098951421958) (lf 3391803) (lf 8707773006888699510796) (lf 9740061028098951421958)) (node (lf 57727112241189) (lf 9150593946049359642640) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 981897974504865868) (lf 14430036103) (lf 14430036103)) (node (lf 7315693637) (lf 91267250511910) (lf 7315693637) (lf 7315693637))) (node (node (lf 88520417976457) (lf 3342691) (lf 8707628904894762926116) (lf 88520417976457)) (node (lf 131403384971431) (lf 7896161310237346398232) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412365) (lf 1117010363386036310) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 1004411581171810364) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410057) (lf 878307491728326696) (lf 909818389563260966) (lf 3825410057)) (node (lf 31339772796967) (lf 9150404808059149271080) (lf 31339772796967) (lf 31339772796967)) (node (lf 120960574963860) (lf 1004396184787566604) (lf 120960574963860) (lf 120960574963860)) (node (lf 8255135803) (lf 122610311200848) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1597575) (lf 3326217) (lf 738667310071709708) (lf 1597575)) (node (lf 10805813401) (lf 7895990169053459496976) (lf 990895278289190972) (lf 10805813401)) (node (lf 1564735) (lf 9150539923744552026166) (lf 1564735) (lf 1564735)) (node (lf 778331) (lf 891817740586237988) (lf 778331) (lf 778331))) (node (node (lf 5033271307) (lf 3211591) (lf 738671709728833556) (lf 5033271307)) (node (lf 57728185999369) (lf 6715371531134182948888) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291233317385855918146) (lf 1008926169741606988) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781927) (lf 1004423674591936554) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 3342709) (lf 7748479277853414228004) (lf 12013707411)) (node (lf 7583834159) (lf 9298275989428408090648) (lf 7583834159) (lf 7583834159)) (node (lf 50033618231379) (lf 108864469721158) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 909834883244310596) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537361555) (lf 102265520750650) (lf 8707664936990316838954) (lf 10537361555)) (node (lf 35737953558553) (lf 1008898681950797864) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272537) (lf 1004413776973873164) (lf 6510272537) (lf 6510272537)) (node (lf 68727329235005) (lf 120953259155548) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 8117333081340843999244) (lf 4630814725)) (node (lf 1400995) (lf 8043645186436697161744) (lf 1062957271447568452) (lf 1400995)) (node (lf 9445602264933595545760) (lf 9298167921729048674362) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564941984) (lf 90166933577764) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5167620109) (lf 3293521) (lf 828743702276407316) (lf 5167620109)) (node (lf 129204361715851) (lf 8043564126041450856472) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535388921869) (lf 8265105228598277226574) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846266603) (lf 1004418177570586674) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876947) (lf 3539327) (lf 945846088681275428) (lf 10268876947)) (node (lf 63225610002451) (lf 864776897878818844) (lf 63225610002451) (lf 63225610002451)) (node (lf 120410953375891) (lf 1004403881100640264) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 122608700784708) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 8707773023381373927466) (lf 85837127663781805736280084)) (node (lf 106115288719513) (lf 8265123222106065813544) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608357357895706) (lf 860277698713649172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 129750157590623) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2617434119) (lf 3326257) (lf 7231970430594467725324) (lf 2617434119)) (node (lf 88859811120682653817520134) (lf 9150512881256066826256) (lf 129750157590632) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 9150539929242110165056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1004406082137194534) (lf 1990887) (lf 1990887))) (node (node (lf 13892722831) (lf 3490139) (lf 6789149506826970382372) (lf 13892722831)) (node (lf 7315218445) (lf 864774698855563288) (lf 7315218445) (lf 7315218445)) (node (lf 59929625468941) (lf 9150548947436481200212) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194637) (lf 122607895183416) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268893331) (lf 79172353941520) (lf 6936804525309719674918) (lf 10268893331)) (node (lf 12416606373) (lf 8265105201110486532124) (lf 12416606373) (lf 12416606373)) (node (lf 64327135158293) (lf 1062954524547579912) (lf 64327135158293) (lf 64327135158293)) (node (lf 8658034805) (lf 108864469893190) (lf 8658034805) (lf 8658034805))) (node (node (lf 8117414157133615939732) (lf 5756068777307456864272) (lf 846777890384609336) (lf 8117414157133615939732)) (node (lf 94905178124558541550665754) (lf 7822284274044454305838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 891794096455729172) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 738665112659066888) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 6936642381429482881036) (lf 155655)) (node (lf 8191210140627507527822) (lf 6715371526736136437776) (lf 1062950674377801784) (lf 8191210140627507527822)) (node (lf 8389107741) (lf 1116988373153480750) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766813) (lf 860280998322323492) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 11342520455) (lf 3375425) (lf 1062926485121794060) (lf 11342520455)) (node (lf 31338833174537) (lf 9298275985030361579536) (lf 31338833174537) (lf 31338833174537)) (node (lf 1622212) (lf 1135020364117164108) (lf 1622212) (lf 1622212)) (node (lf 6778560549) (lf 860290894329774122) (lf 6778560549) (lf 6778560549))) (node (node (lf 87970662170764) (lf 3260777) (lf 6936804524210208047140) (lf 87970662170764)) (node (lf 1071961176664260774) (lf 8043744270026546003992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412305) (lf 9150593986731289870426) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 1004423675799896124) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520954912905) (lf 819750800632234030) (lf 1062940778772955174) (lf 88520954912905)) (node (lf 101717107957927) (lf 9150422822457658785832) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 860288693293219852) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 14966227024) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335443) (lf 3178773) (lf 738667312487628812) (lf 1335443)) (node (lf 10805780625) (lf 7084369458605781860368) (lf 8707809062073997606972) (lf 10805780625)) (node (lf 1581247) (lf 9150593966940080570422) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 909817291058266148) (lf 1827035) (lf 1827035))) (node (node (lf 10403029131) (lf 3162443) (lf 6936723450620822208532) (lf 10403029131)) (node (lf 101716168319113) (lf 7600815246673852039192) (lf 101716168319113) (lf 101716168319113)) (node (lf 99740291233317385788735498) (lf 123152819290188) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860044900) (lf 1062972119015325738) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 12013756563) (lf 3219847) (lf 882795692287361060) (lf 12013756563)) (node (lf 925737) (lf 9150341751067296202780) (lf 925737) (lf 925737)) (node (lf 102158438020456222141603906) (lf 1004379691844468744) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867123) (lf 945863680263340100) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12550627475) (lf 1008911880586788928) (lf 8707691958588081111082) (lf 12550627475)) (node (lf 66524279136281) (lf 8043708250025619996712) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120868889) (lf 1004418175020449804) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792886373586534460) (lf 1062972122370768988) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 6936777489418304241676) (lf 13221568645)) (node (lf 6778331173) (lf 9298023783451228373008) (lf 8707809069770579001418) (lf 6778331173)) (node (lf 581699) (lf 1008911876090331200) (lf 581699) (lf 581699)) (node (lf 876647) (lf 1062939679261450276) (lf 876647) (lf 876647))) (node (node (lf 702640716170477700) (lf 3227987) (lf 846758100785922068) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 7084369463003828371480) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625469003) (lf 8265123242996786741326) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 1062954527366152242) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408787) (lf 783715955024183312) (lf 8707854084876131860516) (lf 14295408787)) (node (lf 11289920813158002606098) (lf 981870486714155036) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8929188018558074372242) (lf 1004410478170505224) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 945864786217418822) (lf 16712130743) (lf 16712130743))) (node (node (lf 86322065875085) (lf 1117009263874179107) (lf 8707854088174666743850) (lf 86322065875085)) (node (lf 12953526425) (lf 9298167911833444024360) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675210) (lf 1004393986301149204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 6272523563778688778248) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208302727) (lf 3326259) (lf 7748479264659274694668) (lf 11208302727)) (node (lf 100616656707719) (lf 8265096187314162008080) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276495052932) (lf 9150548936441364922432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925315) (lf 1004411579695415334) (lf 1925315) (lf 1925315))) (node (node (lf 13892706439) (lf 3318163) (lf 747687703466000420) (lf 13892706439)) (node (lf 499725) (lf 954846689524023320) (lf 499725) (lf 499725)) (node (lf 44535523139655) (lf 9150566961834990714964) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554371817700) (lf 105015709335608) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12282159251) (lf 756688304778575896) (lf 8707691956389057855526) (lf 12282159251)) (node (lf 12013838485) (lf 9150593952646429409308) (lf 12013838485) (lf 12013838485)) (node (lf 7852433477) (lf 74774576095240) (lf 7852433477) (lf 7852433477)) (node (lf 8658034745) (lf 945866978798223434) (lf 8658034745) (lf 8658034745))) (node (node (lf 778267) (lf 6862873421732043227152) (lf 7453367412465659838520) (lf 778267)) (node (lf 138001394393259) (lf 9150449847353957941294) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767885) (lf 122605479264276) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658067569) (lf 6789167505832317108232) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 6125057699778824273932) (lf 1106053)) (node (lf 4362346525) (lf 7822176171160722800656) (lf 882808886426894396) (lf 4362346525)) (node (lf 12685107357) (lf 7822257256844736544822) (lf 12685107357) (lf 12685107357)) (node (lf 139103053717661) (lf 860288694903832612) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 11342520453) (lf 3547567) (lf 8707854071681992327180) (lf 11342520453)) (node (lf 2751766537) (lf 702645109854011416) (lf 2751766537) (lf 2751766537)) (node (lf 1622152) (lf 116555749425228) (lf 1622152) (lf 1622152)) (node (lf 129757741613220) (lf 1004410480452206634) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 3422724115) (lf 3244397) (lf 7748461263454904713252) (lf 3422724115)) (node (lf 385065) (lf 8265123213309972791320) (lf 385065) (lf 385065)) (node (lf 62127843418129) (lf 9298276025712291807322) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584161873) (lf 1062954528037240892) (lf 7584161873) (lf 7584161873))) (node (node (lf 720660063086346376) (lf 954858784151855150) (lf 945847188998209574) (lf 720660063086346376)) (node (lf 135801968418983) (lf 7896071247040891846696) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 1004406080392364044) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 115455701016658) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 747674509326467084) (lf 1409359877)) (node (lf 15100813457) (lf 7084387473004291375120) (lf 103361878491196) (lf 15100813457)) (node (lf 1581121) (lf 864793390553235514) (lf 1581121) (lf 1581121)) (node (lf 6510321745) (lf 945860936114782244) (lf 6510321745) (lf 6510321745))) (node (node (lf 13624270987) (lf 3391821) (lf 747678909788897300) (lf 13624270987)) (node (lf 101166412513416) (lf 756688307798474776) (lf 101166412513416) (lf 101166412513416)) (node (lf 1053962173398212802) (lf 138546787516492) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282196226605860044840) (lf 882810542271004722) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1220629) (lf 3506557) (lf 8707745998485074772004) (lf 1220629)) (node (lf 4362412049) (lf 7084387479601361141788) (lf 4362412049) (lf 4362412049)) (node (lf 102158438020456222074355730) (lf 738665112055087112) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 107764958167108) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286173) (lf 1116998271643877440) (lf 7453331375972059414570) (lf 1286173)) (node (lf 66524279021593) (lf 9298086847040151207976) (lf 66524279021593) (lf 66524279021593)) (node (lf 1549304248285167640) (lf 122604942589964) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 141304224653501) (lf 129755190755432) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 6936804511016068513804) (lf 11074183301)) (node (lf 15369281669) (lf 1008885487811264528) (lf 115456506216528) (lf 15369281669)) (node (lf 1630403) (lf 8043708263219759530048) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 122606553301028) (lf 942187) (lf 942187))) (node (node (lf 85771370446980) (lf 3178841) (lf 8707773011286746021908) (lf 85771370446980)) (node (lf 499755) (lf 837753101091291160) (lf 499755) (lf 499755)) (node (lf 59928820162629) (lf 1008919573745631310) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 122607492825138) (lf 1941613) (lf 1941613))) (node (node (lf 10268876933) (lf 878307490117713936) (lf 6936741474914936373286) (lf 10268876933)) (node (lf 12282388627) (lf 1134992876326453276) (lf 12282388627) (lf 12282388627)) (node (lf 6241820755) (lf 122604673957896) (lf 6241820755) (lf 6241820755)) (node (lf 16577781943) (lf 990900776048754758) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223348365) (lf 1117010366271782998) (lf 6936804531906789441586) (lf 88521223348365)) (node (lf 16711622809) (lf 7084369475098456277038) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 860288693830090772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 630578722407284744) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 846753703544717324) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 8265105194513416765456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736550504854511682) (lf 1008911877164236864) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1597603) (lf 1004418176765280294) (lf 1597603) (lf 1597603))) (node (node (lf 1140973581) (lf 3473761) (lf 747687705881919524) (lf 1140973581)) (node (lf 7315365925) (lf 83570400526360) (lf 7315365925) (lf 7315365925)) (node (lf 100949364644900102929432590) (lf 1117009263874408532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371817700) (lf 1062972119954849848) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14429905047) (lf 89620399128600) (lf 846767996390572070) (lf 14429905047)) (node (lf 12684927125) (lf 7822203205952626606120) (lf 12684927125) (lf 12684927125)) (node (lf 51132995510293) (lf 1004384090159480844) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754200477880) (lf 122609103339594) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1319055) (lf 7895891089861657165840) (lf 882806689819557944) (lf 1319055)) (node (lf 9224227824150620029082) (lf 7822347324439237607470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555702301) (lf 990873288258060308) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034785) (lf 828737105206640648) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 6936714439023520940044) (lf 1597573)) (node (lf 6509830169) (lf 9297915697060171284496) (lf 8707755018878469062716) (lf 6509830169)) (node (lf 16980123837) (lf 864791191529979958) (lf 16980123837) (lf 16980123837)) (node (lf 1135030266232520860) (lf 1004406082002976804) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 11342651529) (lf 3260741) (lf 6272631656766815633428) (lf 11342651529)) (node (lf 57727112224777) (lf 702645112269930520) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829174317131) (lf 1008923970718318668) (lf 58829174317131) (lf 58829174317131)) (node (lf 6912794663) (lf 105014769614890) (lf 6912794663) (lf 6912794663))) (node (node (lf 5570256915) (lf 3178869) (lf 7231970443788607258660) (lf 5570256915)) (node (lf 4362461225) (lf 9150593950447406153752) (lf 4362461225) (lf 4362461225)) (node (lf 12396716465226540220432) (lf 1135043453861691504) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7852679219) (lf 103361878417468) (lf 7852679219) (lf 7852679219))) (node (node (lf 828750302635262088) (lf 1135002774548742190) (lf 1062940778773151782) (lf 828750302635262088)) (node (lf 9076653869361651826838) (lf 9150449844055423057960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 891817738975625228) (lf 6510272597) (lf 6510272597)) (node (lf 68727732084797) (lf 1062972121699680338) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 6789167508031340363788) (lf 2483134469)) (node (lf 352291) (lf 864770298393133072) (lf 909834884653596740) (lf 352291)) (node (lf 141300197728441) (lf 8265105217603160948794) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345474209) (lf 990882084351082532) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1155085) (lf 3178833) (lf 8707628896098669903892) (lf 1155085)) (node (lf 3959775243) (lf 7084333434206809341976) (lf 3959775243) (lf 3959775243)) (node (lf 8634058124478159274122) (lf 8265096221399022469198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 891810589130145842) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182981044251920580612) (lf 3408255) (lf 8707773020082839044132) (lf 10182981044251920580612)) (node (lf 11216124835161132302352) (lf 9150422815860589019164) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 133605361361107) (lf 860280996443275272) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936101522781798484) (lf 1062957271447494724) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 51131384569877) (lf 138546787221539) (lf 846770196219133994) (lf 51131384569877)) (node (lf 12416639145) (lf 8043744278822639026216) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278219) (lf 1062972117002059788) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606779068) (lf 12818743400) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 8117396131735627300876) (lf 2617319431)) (node (lf 30239321546759) (lf 7896134284241535614992) (lf 129750157590608) (lf 30239321546759)) (node (lf 11953940565911115702338) (lf 9298086860234290741312) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990885) (lf 1004400584578973734) (lf 1990885) (lf 1990885))) (node (node (lf 5301985295) (lf 3293529) (lf 1062930883168501780) (lf 5301985295)) (node (lf 2885984269) (lf 7822284261949826400280) (lf 2885984269) (lf 2885984269)) (node (lf 59928820162573) (lf 9298276019115222040654) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 1004410481391730744) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295408773) (lf 1008895936393117712) (lf 6936777503711955402790) (lf 14295408773)) (node (lf 102816619585683) (lf 7896161312436369653788) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 1004423672310235144) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 122608834904134) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121508719730837) (lf 123156241973344) (lf 97863514849330) (lf 121508719730837)) (node (lf 9150449853405433495704) (lf 7084387489496965791790) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 68725987057755) (lf 882810540257738772) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 6272631650169745866760) (lf 2056383) (lf 2056383)))) (node (node (node (lf 22541666230281) (lf 3277113) (lf 8707745985290935238668) (lf 22541666230281)) (node (lf 1384489) (lf 8265123208911926280208) (lf 1384489) (lf 1384489)) (node (lf 14430101703) (lf 1135012667536048192) (lf 14430101703) (lf 14430101703)) (node (lf 7852597349) (lf 122606687420454) (lf 7852597349) (lf 7852597349))) (node (node (lf 5435957261) (lf 3162467) (lf 765702101975515172) (lf 5435957261)) (node (lf 1433647) (lf 8043708241229526974488) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 9150566962934502342742) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 882810542942093372) (lf 7584211023) (lf 7584211023))) (node (node (lf 31337759285257) (lf 864780749122306076) (lf 882796791798988838) (lf 31337759285257)) (node (lf 101167016476820) (lf 9150368779262130241576) (lf 101167016476820) (lf 101167016476820)) (node (lf 121510330785941) (lf 860278797688422412) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615731) (lf 111063493148746) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269903) (lf 9297843639466133225488) (lf 945857082321141816) (lf 1269903)) (node (lf 4362575931) (lf 9298086850338686091310) (lf 4362575931) (lf 4362575931)) (node (lf 68725718491165) (lf 122605479460884) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050873) (lf 846751503716155400) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 286725) (lf 17248821441) (lf 6051198665889813790732) (lf 286725)) (node (lf 1826967) (lf 702640714223419408) (lf 945857083797553208) (lf 1826967)) (node (lf 4362575901) (lf 981880383795314734) (lf 4362575901) (lf 4362575901)) (node (lf 123709890977949) (lf 122605479559188) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 9740061028098951421956) (lf 3506491) (lf 909804098328018956) (lf 9740061028098951421956)) (node (lf 3825541159) (lf 9298167898639304491024) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 1008919572671742028) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693605) (lf 122606687518758) (lf 7315693605) (lf 7315693605))) (node (node (lf 720655664502898824) (lf 3178857) (lf 765702104391434276) (lf 720655664502898824)) (node (lf 131403384971407) (lf 8265096191712208519192) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843434573) (lf 1135024762163953750) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 1004413780195098684) (lf 16040911023) (lf 16040911023))) (node (node (lf 84626873552489231146975240) (lf 1008898686447255592) (lf 909818391173873702) (lf 84626873552489231146975240)) (node (lf 65424633258023) (lf 7084387486198430908456) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112082825364) (lf 860285394758287372) (lf 117112082825364) (lf 117112082825364)) (node (lf 16980599027) (lf 12818645072) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1204363) (lf 3326221) (lf 8117306059743079727116) (lf 1204363)) (node (lf 10805813393) (lf 8264925050528321617936) (lf 103361072988220) (lf 10805813393)) (node (lf 532543) (lf 8265123229802647207990) (lf 532543) (lf 532543)) (node (lf 778327) (lf 891802892548751396) (lf 778327) (lf 778327))) (node (node (lf 2885804043) (lf 3227975) (lf 8707601874500905631764) (lf 2885804043)) (node (lf 101716168335525) (lf 6862945483724127797272) (lf 101716168335525) (lf 101716168335525)) (node (lf 99739700883462732043010058) (lf 119854284357708) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15503777959) (lf 105014769811498) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 3252619) (lf 846766896878944292) (lf 14161191059)) (node (lf 7583686673) (lf 7084306414808068325404) (lf 7583686673) (lf 7583686673)) (node (lf 63228026200147) (lf 129755190755423) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 1004413780731969604) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361547) (lf 1008908582051905594) (lf 6936804527508742930474) (lf 10537361547)) (node (lf 66524816023607) (lf 92366493548584) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120885273) (lf 122604942393356) (lf 8120885273) (lf 8120885273)) (node (lf 68726792364093) (lf 122610311299164) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9463472261) (lf 3522845) (lf 765688909446594572) (lf 9463472261)) (node (lf 1466531) (lf 8265006115321614434320) (lf 107759925002308) (lf 1466531)) (node (lf 1153027620231151776) (lf 1116994970223247418) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 140752589668512) (lf 122606553202724) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 81000833945388945089052676) (lf 3342673) (lf 8707691946493453205524) (lf 81000833945388945089052676)) (node (lf 129205167022219) (lf 783709905562746904) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458688581) (lf 963883577471844430) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 1004423675128807474) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 95668450910254) (lf 8707809048879858073636) (lf 117108257235091)) (node (lf 63225878437907) (lf 9150449837458353291292) (lf 63225878437907) (lf 63225878437907)) (node (lf 133605092909203) (lf 860290892048072712) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 909835982755938374) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280076) (lf 113257214492707) (lf 93465468338218) (lf 85837127663781805736280076)) (node (lf 136902151184567) (lf 981877085260431400) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439179) (lf 738671709124853780) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 129757338304620) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4765048839) (lf 3162419) (lf 7305757406889440149516) (lf 4765048839)) (node (lf 100617059377319) (lf 9298086833846011674640) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369674949) (lf 9298113881832055013440) (lf 15369674949) (lf 15369674949)) (node (lf 1892547) (lf 882810541465698342) (lf 1892547) (lf 1892547))) (node (node (lf 11745222795) (lf 3539291) (lf 6936723459416915230756) (lf 11745222795)) (node (lf 499749) (lf 9150449835259330035736) (lf 499749) (lf 499749)) (node (lf 100344827939109294114947084) (lf 9298122900026426048596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 945860937456959544) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268893319) (lf 107212048302096) (lf 7231952430489609371686) (lf 10268893319)) (node (lf 12416606357) (lf 8265123215508996046876) (lf 12416606357) (lf 12416606357)) (node (lf 6241820741) (lf 1062924286098661384) (lf 6241820741) (lf 6241820741)) (node (lf 8121131113) (lf 108859436556358) (lf 8121131113) (lf 8121131113))) (node (node (lf 8117414157133615939724) (lf 6198790635077291409424) (lf 8117414170323392626744) (lf 8117414157133615939724)) (node (lf 94905178124558541550600218) (lf 7896071250339426730030) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 1004411578487455764) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958079) (lf 8707601867903835865096) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 666609717644263436) (lf 155659)) (node (lf 1318945) (lf 6862945479326081286160) (lf 101162855235640) (lf 1318945)) (node (lf 12953559227) (lf 1135002771931398190) (lf 12953559227) (lf 12953559227)) (node (lf 139103322218709) (lf 1004396186398179364) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 92918464454789) (lf 3408193) (lf 76973599227916) (lf 92918464454789)) (node (lf 57728185999399) (lf 6198808653873847435288) (lf 57728185999399) (lf 57728185999399)) (node (lf 13289160840) (lf 963886874261880908) (lf 13289160840) (lf 13289160840)) (node (lf 15906676933) (lf 1004406082405629994) (lf 15906676933) (lf 15906676933))) (node (node (lf 87970662170760) (lf 3309929) (lf 7231952429390097743908) (lf 87970662170760)) (node (lf 1071961176664260750) (lf 8265105198911463276568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434513) (lf 9298167939321234718810) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194665) (lf 105015977771068) (lf 7584194665) (lf 7584194665))) (node (node (lf 101715094446217) (lf 837765199141748782) (lf 91267250389030) (lf 101715094446217)) (node (lf 101717107957911) (lf 864783492532666408) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151175) (lf 1004403881369075724) (lf 5839151175) (lf 5839151175)) (node (lf 16846315739) (lf 990907373118521426) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 6272640659568023879692) (lf 7158066364012550996100)) (node (lf 12953329817) (lf 8264961079325340647440) (lf 990895279094595644) (lf 12953329817)) (node (lf 1564859) (lf 1116992771199991862) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 1004413778584485924) (lf 1827031) (lf 1827031))) (node (node (lf 11476770955) (lf 3195211) (lf 7231871355800711905300) (lf 11476770955)) (node (lf 828755251310133384) (lf 7822176175558769311768) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 129207314800843) (lf 1117015860944044108) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751488355205487820840) (lf 105014769909802) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14161240211) (lf 3375485) (lf 7748515306650433257508) (lf 14161240211)) (node (lf 532497) (lf 7084333436405832597532) (lf 532497) (lf 532497)) (node (lf 102157552558725185994768402) (lf 666607518017028104) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306159701) (lf 1004418178778546244) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14698111123) (lf 1008913531800387648) (lf 828755797709619242) (lf 14698111123)) (node (lf 35737953443865) (lf 8265069178910537269288) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120967193) (lf 990868890211549196) (lf 8120967193) (lf 8120967193)) (node (lf 139105067180253) (lf 120954064461916) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 801717706465624076) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 927820693310636048) (lf 8707854105766852788298) (lf 10773348921001831055364)) (node (lf 614467) (lf 105560633081920) (lf 614467) (lf 614467)) (node (lf 942183) (lf 1062972118612672548) (lf 942183) (lf 942183))) (node (node (lf 702640716170477700) (lf 3277139) (lf 8707709960891962720276) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 819738702581776408) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458688525) (lf 981897975981359182) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 1062947375842844722) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321931657349) (lf 878301992559493136) (lf 1062939679261524004) (lf 86321931657349)) (node (lf 11289920815357025861650) (lf 1008892084881031196) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8929206032956583854226) (lf 891817738707189768) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 945864779774967878) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572230805) (lf 1008923975214694486) (lf 1062942977796407338) (lf 121506572230805)) (node (lf 16711688377) (lf 1116985074618597416) (lf 16711688377) (lf 16711688377)) (node (lf 8191345281055680184474) (lf 860280997248581652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 6789032397843495747592) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 8117414146134136815628) (lf 13355786375)) (node (lf 127005875314855) (lf 954842293356625936) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 8265123235300205346880) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1004413778718703654) (lf 1925283) (lf 1925283))) (node (node (lf 13892968591) (lf 3375457) (lf 8117315080136474017828) (lf 13892968591)) (node (lf 892989) (lf 963853888912982040) (lf 892989) (lf 892989)) (node (lf 61028331806795) (lf 9298140914424935563348) (lf 61028331806795) (lf 61028331806795)) (node (lf 138554371817700) (lf 101162049855544) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14429642899) (lf 878294296514854936) (lf 828753598686363686) (lf 14429642899)) (node (lf 12685090981) (lf 1116978477548830748) (lf 12685090981) (lf 12685090981)) (node (lf 5704818709) (lf 122604674252808) (lf 5704818709) (lf 5704818709)) (node (lf 8121032761) (lf 1004418179181199434) (lf 8121032761) (lf 8121032761))) (node (node (lf 86441664369572614215221262) (lf 7084234350616960499728) (lf 882806687403638840) (lf 86441664369572614215221262)) (node (lf 102816351084699) (lf 1008901980485681198) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 945860935041040404) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 6936741458422261956616) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 6272631652368769122316) (lf 1138821)) (node (lf 6509830173) (lf 8264898028930557345808) (lf 8117450201319434911804) (lf 6509830173)) (node (lf 16980091067) (lf 9150422830154240180278) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520916) (lf 1004403882979688484) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 92919001391241) (lf 3178821) (lf 1062926485121990668) (lf 92919001391241)) (node (lf 7046766629) (lf 7600761203478323494936) (lf 7046766629) (lf 7046766629)) (node (lf 1605768) (lf 1117009263874179148) (lf 1605768) (lf 1605768)) (node (lf 1892455) (lf 891817740988891178) (lf 1892455) (lf 1892455))) (node (node (lf 5570207763) (lf 3285391) (lf 828752498369429540) (lf 5570207763)) (node (lf 532527) (lf 981868289167409176) (lf 532527) (lf 532527)) (node (lf 62128917192721) (lf 1117015860944175200) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184976) (lf 1062952873400983612) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 828750302635278484) (lf 1008901984982138926) (lf 990883184466690086) (lf 828750302635278484)) (node (lf 7010591510958326464662) (lf 8043645199630836695080) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 882810539720867852) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 122609640210514) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 747674510937079820) (lf 2483101701)) (node (lf 15101075617) (lf 8264979093723850162192) (lf 1062952873937961020) (lf 15101075617)) (node (lf 4362575929) (lf 9150449853951027707962) (lf 4362575929) (lf 4362575929)) (node (lf 8657838161) (lf 945846088077295652) (lf 8657838161) (lf 8657838161))) (node (node (lf 11476885643) (lf 3457357) (lf 6789167512429386874900) (lf 11476885643)) (node (lf 101166412497032) (lf 9150341748868272947224) (lf 101166412497032) (lf 101166412497032)) (node (lf 981897982089117834) (lf 1135043453861691468) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282196226605860028456) (lf 882803389875388466) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 46731190542357) (lf 3539325) (lf 882795694703280164) (lf 46731190542357)) (node (lf 7583834153) (lf 7822257242551085383708) (lf 7583834153) (lf 7583834153)) (node (lf 120410953392339) (lf 1004392885984198664) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 107759119622212) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 15944730714125) (lf 1135012670153392192) (lf 846770193803214890) (lf 15944730714125)) (node (lf 11511056563710617518104) (lf 8265096200508301541416) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1549304248956272664) (lf 1062926485121654796) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 139104127525053) (lf 129749620686943) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 7231952416195958210572) (lf 13221666949)) (node (lf 1026913085091496068) (lf 79172354015248) (lf 1062970465587003472) (lf 1026913085091496068)) (node (lf 1663171) (lf 8265069192104676802624) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 860280998456541222) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 85771571798148) (lf 3211609) (lf 81370840432660) (lf 85771571798148)) (node (lf 352269) (lf 9150422813661565763608) (lf 352269) (lf 352269)) (node (lf 44535388872717) (lf 9150593980134220103758) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930667) (lf 860290895269298232) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117108257235077) (lf 927831143100301328) (lf 7231889380094826070054) (lf 117108257235077)) (node (lf 16308953267) (lf 7896134290838605381660) (lf 16308953267) (lf 16308953267)) (node (lf 5704933445) (lf 945830694914506760) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 1004423676470984774) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914654638221) (lf 1008926174237950042) (lf 828760194950823986) (lf 103914654638221)) (node (lf 106115288604825) (lf 7822239238048180518958) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810525) (lf 1004403881905946644) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 6051198663690790535176) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 7453367388276404027404) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 963849492611383312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664488512300269574) (lf 9150593972437638709312) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8929278100447367282850) (lf 1004423674323501094) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140973577) (lf 3490145) (lf 6789167521225479897124) (lf 1140973577)) (node (lf 7315169293) (lf 1116976278525280280) (lf 7315169293) (lf 7315169293)) (node (lf 113813078204559) (lf 1135023662652325972) (lf 113813078204559) (lf 113813078204559)) (node (lf 16913375460) (lf 105015709433912) (lf 16913375460) (lf 16913375460))) (node (node (lf 7896026202252887867526) (lf 107212585173016) (lf 8707709970787567370278) (lf 7896026202252887867526)) (node (lf 846777896962130068) (lf 7895990182247599030312) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 64327672045589) (lf 860277698176778252) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712122552) (lf 1062960575552520266) (lf 16712122552) (lf 16712122552))) (node (node (lf 1564833) (lf 8264825971336519286800) (lf 909828285167910968) (lf 1564833)) (node (lf 9224227824150619963546) (lf 8043708253324154880046) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057693) (lf 1004423673115541524) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 8707691939896383438856) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 7231862344203410636812) (lf 1138823)) (node (lf 4362346513) (lf 6715398548333900709904) (lf 8117477222917199183932) (lf 4362346513)) (node (lf 139101174472861) (lf 9150449851752004452406) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135030266232471708) (lf 882810541331480612) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 6198790635083801870468) (lf 3293509) (lf 6789140490831622602772) (lf 6198790635083801870468)) (node (lf 3825541129) (lf 9150287705672744402968) (lf 3825541129) (lf 3825541129)) (node (lf 58829979623499) (lf 117655261069388) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911047) (lf 122606955659306) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570453523) (lf 3195253) (lf 7305757420083579682852) (lf 5570453523)) (node (lf 3154452497) (lf 9298167903037351002136) (lf 3154452497) (lf 3154452497)) (node (lf 12396716473473078771728) (lf 122604673818632) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986896947) (lf 122608163913788) (lf 7986896947) (lf 7986896947))) (node (node (lf 1269787) (lf 100066497790006) (lf 91267250585638) (lf 1269787)) (node (lf 9076653868811560468630) (lf 9298023796645367906344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885333) (lf 891789698409218060) (lf 8120885333) (lf 8120885333)) (node (lf 70926889558077) (lf 115461539659858) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 6936741460621285212172) (lf 4630618117)) (node (lf 417827) (lf 7600923328666862616592) (lf 990899676335702084) (lf 417827)) (node (lf 141300197728417) (lf 9298140900131284402234) (lf 141300197728417) (lf 141300197728417)) (node (lf 140752589668572) (lf 1004423674189283364) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1946296333) (lf 3211601) (lf 765693308298412052) (lf 1946296333)) (node (lf 7181131819) (lf 783709903146827800) (lf 7181131819) (lf 7181131819)) (node (lf 44535388921925) (lf 954876378217087054) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255266859) (lf 1004411580500721714) (lf 8255266859) (lf 8255266859))) (node (node (lf 10182981046450943836164) (lf 3441023) (lf 90166933454884) (lf 10182981046450943836164)) (node (lf 1466419) (lf 9297996768450533867548) (lf 1466419) (lf 1466419)) (node (lf 120410819158163) (lf 1004396184519131144) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936103172250566740) (lf 1062972120760156228) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 51131384569869) (lf 138551552344140) (lf 8707746001783609655338) (lf 51131384569869)) (node (lf 12416639129) (lf 8265105207707556298792) (lf 12416639129) (lf 12416639129)) (node (lf 67626206978123) (lf 105012756643852) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513899808129212) (lf 7785480287) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 828739304229896204) (lf 4764803079)) (node (lf 56628540153895) (lf 8043708236831480463376) (lf 990907374527807570) (lf 56628540153895)) (node (lf 11953868503918561476612) (lf 7896161332227578953792) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1876163) (lf 860288695038050342) (lf 1876163) (lf 1876163))) (node (node (lf 9731956875) (lf 3342681) (lf 81371645935636) (lf 9731956875)) (node (lf 7315218469) (lf 7896071238244798824472) (lf 7315218469) (lf 7315218469)) (node (lf 59929625468997) (lf 8043744303011894837332) (lf 59929625468997) (lf 59929625468997)) (node (lf 8389501035) (lf 891817741928415288) (lf 8389501035) (lf 8389501035))) (node (node (lf 7822122132367603810436) (lf 1008913528579162128) (lf 7231925408891845099558) (lf 7822122132367603810436)) (node (lf 133603213598867) (lf 8265096193911231774748) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045651) (lf 105012488110088) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393785) (lf 1062958376529264710) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121508719730829) (lf 123158389456992) (lf 1062947375842721842) (lf 121508719730829)) (node (lf 1531963) (lf 7822257252446690033710) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 882786897200971796) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 6789140484234552836104) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9739988966106397196292) (lf 3309881) (lf 882782500563746828) (lf 9739988966106397196292)) (node (lf 2751782949) (lf 981863891120898064) (lf 2751782949) (lf 2751782949)) (node (lf 15503843527) (lf 9298276011418640646208) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 1062954526560845862) (lf 7047258181) (lf 7047258181))) (node (node (lf 5435957257) (lf 3195235) (lf 7748398213060121411620) (lf 5435957257)) (node (lf 3154468903) (lf 8265069170114444247064) (lf 3154468903) (lf 3154468903)) (node (lf 1071978770998050958) (lf 1008923971792142422) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449731119) (lf 882808887433527356) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677893641) (lf 89620667564060) (lf 882796793409601574) (lf 1677893641)) (node (lf 103366039732372) (lf 7084369471799921393704) (lf 103366039732372) (lf 103366039732372)) (node (lf 117112149942421) (lf 1004393985764278284) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615723) (lf 111058459811914) (lf 8389615723) (lf 8389615723))) (node (node (lf 1564827) (lf 6198808649475800924176) (lf 990893079265935416) (lf 1564827)) (node (lf 35738222026781) (lf 954858786031042606) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726983244) (lf 1062930883168428052) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17249050849) (lf 8707709954294892953608) (lf 17249050849) (lf 17249050849)))))))
set_option maxRecDepth 524288 in
private def p34696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fc9ced32908c521ce4948872a73722dc1a65393a7261cea9ccc22d021d4e5e39d939588c64e4e44f8922a72304545c2538f8452111a9c6c22f088d4e2e4198922a7131a3c23643098fd20c24106538780f21a9c244538581d6039c01744638896118a321c60f0c85293e2888a4ea7070cac1968a488a9b11642a653818ae215b4857537f8482012c9ae865901ad4df60d081c4908f2254423537b81324de61168192a6ef1e341f953758b5a16a42cf8b0e959b10c40b4839687570eac5668aa9074e2a92566c3b3075a2dfa1d5c3b507560ec4566452598c631ac2928c70a6e72a7c2008ad6a10f13242719086a64f1a4c9934b858896010c09e932908c51536394854c87472e141d14b3da6ae2d1c1fe8b3ca6e3381c7d185631e894dbe11881968a9b04c42a6536da6da2db42f68b52a6db17c42fd8caea6d72b9c1fe8ad6804b199c012827887eb10bc1fa5369809601b404f4b85a6d20ebc1d28b84a6d32e741d48c1ea6cf016423643a395a22adc1d18ae6a6cb049c2a75363a6b64d729b0c5550ace44ba9afc361005e0b040d883f6a6bb01b413c45498c5a18bc2a4535b8d4a1a843f4434d847e0d329acc22503254d5e2008407186d4d5622c81270a994d4e3c683f4a6a311642a6534f8d22035a9a6c69900be1acc041934b921e208e4768822a693460c01f903aa68f10b4117841d08890fde21783f6a68b10bc3c683f6a6871b4405d82ce862310cc1885341885a08a4220533fa67a40fc16c9072a67b0bbc16a9048a5030bb4940533b8cfe1aca99cc7070e0619da2dac58f0b69117e225845ea66f06140bf900a8893201c22450b78cfe118a7f6cfed02fe42da99acca7196a177465653339fd60a2c801533182d61662997c03f265b1a14232489f91da227a419c8ed10654cae22584e103764af49739329914220d64458834a64f016406b528b8d4e4a2a27fc62b01ca13fa992c807046e111a991c0e30219107e20f93219002111a3f8c7f108714c7e1198446a63b112c26a868508c14c6e433882c8f0f1e1c3fe87e8a6331154318862f0911095e11a82568c8f201c323531782fe15c409e53158e3a15c408a873d116e0d3a433c92b10cd044637186e51961042e08881f50215191e31582370c8d06760728108833306640f9819ca62704c42a8438988560e22988c03908c201fc987c81f11314c3601c846080e7115403980ef09114bce22a863125e639ca985c38d25154c2602880d6a60f02c425b53058356069c25b53038c5e05cc980c02f034a0832527c5170a16293a0e1c6230c76070c97fc8f1107f24cc41f478982d6066a3c3c7890f0e19da97ec23304af038c08740d78482095a069c0d3002e035a13bc24304ed4bee05884b8a517090c9455239885a20141e38448a0f34bec921907924714bee97d84cb0992423297dd24b09c6420a97cc42d089141e626884c920f14aa631880ef25514bde05884baa5eb115418884ff25e701e424452f18f1e14f42e844df89be490c270908c89bf137c2729078a06b46342719034a4af422492b84e3247d4bbe44988f791f223da976c04f255a00ba975c62b0c22190a974c0e30466041a973c579022a04fa127c681049d4b9634e806708f54b8e116819aa5c3020496fc855103f24b440f52dd8472214c127477b8a46160a3bbc77b0f9e1dda96dc1df01a94b6611c824ea5af077c06b52d58f4215dc39e52d3844a065a968d2c703b24ab408180cca59f03340e681d504194b360358069002a4b1c965c3eb04194b2644d8915924e2452963c1d7258b041406652c38f461cf2960c75702ea0e6a456c8ad1256225a95fc18d0312083295ec689008615e423252bb8aca045c09f52b98eae05d42cc52b7827e4ad642b8831922e20c2959c1f503e60c443ef839ca5631b2433b802b059d3f2e7e582eb05d23f4a7e5cfcb05e23f9a957c0af01994a9e3158646a383130c004481788ae1b4405d84b8902319f440f88231022205c48f890f0e76193c3594007800e001495351a9a3521da48e052ad8246048410652ab8d1e453a45bc8671256247242ec8b710b94aa638484fea53310cc38483108f8710cc18747c18f821f343e140098012000c94c52a78e3a0d32952c63109fd22ae47688aa914724ac456480d901a228a951c00700021a6c13148b79256241a421c843123622da467c8a5115d22060b5820c9037206c44048139026233a950c00900024a7e34c8478a53b1acc484c81112114a6e359864f0e6d229640888a4a5331aec25452978ece1aca42fc92d10bd0c2e219830aa52b24ac42e52938d361aca948c8f51053246c41446f7844e032c0f1417382de05cc01746f38dee196c379528f82e205b4017416782ce05940174447885a111a946c78b03561742945c07904f14a262088229088d4a1e441893b125d023e044808f005d4a1617582e905a64122941d15305e240b2940c2f105ae46ea93fc5ab0b521674589527d8e2a1c44906527b95ee32bc2d28ca0a3f749ec8fd84e323d949ee26884cb23e549e633e87690e6d49de12180250cce09ea93ac7d50f9a06a41fa52738e221c5491952718faa1f4c937c07100ea0832936d26d0b52167c67c526d9a1a167467e526b80a611b2934c44b0ade117a7ebd2691fae00cc01b90069faf49a47eb803d1f9149a601a803b00823f2a933c2230871) (ReplayFast.packedGroup 6 0x4aa433a93a2900f201c32254318f9a1f442e9942f83fa4a92a10c3c325f21f3c3e89420a85b24dc0e3542b908a221a9eac1a10f064f540e354298cfe1182a13c1a30b8550960fe85d2a847242447f542184ce0c44101839ca83f14dc95c53a381de4e8aa0ec9091131506e0299388a8330124a0bd317005d505698b809ea82707f40875411825200baa07c0df0219503611a87ff254d502e87e82f52391238647088f0a813071ca03c845112550169f28462a80709c41ae802ea75b1ffc9d6540181964c0a9f7c1a127dd069e0d281a7005d4ffe12c82b4a7fb06b410653ef880a4fba990c23326414fee35993f9921221529fbc1a107fe071a9fac5f70fde18ea9c6c80127194fce3ec83f6a7e306849f7c78307cd4fb636482caa7d70ba482148818c5e22020a7c7ab1242223a0a1c14f028600ba9f4c30b06221c0c16753e7a5b24f9642d88a0a7c7080c0c953e1a51e0e729efc7970ba94f7611783d725f14f6e04b93d9845a041a9ebc16907354f1602780ce8b8b1b843f685fd03461e0424d87ab278a17129eac7ab126f211c49b53d382d20e729e8c47f0ced4f3e0368276a79b1fbc2f986e926c74d8c31d53cb84564a9a9e4c1ab0ba54f1e0fe8108a78b222c49a53c3844a054c0f153c188fa13f2415c82b11254efe07187c2a75b184c9d652efa5de18ea9dec01f059d4eee0d081c6a773011c9dbc0b101a94ed697f863aa76721140e353b184624a9a41bc83f106d4ebe11a92a6a75b08ac32253a38e121f0a9c1c81311394d8e3d5935f924223c299ec42d08914cbe44f884ea65b2064477532b84524be298bc06900d6083298ac815109d4c4611792f8a61b07bc48252f5803e027a979c689272d4b9e23e859aa5bb010c9cb48fb911223ea96ac43327454b46123935ea59f10cc97a52cd8d124b72184c43306114b1e02792cea567007c96652b1809e4b4294dc67d25350c3e121830ea53f090c9b15269847e4c520e1c2170385499e2259310a4af0bb499e50b7806a4c5a4a2c2452561250e34192d489bf137c92b46438c56190a4a0c329270524fe271932e88db00e485b445788ae11b21d1c3ab07451fc621387f09277112c99649338c5e4bca498c44b261924b6021932a925707dc9594927889a4a7a127c239049d246e02392c691f3010c97348ed8e921dc21a4c23f069112b622784ac8c77188c31d4475889a11d223dc44d08f50e2e215838a84cb08ec132426184760982131c23b04c512a622784a886a308fc1a8434f847e0d3a1a5c23f0695239621392668873109c21c44618896118244ac04324d11176225845c88cb112c232453188a214c223bc44d08ed11e622684788a5b1144296453588a214d2297c4510a5d171631285c489e718a4279484d912a2132444c895111121de44a887683df23e40f7484591f2211245dc8f91175222e47c88e4905723e4415483b91f220ea009c88b00252196445886490b7222c42d48279116209a412c88b104921b6445886c902b23b440a48dd91da2372462c8ed1189234647688d09233246c48c48b9923622e2490c9331261238649988e0916b24cc45a488592662212431c93310c5240649d8900903324ec40c48839276220a437c93b10dd245e48b892091d7245c47548db922e236a43ec91710f923a649388e89183249c46048b1924e22c246bc92d11ad22fe49688be90f724b443d48fd925623f2405c92b1015232649588c88f9725043e5493d928a1f2a49cc93d0f9524164a187ca920724fc3e5490192721f2a32bc9010cad23fe47f865691fb23f432b4851920a195a427c9030cad07be42781ee909b21440f74849909a07ba40cc84903dd004e40c8012902b2054009480f901e004a405c80b00254eae02b8581274d0f9621483e487cf10a41f345c38c4a170a27ac62909e9129e22784a68957113c25544a5889e1292299c4510a654e262299388a6ff0aa49bf5377885e4dda9b4c2a926d1112611b8448a6bb090c9ae526b88a649aa9b3c45326cd4cc63179330a6a710bc9a9536588b24d929a3c3cd268d4c2e353930aa64708cc991530588ae4c12983c457260d4c4e3949312a5ef115c97b52bd88964af2975c22b25d54bee22b92faa5cb113497252f18c5a4bc2955c69325554a36306928c861b10cc186431388660c4a281c6310a050b2612282c8859b091416642cb848a0b2a9d4c45724d5173631685cca74f114c23644bd88ae12f225bc457096d12d622b84b489fb18c427e44fb8c6213ea280c6310a010e662188398873b10c41ce439f88620e7a1fcc42f07f10fce21783f287e310bc1f84279848609e213ac24304e909ee121827a859f0914167455188b215422a5c4590a9509ce12182728b3718bc2cd45998c5e16621cbc431072d0e6e218839aa51310bc9444361848e0d82168c24505a1122622a84888973115c25c44bb88ae12ea2a7c4590a9d165631785948b2f18bc2cb4443885a110a222c42d0889110621684408bab18b42ea45d18c5a17422e7c62d0b9d174e31685d28c8318ac320463f8c5618fa322c62b0c894e1e22a9386a6871a44984454988b2152233ac2452685009633a8024883f08a420f52b98c5e4ae2960c431258124a648e873a907324a441c430f84e609e4350830ea74b0c2c07580e3013d212e42581eea747049c956933100e54e860218462a73f)) (q (ReplayFast.packedGroup 6 0x1b49ae8c43005e198c0d682ce92d7198c32d86c9162d24e611980e3264602bca5594a10efe2a943f6896b154d1df63c184290fda2ca45c08baf27e21d0c3be4885910a24e2553c43d0466311c0719323015e52aca508245017a10b497c844908821f3c20d840f28de0b3c331865b0cda52bc9848aa716522e241088b8d0bfa2e92553c3b51fbd2a9621e94a128ea10b45528449154d2a9621e9323015e5284a3a83bb154a0b3c2079325154f0cb45e64aa5887a08cc62380e3264602bca5594a128ea198c32d86c904f24d74984801501aa106c9928d1b179a1aac801477f887a08cc0719323015e52aca509475085a1dfc58f896da64a11244b5c41b081e0eeca524849819606a4621477f865a1fb421e823301c64c8c05794ab060a528415c8c47085a2adc559932508920fec20d840f07762a3c33a8aa725162a9428184290f064fc43a18aad0efb221431494b2887b08cc62380e3264602bca5594a1017a51d442494bb079a0eec21e821728fe2ae455a896d12d61fbc2fb9481171a2a9c207840d24e20054018805100a609e455586f324361a5c28893cd246644a433f877d0efe093c42d8850a9031b84555547f846652ec1e68c47109251d4a58947f0dc65202a3fd4bb079a08cc623884928ea51fc59154b1887a085ca5d83bb079a08cc623884901c64c8c05794ab294202f4a3a832d16422c8c3fa85f7171a2b54207840d24e2011c02886f328fb400c14b9128962f4d749849002887b52ec1dd83cd0466311c42480e3264602bca5594a128ea52f421e8447083651f221ec43d162e0cb45914b17846610b458b947d865a2a7258bc7d30f9a02bc07180cb0de6310ca5881ab0352074c167947d0cb64c24a3f90030d562b5458b84030bba48c2801d003052a453aa5ed4bb07760f341198c471092038c99180af29565284a3a842d15722ad454780cb08362aac37984470be61b8462181a903a62a9c2019230a97708cc0719323015e52aca50824525f211043e7840f059e198c33694af25f952e67fa8fdea96f17dc5c654b58d1a118aa45c42d25da522c13c54b38dfa24e2a57c04700da52b49ae54a7881e19d420d823301c64c8c05794ab060a528428180d52516013ca45c16928d94f5601b824f25be021a623c3cf17a7201497c4b8d880a4f52424c5af17a6087499194a1057202f4623948b294e10345c6832d1091529e5b7832d1659522e11980e3264602bca5594a1081e11041dd80af295e49c60128233088e0914071842d188606b4017806d25f9311e11980e3264602bca5594a1085a032c20d9341088e0eec3e687d329624bf2424cb6f188e17dc9f881a110913fd61508293229d2e363f78b8d165a2f3c2fb86e327a93f7e7ef82a3052a445a7efcff5052e3f7a621c0250fa61f34938820d04f2310ca454bd3a94251d4a53841b26820f3c2d78bd2a9630094122806d26ba00bc33181a5059e310c1064bd39a3a0cb45e954a78466038c99180af29560c1412294a70776210497c84410f9e103c167866d295a52be02392fca95b4a3c0178355073552ae18887d1088e103c9f454a986b20fd2a53d3232942038c11994a7088e1f4418892fd085a1f4c0238025048a02bc036802f02564a2c40287cf28ea16bc2d285951a11529ea509323015e038c20793e9294b0b3c33182792947005406a54a181364bf2976c0af048a4bb2a4fc0af01a952767fb817f218d50ae10b942aa9370eb40b087430715526617882eb2051525e17882eb2035525683082e9223151de8a782e9212d04460888d190dd232b2a08d411241a1dac93254118ece1dbc9084c43848a0b04a0883f496db310c68d8b6d080a51daa49c5a70b5a3382a13c781284d524633a82450baa02dc0d782cf0cda00baa47c6e30f5952363c09362a917198c1675489834a0782a43c5af24f504ae097812b0419521629b859495432a842f985f715292a8657c85f51541520e0a6802ea9031b9457c547f8dd21b8c57a547d96420cb455b547ba7ae05a41b58196a8ef335c68b8d1b1a1a2db42e28caea8df038c119947728de1f0ca3cc3cb0fa24be2a3bd4751a36103c621878308362db40d083fb05720f9c4418d17125e1b8c3f694450f5551d620e9320a8df10b4a378a850466038c3e1830b0fa2111c97c841b28e70eec1879471802a007c06a546f86562f2aa36c3cd032551ae11586110c8151a6a348a850a0a2992a34c5130a12335aa33c42f03520832a32c6070c89518e0d483f6a8c314442858c8aa8a3514468b545fa8be345c544850d19b1517ea2f85170a1e335aa2fca850a162992a2ec70901de1402a1ac163286905de0bb820ca8b702bca2a5459844e515e072809b021d515636482cca8a70b3405980af02195146659850519b1513ea278a851512144452c544fa89e144c28b8cb2a89f345c28a8caea85706843c285df07ce2126a1581c6908303ac13883109073051c0ab802e8383011c06640f78a6e166207ac1a10852084c07b81c101ea03e44248839030d03de420883d1072206407b8186a86f1c24a1b544d8616080c1cf544b8d9e0b3aa24c7810f55511ea1581c4a88b51145b685fd195d51162fb85f316a5510e18582c1251d51061ae9384917322e447a543f8b4a31b2a1ec1750b3550ee43b893ca6c71fbc9b15439a70a0c42a1bc0ef062150d63a28388a867) (ReplayFast.packedGroup 6 0x10c426480a908c2225c47e880b068e0d146094d4180721a6402f84c908c2225c4508899101a20946a054e588f6538e2d38082a98700e434c805f1156208c44f847b010616842314d5f806e357a7bec6991ef952c601b8853049d4ad621784330da202ec1684f7d90aa24247acc70f0d613b8e21784331e8239447e1804505be3abc6af893109c613246df8f7d01624ad26afd4d911413506484847b0106169c3594bcd800e52ac217843108663b8c32c86790cb61974349868f04ea09ec13e805b003e008403682d106c235042338bcd1ca23f0c16f8eae979b10bc218836108660b445e68e111d120b7c7664bcd885e10c41b082050fc608fc38e859b26a2357c7ac8bcd0ab23d327acc767085e10cc168869929861acc7068927120d357e38e8f591c863e4c01b858f0ab2047c96c94b10a61249e34c844d101a23f449386c10d7a13ac25c8f769a8335ac6b28d4f1abe34cc69e8d410d7a113434c876704721c74a11d4230d65538635e88fca9871a6435989111f0f216ca634bcd9eb2389475d8f65006e1c743b3873b179a093a771c007086210cca7082731dc60274a614ee3800e10c421994e104e61f8ca5582050b363b8c3ea81f71f0e1d6c9539487a9aa3274a438aee9f0f1f8ca5582050b361f540fb8f8705561de4953927aa9c3001c0368f86a9bf535457794dd8b5e3272a6dc0fd14ad536642d824ea9af00649d354d58b1a49ec2d185a715e5534e14e824ea9a319941b054c3840a07dc0ca805729864e9a771c0071dc63e1aa67c5af19f152ce33e94b2a99b045409e54cb88f614c4a64c81311514fee34093fb049d531e01b824ea98b169468654c3840a07dca34c15903293e1ea5584949dc751a4a5582050faa07dc3f18433085a2c5c04d82ab013a3e1c953859b1dc61de43b794bf065e0c641998beaa983169c2d78a74a97f29e44fd85a5150952f633e87672699037631480dd03dd27ae4f583a713dd52ee1648e88a97305fc04154b38e3a3822a58c8d110b152be39188fca8d351a4a55c4310866522e353807904f551a63ea81f7254e522c3f18771092a2c5c04d82ab28d23bb6776876f0ed63ef2776ceed0ece3bdaa53c431086612d425b94a58cc6528600f827aa9171f9c10484310866140423f848104f5520636392f6a8ff1dc493d5473809e4dae0ed93b69d0706140414e798d3211d2738c5c725ed399e4198e5e9cc7077c2114e5f830204f2704c7670ae21cea60bc7670e752e260da87990845001e0038e09182e001c7048d7d27da2e2272dc5a70a61395e21784311b9704c439483609a731b1c3764c1785a6395a56bc76b0e752b263cc86ec85c331ec1d68c1c800f0b846be8e5728fe397c21787d508621f8c2168e79000e372c1b683751d061dcc72d8e630ed22cf41f08c1702a230dc1d2936a800f39c409a8e7905c235f472b947f1cbe081421787d503ee1f8c2198e830ee619f43b48e67000e34e40c9817d15920aec56b4007a8fe397c2198571086e398c1b48e5b0e3a51cc39d891d10ce001c73fc3a5062e0cbc51580971591399e74182e11afa395ca3f8e5f264e4d0c7338e7f008615e4a398e5b06d20b8c7314e719cf251fc72f87d50fc610b47388e830ee61c543b48c7aa51310bc219842d15a60aec55e4d7d885e10cc94442e1a8fe397c21787d50fc610cc2168d7d1d060b8473c87730ed230dc5f682bb1cae4fb41788e7e85c335f417083751b9600ec74183691cb651fc72f948128e61a0c73f93ed05ae395aa40ce8306ea15c46e542e19afa398c17c82e11cfe4fb472b547f86de398ca3f93ed05aa395a9f6c42f08664fb2a3fce6305de39faa39c71d022a4b7c1a6886b10ce20cc48e813d07661cea96fc3a7074a4b7aa37d38b02794b7e09e938b0e754ad636882d0a51302bc1645271808204f495a92d8a0071f543f1877898871a6499d4bd38e46047c2984bcd922e215a5c4ce7f05ee35f25c0c04d274d2c7e0ac8196962f10c4219806d04e52ae62148783120121be437888c955b0914121830c954f1e0c3d542138182084c0e34aa58fa24a9a4b6c1f5254925ae36486ec927305ac0ca48f5809600ba477c22f0881218e01b82990d16212604192df25b1210602e803901064c3c22f482983661e5c2e848198ffa1dd2403c0df01c200ba1f2c1a10f060f9211bc237100d1dfe10988ef11ea206441481b702011df61ec8bd28cdb0c449f487d12511112620682bb27e10096119842d01c64c8c01287c306161f4422392f908360f2ca3942fb8bee071a012c025087a51d43368110804b10f411980e3264602bca5594a1048a10b401282fb079a4be422484410f9e2f244ef840f059e198c32d86c9295e4c24a5c42fb804a10f4a50866d05f62f22336c23301c64c8c05794ab294210b44b642fba8ea4c8c1198c47087a009407180af29560964a5082b9017a10b468b8d1916361fac55383bb1856526c43888630cda103c22386f305f610344248b6a85f70bec14b92328cdb02bc15c80bd059e31044b58403052e0bea012c43d0466311c0719323015e52ac18294a105720914a3a842d004a0f3497c844908821f3c3e983fb0836103ca3782cf0cc6196c33686c9295e4c24a53948b108252e45c4877d1799009611980e3264602bca5594a10efe2a943f68aa7077610b449c844725fa00940578245008e))) (q (q (ReplayFast.packedGroup 6 0x36342b08ad685030dac1b38d330cd6395c6b589271a820a046f7876b1d1537be16d876b1dad0a06022800705023bda6a0c42f086653c2493ce571ad601140038d4105030a044934d6b8ada155c7cf4d4186ce34cc38c8ef70e760d9c72b8ef70ac23b9a36ec007050a35040228d6b06ce093c42a8909000e1a6c36e4de38ed21cea6b5cd411cae35ac6f78557008a001c1428d9da80a093a6b5cd41008a001c142824f1a9f216444f856f08c535066cb8007050a350412780411bba35f41b58e249a83215448480070d360a1435887151e5134f621784330d9253c2694c5bd0955349634c8be58e2a1ac2467c4ed2382233c9504bcd86320cbc5f548778d321ac23aec4ed14c51bee086871501fa298a35fc11702791096a7392d885bf076406a41ff822a045c7088e571c6904660228926800f2f34003811903fe52ac24942dd885e10c421982cb294a0b220ffc2a9162d04665e6811903fe1a0433f8e1e83ff3cd43468e4282332f3400382df03fe04649f682d31d4d0b4633186ec84eb242499d4119800e2f340ff823905be2f946b5844b008a0b4496c885310b2215440688671046227c48482dd08da154c2bc85730ac234a413a933b0d621d743b1872f11fa1bec08c805f29c90e2e2d3847a82330e8400394ab084a34949f68de31d2e0d9c1b886bf1d763c0c49e83e110ee0d3c1a58119071509d6a55843108661a5c34c827504f6378c7a983d1002a016c010815f010203e40ed8d9c9a5352ac21884330dba1a5c34c827b1dbe378c7a98f4d002a016c01088631cae05e41bc81dd02bd1b76776933a85bb0b7c0ff82d1086210cc6a094ab1a9e1d9c36e42d1886210cc13e829d04e609d458b8015003e1964331842f08660b4469e82db1a8e0b7437a8d29084203526b5cbcd27da0b4c7484be5800e2f340ff8d6b17c9389674882db1df935ae13e829d162e35aa5f2cbe5179a3d026afc2db1d212f9600394ab1eca001c5e682df03fe1a6402292d910b2227c231882310a620345f28431086635ac6a0c06d04f6196433186f09a6710bc218812506c12f9602f88ab0b4211ea1a2c33b064e2f920ffce1f1a82390c6af81ff295638941a28e151ca21da4621827d054a2c5c6994345a9560d142494ef18d8e4bea0ffce43121e227c7788dc5120e394440694ab1c4a1a6422587dd03fe10c4219856d08da118c22e8d33000200fc950806d068a11ec6bb827b1c2a163433294ed0ed24d5471585d5093633b2778c04308c615e47284d5fa956389434c844b086210cc2a98d5f04fa3bc4699806d068a09ec70a8f5f120e243c406889f08c6000401f8d7729da38ac7bb80431b893dde218843300da09ec3329277048610bc024814d005e0d84708823f015e383436088fd0e3a39427afcc430ed239426afc5531efa357c708817902b24e446e24ef18d32017c2a9844b08da225c406847b1132242445088250072538c6214d5f886210b41d183dd1c293506a558e251c8610c4219875b1a82400c1a283d31a6609cc13a8f7d0072005400f80210cc619947088d5f0aa6118c728889d0e3a3b2648b873a9abf10bc21982d11c1a08fc02f86990896357c44b880d08f211ec275858d09724d447158e350d8252ba6afc44b08da24c46af8e509acb15bc6e24d5f8ae615842bc8e3b1c6a37142a7815f0b8e076c71584cb1aed35063ea87e307ab0f543bc4c138af24e4236ec0450dba4b62455c05f01051b66020817d053221221a3c55308c50d161558b1685bf0b7ca778e1e85bf0d1ca5582df068a3894a5582eb1ebd0d1660983451c96011436c8d65162e0aac13e8ef125b21da436ec8551212310a36cc0450d321c7411f844b00be0a74a588d5f101a23f4231846108f215cc2b084eb093a3ea47cc8f770b8e529a1a2cc130d321c7411f844b085e10c421982eb0db234cc02f80390dba09f41398275003e198c1688e0d0d7a0d144278e2b11563ed425c46dd8d3208fc2258d411c564ad470686bd2986213a36cc7d50fc610cc2168b17055638543b9870f0ed2303463d809b06462a2216fc34705be390c76480451cae3df47c9827d25990b7e22594ab05be389475d8f5f0472011472b8f7d1e9a09f438d856125b2214c42c8857113e245c236893b0e7a53a436e88fc85bf0b7c72b8f7d04fa1b647258f99008a4b362b08927a80a4b6236ccf7d04fa395c34c844b085e10c421986d91c6a1c6c2b0892704f6198c3328361004e04941688dc51c1a010c11e86bd265e118a493c44b085e10c4219805b003e008403683611a6619ac23682d1112e383411e89269efb10bc218843304e609d401094d08db3011411c869908964b64966885910aa227c484846308c2310c358872f0db223f2766c05f02fa020a16fd4ab086210cc75a8ebb1c223b3402282df04e609f4127827d1ef90b7ea5d8663085e10cc00f82d105be3a22a5dc42f086210cc13d801f05be52ea1a3c347182553c605782d09827304c72154ed8cc61a5c97d8fb589d611e2609c2eb1f690d1e1a38c1329da53be1758f3aa9db52ac02282eb1aca3d7c58b82ab04fa3bc4127885512121dbc62154eb92121ac2a74d4ab086210cc34b869904f601b46a754e790b2227c2304c13886610b470f8e4b0e1e304c71584c91dc7313c18b8bf098274ad416c8e0c868f3b8c14e8e50868b1af4225823f085e) (ReplayFast.packedGroup 6 0x100461e4e638c5e18b40898117022a36b46c587290aa1396e317862d1cb5397e2bc8dc29cb7049c2a54e5786e60d946ba8dc31b16010c2bc89278e3a04542318897114222744338835124d394622c93129c77077430d4e3587060d3259ac6b1166a0202718c89912122284412869900be1ac419980809c5736849c38d7e9c3301140218d7b06ea35d270ac62d0c62384636384b49c1b18ac31687b70c2d310e33f862f0c62310c6d09387252635fa701c7210f060d3a6fcc22f07b64be26eec24304820ac26ecc41726a53756a0e86b09b9f0a8c7ac4dc583e24f1a6dfd4c1297d36e633e8e089b530f7c1674d9180ce098a694c0a5099e34a26c6c531001a11ea6c0c5230bae36026c3c7670b6136062e685bd099e32426bbc6c90de135c636384b89acb1cdc37086ac9abf1d9c3564d4f859a198c13b4d418da212ea69ec4dd14ad311614e94c6987f215c48b8e0898770e3413c480f90be203a61cc83502792f7e05c80bb07ed2f5e244806f092d2e2601380d4967f171c9b24995913e0114a5a4927922e0d3c47c82f5880a1cf2102c92705ea154c10281ff1d6a37741bf8115000e3d0438e827f17110bd610282f5124e365c6be8e9103fe3ad46ee811517ae30e459f8c3b1e821a2c2198995085e2f7c020800717120afc15e8c14987735f459bcb371d212e26020868b17124b6259fcd7d167e3a4261ccddd0ae23d025ebc71d1e81249e17a820503fe2f5c6b8856f1b7e07fc6c381150d1a01144938006982b08ec12e825f26292f5e5eb856f0ada380a5ebcd7d05a6373c6be8e89022a1a3402280071d5e249e38e8927171310bc216885910ae20cc48b813f17121cf259fc42f086210cc60a82bb17ad1f7608f87230a650bd610282f50fba3bf206ec0dd12091f766ec80450d1a353c6fc42f5840a1f7416d82f51b024fb46dc47dd840a1f7459f4c319afa3a4259fcb3f05ea3cea59fcd3d1abd1f763ee856f05b635f46e74b3785fe001a59ac32704c51f763468d8c840b07fc70f8d77040a1f7256bcc3f188a177c59f47dd9c222cd46e287dd1afa38323eece510ada1c743448e190fba10bc3ea83e115ae001408f8e35166e1cf4491889f08ca30c40ed815b0f7a30ea618ce1907c21f7421787d503ee30c42be8e3b0f7a191459f85f5188930c6003842f08660bfc5ef4b37885e10b43d28e3b03b615f459b840b18612b5e1f0871d069e219c48e873d0f321e9471d81db15ad2cd609a837e90db0d3c436885095af10bc2168ad7167e102459a4ad7885e10b4203840d187108160ff8e1f040a38547088ad7085e10b41b88dc51ca20454021871d1a82248c419813f036a35942114d418d12010c217842d0e7a1e646a084229acb394438e868900861e64053d3950e79018611d80a700c2004a56bc3711ac9081656b8204985b219c1a64ad78ada3942102c2050d123942140c115008604f498d834c840b38441028dc5000e0e14140811f1c6a38c456b8e5107421f540fb84310fc615f471d86450eea1dac31a8c2c850339440038385050130962e3948095af0e843ea84310fc639443ba876b18490a0638e834d10ce247456b4205826a0e841be41ff850208140ff8e509a8306d49cf4d33913e4af20ffc2811cae081475d8d771c3e07fc6998dc5085e10c41b081131c6a158438d82e385c61cec0218d41113a118a6a0c0431062204c72d813c85c7010c2b0939483ff395c71a85610e3619ac32e8d411c1a0b8c72581ff1b221cf448e88c90a6616ec97b8e2b0b7a38ec37a87b705aa38626c8c66b0cba2b220ffc1ff1b8a0dac70c866b1a820b5470642e38cd635047068d9103fe0b8a6c8c66b1a8238346c882e39b8a0dac1718e189b2319ac72b8e350ac21c6c6c889230e7a1e646d44d918e3636426d4c42f085a1e8c3d08e191cc638ea6c8c56311a2227c29992bd0b76132497b8e2a840b08141b68ebb1cae0da41b28e5f1b223b646ea8ee71dae010c2bc93951ad5364672f8369040a0db475d8e571b22365c77e8d7d1dbd36466c88d711bb235f416a8dce9b2336a473f81170af2010c7338d909cff35f416c82ef1d19399e6b58e67124536a66d48f091afa0b547504e5f86d236fc78d8d7d1cbd351e0be8b84840b0a0474b8ef7040a36e41b48f151afa0b5475542059d7608141b48d9127da0b546c04abb8ee61da459e4205a7da395c21787d50fc610b41b6836906ca08146e78ea11d163a340218abb25761dcc753876926ad2aee08b871b0af220b441888c9113a14cc95e85bb29023a6c25f8e9c840b081416a8ed6840b4d0c16a8dd91e12010c2bc871b022e3764003820503ee10c421982ff1cfe064c6a3817d25124b7c55d4e7f8faa10c43f18433085a1dcc787876917da39fc5ed4ebb85023aec34486831c3e3bde79d836927da3bf476fc2d51d213aee1408f410d0a3a5e7288fc306d24fb478d8e5f85aa3aba140c2810d1a1a2c7a04e438ab6397a6fcce4325b137be013801901a1363672181188dbb006401380ce850337bc14086dd1c8637e40228e571f263ef46c692d89c8709fc0034e2582262e126f7c6dd1e69363638d8565022e214c42c8857119220cc48b8531027a169c39d4d6b8aca1c6c96142819a6619ac1b582811b2e3bf46a08d5e8503001c0228281124a216c493c27f25b10a061b38d330e32395c1408da91b7e)) (q (ReplayFast.packedGroup 6 0x81c31781f90c5a4c4c7a98ecb1bfa08fc38e81150b12154c2bd8fa7032a13344a1848b123a248c7ae88a311fa20cc238800902791626316862f0a96152432e94d6807b00f475581591f8216247d38e471e721a2401e85530c5e18b46fe8e9b08b24c4c9c88eca9d3716247d38e470b0e00f2723c03d1f723c442bd8d819dee3e5a2c4ce191eea3aac103862b03f218c42c48f391b0206542458f891eba38ee260863509da321a6c0c5891e7238647ba81c31ea63e5c2de8f5909823e222c4c5d7007a38647ba8eab08b6131c0ac8f391f82154c317862d1bfa162402192bd08b24c4c4508ecb106a533201ec03d1b6a3ee4317862d1b023e5c22c93131cb6152c2a48ecb1bfa006408987190cba3f0471d8fa70aee4e9c79c8689170938ee315862d28363d7c30b86191e721e640da86890e7a4e2c47c4d81807a36d47dc862b0c5a3f0438d8d811f4e506c30b86191e721e640da81db0d1215846fe80431d3605026c0cfc11c323dd40e185bd0abe3e62179c50b19d500f67dc8fc11b023e9c7a68f931cb63e5c7888f390ac238647ba8f9f1c8e1a2c01e82f31c753c4634793aa9c77132c23242f38d16396c7cb871b0c5618b444e89170e7a0bcc3cc8e3b1e213e7e72d8f970e3638647ba8eab0c5618b402a93891e72132c01f86890ac2119444e89170e7a1e640a8861a9f3318ac3168ce90fa61f843b885a319d93e4e7a68f7d82b23aaa7a6cfc10c5e18b46fe803b1e9a3d7c7bb8f7d08b24c4c2bd8ecb1e72045461c92bc9efb3ddc7cb85871def3aac0e1820703f23bdc0ca4f77817a383631581f9040218b430c8e0d03c13d7e317862d0aa615e42b28f391f2e4e2400c854a9e9b38647ba84c51f1136066c0803b007e37f47af8f389b033f047558f4d1ebe36047cb8f6582b2396a6c0c5d70a46160c70c8f751f823ce42b98d809ebf38647ba84cf03863d4c7cb85bd1eb136063ed8d809eb31f4c31587e10c5a1dc4652862d0b4632a27a9c57f1cb53d366fe8f531e723d341748e469ea715dc0dd8e191eea133c49692bd1d96228475088351f2e045c09c4f4d9d56081c0fc932707a2065a794c62f0c5a18c425b84b5004e19ac2a84c399872228278dc0f324cd3c561ba87be9e1f160430c4f098c5a18c4781c0bb0da212f277bc58f09163d72773ce151f713b5e3cc861c962b18ac3168a9909362c5254cc62b0c622a62755ceab1f113aee3168631096e12d400b865b274d3aae3158eab1d5e2bcc2838b1a9d5f14142858af49d5718ac3188aff15d72bac2888b009d4f245c39b4a9995fe168c5814a978c5a18c454a8a9909362a5a750c62f0c5a394274ec4e108c92c5658a85a316313a6e9c5873c9d2f1f6c3e987b89d1307e4100862d1632177c2ec8a9f161610840ad81e49caf17742ed8af895871f6c3e984210f79070e0e18ac29c3318b43189307102e38546da8ea905ca3ee258fc20703f202640cd45ed8c5e18b43158cf90c62331464e93071c31070e2f6820703f2070c58f4d7b8c5e18b464d85dd194517b6315862f0c5a3a2474b8fa70bda33e42f08c9c8bdb3e9c317862d0bda176464d4b0d8c5e18c46bd8e57198e2c342868a769d2f3a240e182070c5618b430b861915862d5c79c8f89087a4dec746c7db0fa64eac0ee868f0f753a26315862f0c6232e46708e89191d2d5e7468b571bf93a3672d8e969d17235c44c4e7f8c5e18c465c850d14d1144e3168631260e38546da84e31f7110f6315862f0c6210f453a8a530a0a297221ec62f0c6210f42868513190510f6315862f0c6233142848c9c838718ac31786311d16070c7c48a4f198a143c53a41c3887a03cc0e180991ac618b4317820703f218c40ca8e7f1e72124c01c93871cfa017403f882511423a3472d8cdf1d2f155c7cb4e8d8aa6118c3448fc09cff18bc316862b19f2326c3e987e10ee249b466f81530b022d8c2fa8fa6838710f4103862b0c5e07e431686310386331464e849b1eea4c1c25a8e15013236d432d8fb909ca138c73f8fa683873a2c31786310386142c2888c82838710f410381f90132070c0ca4b578af23f020e1c43d1d161fe4317862d0c623a349838f7516ae126c0e185d90bbe323c0a98b4a838718c431693071eea2d5c24d80bd026a18bc7d381db03862d2a5abc0bd026a18bc3188c830bb63e9c0ed8b570387068c0e14e8d961a10f2745c62b0c5e18c467f8cc7193e3a262828f889cff3ce49d58194961b082c0fc8b0c9caf082c31781f90c62142c28b8b0d14b935ee105862b0c5e07e43188cc519fe143c53a8b0d81320422561c6310c5e2bec3168b0d15de39fc72b849b1b6a3ee47ba82e5102e3aa221ec62f162218bc6bd8ab10c562c3c3f2820b06720c8419b89f515862b7c21e87c29caf18c43178afb0c5a2c3470a8e569af718bc3f2820b162239fc6da8d7b1ac60aac1888ac3064a0f2c56f4e7f8c6218bc57d862d161a4c1c72bcaef1c33126c7ba4d7b817a082c31781f900f6041c07c89f49887154c2ab8e5b1b5904fe09f8db50cfe370c2b687671b1e4e5c0228e191af6310c6ca4d8f8c5e18b438c871b1b5a362e0938550988719fc72b836d1b1e362c150871d18861cec731c917121904fe6da867f1aea010c2b784631142227444c8835122e24246e1876718860a846c794b31b161d9c73183630e7e04fc2068d949ccf) (q (ReplayFast.packedGroup 6 0x32ba2e0c62f0c621a6c34c8e6f270e3d222dfc6550c9a36322b9c62f0c621a6c34c852b9cd64e1c7914033838600243e987e10ee214ac7938f450ad21d9c01985731cd616fc73582070c5618bc3f0862d19da33f468689db0b0616949898b191d720e7c0c78c29070a3b722dfc69b04761d9c2b4867d089e16f47978e5b12862a6438c85be8ae73d143b385690cfa113c317862d0c624e1c79186990ae616f479784592626396c4a18eb915321c6411f85bf91fa24a22b9c2070c5618bc3f0862d19da33f468689db0b0616949898943163219940c7809d07364d72239c5c10b7e4c32019c0091e8a15a43f087d30ee218bc3188d4d006611cc7359387092511ce7a287670cfa1a6c148805d0d66243c4868823122e020c2f684730b0514ae3f087d30ee2070c0048a6b0ece15cc2954a6b801229ac34d86990ef529ae00485671f021f843e987710a5629ac4a1866516b6337e237848c96b718bc3188bd71ed129ae315862f0c5a160c7d185bd19d2168c66f4573807e19fc315862d0c9e1a6c34c877b14d615cc2c18e9d19da33cc44e85dd1d4d29ae01f8e5b0aa64e4c74e477b8c5e18c474393871ed114ae270803f0cfe112c317862d0a563e042b38e9d112e228c3bd8a6b08b24c4c72d8ed5047e23f46548a998c5618bc31884a119ae33242ef85a516b6054c54c4a6b8c5a160c7d185bd19d9250e317862d1b151dee317862d0caa1c646948d8b1f4514ae01f867f0c5618b42b98e9d113a245c295858319da33cc2ee873e8a5715cc33f84738c5e18b409385510e321cea0e1c0090c5e18b47b88fb1014a19f40e1855308e614ac799877b1f2211649898ec70e3a1d9c9cb477b9ee202940e180091f6211cc3bd852b80123ec433e87d30fc23d4c7c887710ece22c4227862b0c5e18b431888e70b1e3d5c9c3848b1cee357411d805d05221acc483890f1016208c29594c50105239e317862d0c62238e67e8cc909363282239c55311620004002803f00663ccc6ae8f5309163e447ab871b0b1e532a0e1cfb11ee2002472d8f9108e600fc0e18f3288e73ec472d8f910e36002433e8f71014a239c471893b1e661584265862f0c5a18c46478c911902119429584a108e6225a49dc0572711239e72d8f911f5a13447d880090fa61f843b885590ece325a0e1c5590385238e11c823f1c7e0db476348b18c5e18c434d86990bcb39dc9c38f5688e7228c22784a9101623f402d847311610bce315862d0bca238a0e1cf85014a113c317863105e6239c0e18f5691cf3e1405e820b0c5e07e43168631270e122c73b81091aba08ec02e82911cfe00cc07d808114d62074295880a85e73e1405e820b0c5618bc0fc8ce10b1e3d5c245810905e63572471c5f1194922c634b93191ead22263168631260d21363d38ca28bdb14a4315862f19ca169467945298c5618bc289c5af29250bce07d8a6c8387163c2768cb882af019c34e84788013002479c81c30a263dd425f8f8880133e240e180091b6a131426e82f28013070c00487d30c5e1f843168631260e3dd426184c11f723e9ca0d857b0a521dc40ab8f971ac6126c2458f5d0b1e17b42bac5af199114a600485810a5115762a585490042199498c452982fe37f2255c1b51dad070e25580090c5618bc0e144ab801205e43e9862b0c5e1f84a3f42f39dce3dd20e1c5a729b9018638e88350d12112c47c81150e7a1cec10881a31c060d3c1a685eb0b8610140b088e311ce21cc444884d293601849f8415780121f4c315862f0fc218b43b8803d298a33f201ec62b0c5e18b42d394ce801338647ba803d0d76002479c84c902ae3e9c0e18f970b7a15741798fc10e3614cc0078005095622b449d42f389921aec46688131162227425580031275070e0ab8fa7007a38647ba80091e721324317862d08b24c4c76581c31bfa010c2ba8115187224ea0e1cf651d55055e17981571f2e15f46878dfc82af38647ba852901523aa412280a51b6a028400582f3007a002479c868509923aac0e189431bfa054c0ab858f1eba115441c806f1ac63c6c06749438a52003c0018943114220d41798553027933be32d82ce8a53250c44b88a305e6154c01e8e191eea002479c84c90d7612ac6778dfd1a1e14a47cb4d0f80123ce40218943114220d417985530c5e18b422c9313299a3b2a294c5291f1133be7be82f296af01bc98c494385e6154c01e80091e721a1470c8f750b13132422e42f3807a002479c86850c5e18b47c4858905e6250c2948f971cb6152c7128dfc8a5300f40048f390d0a38647ba84c9038614ac2948b571ac633bc44b845c99df00f40048f390d0a38647ba84c90d76113c3178631114612a42768f5d270e01bc73e931904761a5c47e4b57807a002479c86851c323dd426486bb089e18bc31880391262225c45184a909da3d749c38e7d0476017440549438b1200f470c8f750c62128c3888cbe8b1300245ab8f38801318ac31689430012185c30c8e8d0b11157e3ed87d30c5618b430b861903be1eea179c6310c5a32ec3158ce905e63e22004c94300123e5c7e0803d0daa38647ba87db0fa618b47d387b90abe16f43d08cee928700247cb8fc1007a1b5470c8f7503861f6c3e9862b0fc218b43b885890b023e9c3dc85bd0f4234542d18d0e8b133604004c03d1f821a0c2298e191eea1aec2278eab0386) (ReplayFast.packedGroup 6 0x11141fb8b3c8f4f16fc0288109049200243e9862b03f208043f0862d14aa076c3d38e151e220dd41b683730c32187406a8d630ee6376422285530f32007c0578a6b167a37f47858e8f1e0e1c6c39f8451047a1b0448e88fd0d2e1a6498c8f048f4f04242df81db0fb61f4c315862d1b16187232bc9070d5916fe084803300121f4c3f08d750f4e36f433d86571b42370c6c789bd0ee21d9c38785be937b370c00486571b4229546d687d30c5e1f843b887670b1e24f62ac8ce48caf1e9c6de80091b8618c431793871afe24f433d8a551b5a11446c785590cae24744de87670e6d26f6315862d0f321e8c30d81dd1b2924f634d867b14aa36b422885530b02366c6e187671b1e195c44b8907123a359422e46578d3608ec33d88fd0cae1aec6c28f091b4916fe34c8a551b5a114431785530b1e1ab44e98907101a23242df88fc8f4f04fc7888d9a8caf08f433d94e082131f6c3e981090cae3c543d3486d8d360bfc1c282608f4f195c084886d127a3f1c7d887a71bcd24f649e87a10f4a391a49ecfad0f460dd4786486d8cae04243e980090fc20dcc3b981f90fa64be4436870f1f8e3bd43b4833118fd21b649e862b0c5a344c4368d18927b3eb47d88eeb0e1e1da468e486d8bb64cd232bc109006600243ed87d30c5e18b43188d75153238046fb867b1c0e1ee43d093071bd6113c35d84cd137a26fc65585bd1be64c4c6e9871d0cae24546944109806604243168d75290237ac0288df700121f4c3f08e0710da0da41b78dd31bae1dcc11f871d127a1084379493d8ed219f42278a990c5603549b69445015e49e46e889f1123921b601981091c0e35d40288df70fb607e410081e51bb603540578dd107ee24f44368dd2928b176c68a493d9c0e00243ed87d303f208043f0836906ca07946ed83f71bae111455d486d8fb61f4c31581f9040218b41fd87a507c207943de8ad683cf047c391886c82130dd43ed87d30f7a1bca019c0331c2a00cc7848109127a3742084c10905d200cc78481e705ca383a0f3c10900663c240f3894505ca3a524a2c009006604244a28b5b14aa3c2449e8d810aae3a8a6c0cf091b023ac236bc6d70d59360633d803f09c6118444e89171e1218ac31687670e6e1e8c3cc8e8f03ba187249ec2e50211211e423893c96b729545ad871b0e460db476a4b5b9e120b94751494583ce00247848b5b05ca3a5401f8ea509ca19ec2b38461113a245c4a28eb10f421cda4a2c71912863a8c38d894496b700243b38f09128b0b9475841e7817a00243e987e11d7616043b889451f6213940f38fb10c5618bc1008b5b24f64f0c0e149459d7602f400481e70fc21f4c3b887db0b021ee4004820b0c5607e4318810d28be3e143d0870f1a39079e1b98a6a82130ba401980bd0012380472781090cfe079c79f4109801200cc70082e91c9e3ca47ce8f091d5a251405e862d0c6212d435c81e71e7e00fc084889708c615847e34109847a04220f3c62d0c6212d432d8f0927563eb475687db0fa618ac0fc82010c5a3f1c3dc837506da0fdc78c81e71da20f843d28ad6928b18bc318869b0d323602084c45111fa1c6c7e3403385d200cc0848945007e37347888e249b9b00fc01882f11b99380e34993669b9b373472749458066042452a800905e2380c4a28f9d1c9e1c6c02a85591cfe373679f85811b9939fe3b3867d272d391e1ba8f18928b00cc0848a550c5618b44a282ed1c3a07743db861c928b1f6c10087e100aa0dd434880d706da0fd4395894505da0b5c74749458fca082c36482cb128a09ac1884e259c460dd41768f009c33047c1a7415789da055a701c10905da37f672a8de786ea3c7a6e6c693274d36d60da87990c35363634d805d0522098a6c5c3750f7536067b193871d01358e33f867d1e89343e36482ce94ab15f472d49f18d8223f2494c69b0d321bee70593871c5104266f581091bda13b46f680bd0012082c0fc86310df5149e00487d30c5618bc3f08e070ee21d9c93d41099bd602f410582070c5607e46f385271bc2122c69881951bda042407d84c513e210f42d28a54909f2a64703871b0ece508a293c0331bd624a4318862f1bce4e1c6e6823b089e002454c867f007e132c6b18461113e3ddc70086bb109e1c642a48df30a4e343a6b1c0091bce37ac265803f0cfe18c431793871b9a2a642a984651132242414592971c0d34a638786ea9a1f37ac00486310c5e379c9c38dcd04762a64265803f0cfe119444f844f109e226c48a889912121c3c37586ad0e5a381a614c009040e1f4c315862f03f21f843168c289253379c00482070fa618ac31781f90fc218b44948de1091630a60ca8e070ee21d9c6868cfd0b4a2c62494ce07014a132c01f80090cfe118444b88a3094e22644848a990fa618ac3f0862d0ece1dc43568d0d0a1637b2019c0bd03f208040198df71bd6078c4944a998c5e18c434d86991b9a4e1c6f34929899e381c00487d30c561f843b8876716b6070e5a985df195d00ce0e1803312522a642678f530fa61f84316877102a630a42de855519d930a67d18569192d054e315862f16b649ec65781530bbe2d4a5adc62d19512a660e180331252133c7a980090ece18ac3168fa30b7a3294317862d0b46326a535c7670ede3bea494c0091f02276c3b3892893b71f4c3f08770925318ac7b584db0c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x198c0a985c115ae00cc13a8abb0092250c2228b5b1e92114447e86c11d3202bc0178113024a2da44274ad788ca38a43bd80410cfa0a5c61f92d88b83241c14b867d02a64a5a232ce6d03ce1964154804b01ad079e5ab8e6d03ce213c75085c116b619442328e2902120aa43bd876915ae4c9c7914ad78e3619fc0218563272d11960f3884f16ae119474c8cdd04ea0dac56b446583ce213c2e0865105361a047508b5b16ae39b4036824319ba00cc13a8abb00920494057802f08a63c8c02292d910b2227c689855708c9344e7848f49097e3d2a66ec1e7109e3a845ad85c10ca2010414d868125b221644198573822e390a0f3cb571cda01b43f2820b040e1f8419f81e7073609e413d85730f852da67848f49089e02bc58cc867047e23f41a786b91b5115ce73682a906fa0de409a8033157602bc0ec809b0381079e5ab8e6d1532079c3bd867d1cda1c742b98867123a3822494c681052e1ce49fc92d883cf00cc0848abb1c52079c1758f628b832d5c2e048b18f8609ea427c62f0c6233722f6c29d25b115ce1c1838d1d7e04541a645338086118c44b8867022a0d34a4d8b8482a71a6434d89290ef6054c2b98d3b1b020424427415382a61a6434d877b0ece1f843e98771125214cc2f6810904ea213c45883d102b2063c5dd829d0ca522c65858581116117b60a986990d361dec3b387e10fa61dc449485330d2e04d42f68b69116215ec58548b18c5a2c643158b1d11623a2472b4b69840e07e40ca83d1077e122c9ae8e6c8bdb054c34c869b0ef61d9c49486490c9e1cec49188330a662d6c08b90b71a2604f4329884f00761a4c15693091575054e3f087d30ee224a429986990d361a5c2f68d6302a604d40bf8d510b0e194c24585c19cda0aac0368c3a82a71a6c34c8d6316b61f843e98771125217b43bd87670a661f6c3168033021209d455d884f06e2056c6c085730b02222445887bd0b8216f40a98b690bfa34526c0c7670c92193c58a4d638d321a6c3bd876712521924327862f0c5a11649898d51021209d44278f53162a15ca6a8c6990d361dec3b389290c92193c39d891d10ce14cc34b817f0ca634ec2b9848b1cda3afc54c81151c6934ee3b386490c9e4b72689c041027925e60ed861892531a6434d877b0d321a6c2ac85690ae22d6c4588a5504e914ce34c869b1a262d6c29985590ef514ce34d86991a262d6c32889790212213c14d827500662aec324864f0c5618b46948573111217043bd8929123a2494464885b25b2001429985bd1162076c7874d29808a3672689c9790212213c13a869b0d3219443b786490c9e3d4c72d877b0ae6154c58ac045272d25e634d86990ca21dbc3f087d30ef2081c31781f90c5a18c409a8181032e25e458a8117022a2d6c9898cdd9d7e4e1c72e4b15840e07e409a81970d321a6c32881810fc21f4c3bc876f0c562c743178b130b3a18b4324864f0c62535458a85c1260e2aec3bd803b185351bc7044b5b8c5e18c473a93871ea12c7e4088082925319243278de28ca718bc3188d51270e34ea328c62f0c623b849c38e6083cf18b4a408275009e194449487db04022d6c004877b0cfa0424317863103ce4e1c7148f491d7e3a6411c844f0e3a1b0447f89090e723d2a0f3c00902121dec329867d04ea382c7378e6d1cba396411c844f26321b0433289431cea079c1f083711cc9194e33e862f0c622c7c9c3806d1c523d2475f8e991aa208e4227871d0d820a743294b1f8cfa382c7378e6d1cba396411c844f00de1c7436089bf1a76194e7c388508ca324a413a81090066002431686970ca61944324869b0d32213c55d94810b822c7c7368e5d2632016c00f806f137e34ec01b94c710a62164411889f010203cc6148e590152202c08f8e751ea6396c1a385729853013c3ed82010d920b3c95781d907e92c7e02780090fb618bc1008631270e2c7c5adc6c9015e0b3c16f83f4963f1a6474c837115af0b6c7824abb8c5e18c47154a9985564d724f8c26313a74a5440e49bf850a0a7469d492986ce09d2427c62f0c6224a2424c0af05991e9e02e88488b7f163c67e413f827e366a293c297001109d670389bf0c5a00cc6ba82751c0252046f5844f001204246e4868104722a646f685271bc21a3c2df88ff12121ce6340829717c916fe13a8e010d721bc2293c62d290237ac3408045097e1184450885b052e4b62222c62d0c6202c425e427582120bac6e441098f4e16fc028810900121f6c100862d0c62381c33e8445260e37ac22787391c024d0c1b783cb06ca0f4415683d31bb6374c1fa8d31047e09d46f09389109e30a424f852684eb09f470380390ece26fc33e862b0c5a4e5c59e855304ea185a39cc6d50f4e18c42df862d1c0e4c1c6f5844500121f4c3f087710ece0dbc39c49bf8c5e18b438d871d137b37cc7288dd2888b00243d385bf02121f4c3f087731c0e375c3b4867d00a218ac317862d0c624c1c6f5844f088a380435d873903be186406980d5015e374411e884f1bc2132458f927a909f15ec9938df304fa213a39cce011c0e1f6c3e9862d0c62376c3dd87a319ba345424d8cb6888b381c6eb876900a24d0c13e844503be0dec7508df30e3609d437946af8e76398c35742758cfa2a643cc86150e72506c48f82751bc111163ed87d30c5607e4100862d0c3a03543db80af1bb6) (ReplayFast.packedGroup 6 0x1a548a9805301aa03449c781a9044e3a741fa946706621c4c19f838f02e62e7c5bf8b950f3a1d14a1d94349d37011c0684e87844e0782299c7d90fa21a4c3dd8e870e2a14cc766828b05463aec1778e9a9d770ca41958c4f263e295a74dc65b0cb2135426e84c31ff245c48328ecb242514ce74387150fb21f443dd83730d26196c2998e7305160a8c17682d506ca3a9c75d82d50cb6196473a92571fe246fc74d93cf097e1c2497d91c48a671c541b986930cf2486c91b90cf008615e4299846322ee226434d828b29d53a1e75f82ef1d7e1c3c3ec87d10f763b341458e8722e53b365d386e917a13b2e9e7870925f53afe3ec87d10f76196c91482ed05aa39cc196828b06ca3a9c7438ebba07235448ad4e879cea39aa739c7d11ce63a1c755c3651d4d3a1e3ec87d11d1206a47434e739cda2f442018b8a9cdb0cc4744938f173e100c5c345338d26486c1b990cf008619e491b857908c6227448b889710ce3c5c78986f904b239cc73691db0e3a04542994ea9808615e438e92f28ec71a6c3588907121e4a5444f92a308c114ce979834f069a1cf43b187430a661e0ca1d4ea78fb21f441fa81f10352111c751ce9d065231f42068b449d3b2f442048b9a9d3742f48e991bf234a4af438e8115112e22844338835069e100447c4e738cb60d947394e999d320bbc176902a9d33407417891289ceb196c32c8e749d1b2f442068b2a9d130cc41998e89088e08cc50e840d13fd3a265cf840d164d3a1e1b283f49d03089c0834e7f98760e0c8ed8b69822a2da273ec30510912cd602e88971142226494a882512122cd273bd06b05e248a25efc7d917be0fcc1fa82cd03661c246ce4e75860a09dc00f82cc9ce71f641f983f5060a02dc1664e6f860a0b2a0c8c191013d39b632e8659071a30ec01083609cd739ac17782d5239139ae91482d9236d399603992ce9a8f19fc6a34e63848e500a730c027256119c63a786709bc719f46f1486d851621b2694c67f1a51373e33d8dce9cbb1774a464e5ba93251da72cc7ed291d0bee10b82fa9caf0efca3d4b17962e4a7a6fec3191bf9391e2b68dd28b131a142c44b1da6ea2c7266ec5df19b9390e02092d89c7719fc9d04e0d845e51b26c7c68d1c1905c60b88d8e85e717ec17943e5880a0f9271ac22b28c938ae10b93f48f1308c43c4493f889624fa236c44b08d923963fd88e49c5320049a34e258c5a4a32427c84f1cf9383602284609c17471c17f918a9c1307c40fe810c90570b9c16991b6843f142406d821f0fe220ac0804dfd862a252a6fcc67f126137ce02993b69bcf3f7c14982a11fc9376e330865f0cb2011c03780d501a2122408281032605374e34484629ba3171c25d4069815e01a403692b327d20b22338c6730ce205cc01784850b3537363ab943c9b5b1d0c1c44da9815e02ac3e148b98c7622e427a41ab835617426d0c22b0c81367636584bc9b1f09b41ce4d8b853e3f7a6c2c22701c208326c0c69b04c535fe31880e504191bde0fd86f69a031d6ca6f4b1da4fe2c7493f85a11a01358e38086768def089c0f186f70192059a6a8c0af059d34ee3e887d90f711ff63fe87709a2b20146fc4d13846a0432676c3f503f60e5a66ec1a3042e071a644c21527ed30fe2618c2989da32225d7cf811e123ac25b4c71d06992d8e317862d0bea177c64d45db8c5618bc3168b4b16c6176c5b24b15919214c256bc58f17a52aee02092b725b127361f4839a91cf0a5c71c484f83ce11bc2468ad71cde079c3e987e1157635fc4e68e770ee2213c473855fa836157a4e6cad71cde27340f34abb95ae39bc0f38abb139a39da54bc17f152d2aee0198135017a2b5c73781e70fa61f8455d8e811c1a1dc442788e6957700cc2ae8ad71cde13440f387d30fc21dc44278c9711cf15ec55d88e695af3c2472c8e151d0222241728d7e9577163c73a49cd8c5618c471d8e729287045438e939b2965213e3b38e868d83141c5d7455d8aba17b62b785711e8915762a9855d0cba1a4c2a4884f0aba154c32e85490d821a3c2af855b139915762a9855d009a4e2493589430bda15c46e182f71f8d27366d682f71f39250e2ae85711d0e0aa499345ed8ae239522aec55303ce18bc316855d24d617b4a6b854a8bdb17b46ac85651add17b609a8fd70bda213e2ad8e388bdb1a0414e817f1156207c42a85ec8d8315ac2ad8f908ccf00d4766455d8aa64d9a232c1e10f76186a0f3c1e70cfa1dea0f3c84f08a61dec232855d0aa61b0437d81090cce079c329803502fe30a2427c52b0aba154c0f386530d821bec084866702fe2e122aec6c10df6380c2ae81e7092515763bd855d16b61b0437d81090aca15745ad81e70ca60a8c427455d8c5e18b42ae484f88a21d9c22a84650c6218bc9c387d30fc21dc40a986b30c6233043168ced139a079c3298153120e243c47e889f094211b47378ebb0a551bee31786310df51b060f38653006e1a042f6877b03ce194c14e868102a6215448492968a5718bc318852a8ccf045c08a866716b61ca442746678c5e18b408981170aa22d6a2e0c1530e7108e60ec93c483cf079c333862f0c621dec33e846504724e1c2458e6b0ece15b42e0813502122c5470545c18ef615b423292dd04e91196317862d0e361c745ad9313109d08e62328e29047239b4036877b0cfa079c33486670cca)) (q (ReplayFast.packedGroup 6 0x3d767ae8f9786620c6c1968b7092333e5c48c8fdd0f3e3a243e887df0d2a119c3b883d121b33df45908cf50b56345a85bcc4f18ea141462c4f3395ce31dc2d58c648f4b3ccc3d24fdd9f2e09547ee90b71eba10ec74650b79fba3e5c48c80e31f3d400e3ec87d117362f245d388e50ff6088c44988f70c76175c2f987b917a13e7e74487d10fbe042c24b810f08d6119c11682270ee203540578f9f1efa2f3a7f2c505174d3e7e7cf82a31f833f048a74f5d9eba2e6c18b8b7a9fc701e413b4fdd92321e7a7d3d30f010d3c6603a8f189f2f24647ee8fa7079624647ee879f1f2e1f443ef92a7092e08c423389f90ee229bc2d68a889f2f24647ee8fa705661e7c5e687090cb63e247cb4fa78f3e3e9a7efc5af13f13e9e7bb870914c60bf43af864715063e4c7d34fdd92323f741e589191fba0acc3cf8bcd060a3e7c07f8f869fbb0cac3cf875f1eee1c245d8832b0632191c5e4850d1f4d3f5e4f485af144d3f0e88282d720553f0616c91029f7b45047c382f11aa240927dcc2d9220d3ed60688ef581ce3bd27d9cbb9065629ba7d4c41b01a53e9e32d86791fc644fc7cb90ed0546217634d8d8d10ba1ac27cfcfe705b23f727ccc2f105b2405a7cbd1411f0e0bc41828849204921be3fb821b10dd3e267c48a6315063e4e2828a569f130cbc62c850d18e93e1e8a082d921f934ce3ec87d11a653df67be8b1b0b522c227bec5af0b5a33c277bc1fd1dee0c2a7bbcf7714320c545144f7786320cac5bd4f7593f20c645634f659eca080ca214f658fce1f943ef820d28820e7a7b1cc6318e2178c63e4f5f98ea0c5c6054bcd979a292418b8a289ebb0ca418a8bea8ebf1d7c4a08a189eb31a4c24b4f1b8e121f9c3f2848900e6007c78d4f518e1e490a7a6cf511e9927c64f880809ea31c5438890dc9e9b436438790d69e731c2c072810d08361a546f9848b09f901a63f387e5008e027c03493a49e6709ec00a80751e1e35fa746c65b0cb23a3278dc07727d24b2c1854f19872209e278ac7d90fca1f446e68b169e1f02b40e880d490df526c43784389e174aac3b491529e0b1f443ef87749d1308d432d865904ae3a223cfcb7f0f3e453a77bc3eb016e4fa25bfc70f16fd3bd6057830a9d5707d40eb92af06153a9e11480d28f4b1e9474ec203020d3a3697e8e89821e39ce072870a9cdb4d2c0404d338c1e1ee2676c23325f12f7e7fb80f920c124661b782548f97077c06943ab8fa21f7c3b8438f85464cca12ac25507560e3c177912705b20bbc17887d10886196c3ec87df0ee647a483891b91aa202bc166830522ea0a1c3e5891904a6376c1d38b8306a633b248cc25317351f2e1778711244d1e9632d86590fce37140838d7f01c61c2a1c7c2ef071d1e7e388913e871f0e3c893471780721c5a3ced32f25791d7e197832b17351c5e040930f12610e3e349865b06e60bc417782d920e248d490c90cd237235441b283df23b22f7c38e811524420d3c264838e8a9b06a41fa43efa77a0c2a1d5c25524660fbc8a78253241a10dc3ef87d10ee649947d98fb708861f643dd865b0df20bb416a9097239e02bc73a82cd233a1c241438b91173e2e745cd879f0f3a1d7c5c787cb0a0e0eaa1f7c25507de094c8a7453381c60c2a1f7c7d90fa21eec12a92330cbe196c16a85331d32454c88280af1aa239d416690f30e120c1c2a68ea707de0d643d28e9d06521c5a3d2c2d5220a3a64057938f004a07047f382891d191c5e3f387e5173625041448fe7008e0414a0b454d85aa441474c80af0fce1f643f287d106620ccc1968e89271e06a45c7881714222e7c5c883f5227a032c11387a5093608348a68b9702e61754305854c8a670b54176865b1ce6425c8e7832d1d5635421d5c9190e2d0e3e699886a84ab09541c782d905de1c3c32d87d90fa21f7c3dd877307563a64895910d21f202bc3b482a1059a2f3c18282b08757094c3ef87d10ee60b64177870f08860eac1508b9b179e0e9c1d9876917062ad48de81691cea0e721d5c2d905de1c3c8d38e7522ca0a2c76642558fa20e3c22187df0ee60954894911922a60b5415084370ed244145ce8c7b05620c14773425584a63bd416a87d90fa21eec22182551d3a0a842998e752359095634987df0fa21dcc3ec87bb0886197c3f387e506620ccc18d832d1cda3a245088b71173a06a4a31822701c60c141fa82c1041a04a412a8353005e059c03583ab22da47cc3898ff69deb1f7c3e88773088648dc8f587690542094c6ed4eeb862e3032773c33106362fb26edcbcf06622e72299c28b054245b21c7c65b0fce0e3c299870f05de0b647738e9921f202bc1668709060a205c15991211bb6448c61f911e9dcf094c1c74ee1a0d213248324ed781c63b2e113810e9d7f135426e901e9d7744b427190248a670e3c32f865b0fb21f9412991291d321a5416a8053220a3544057853301a203541598103011e04140d4946702520fd273ec4cb20e5392605780d096ff1c548a045338fb2014c73e853293a7492492984cb213514ce1fb9463036203521c7c533071e1c3c4e9828b05de0b648738e7521f1274e3ec87d10f763b321c7c5330fb21f444e987bb071d274e894828b21e639d416a91048e2700e402e8d8d13a602021c7c53322520b54882865b1d3202bc16683071aa2393472483a10cbe1f643f287d10df2) (ReplayFast.packedGroup 6 0xa4c13f916c93e32ec45d38bc90a0a3dda03bc331065a2e645c88aa9173e2e5c2858f3880d7032c11380e305fa03cc32f865d0cb61f643f291bb1cea35448bb9467035209fc1fa812925a2016c03b806b243a3ffc34e803713e10c2606a8f0f015e0c24299466d8fa208cc2238ced008e03547878099015e0c249d2441984661f4467680e3061219b20f4c0e30cbe19643f387e5044e032406581d10832083413881e8908f19646db41e99f324fa20e4c1c903d2072a17dc623108e0bea6dbc0e3044e03240e8841506124fa21c3c235154909c63f387e5251e519c10693e9034a09c4017425580ce09541c3827f05d64a141748e75207127fe2eb8236910b106c9c743878ebe1c240c587d1070e110c99e92f9041e08a41fd818b081e10744ff806905d60ba41998a0f142e28743fc94b6870f39bc753875f0e12062c37c83cf0776103c20e8363070e2ec45958bd1179e2e0c5c582d30c521fac9f7842b0e8622121c3c6f900d20bac169928505d20ccc5ef8dbb1b6e39d48288a1d141e28343f99039070e4fbc442c78311093a9e737841b031539be17382eb05d241ca184c7d90fca1f443ef8f19061139662fb8e2b26be39625bfc5f71c564bfc0e549ff976228645e88b8b16562f24175850d071f1e0c2fb936284ab062c7d4818b0fa24e3c0694069865a0ccc4ff40678fa20954034838f00ce2dfc97c81f304a63a9c0bb82b1139b196c32c87df00da0c1473789cd04f53d9668b8b210b4a3412753c7d11d4d2dfe033838f013601a4033825316fd3d66198833314812dfe5e687d10fbe0ac41828fc116fe1de43b78f0ba36e3afe198833314952dfe88c82d921ed0fbe0d6808e80cf0e3c03482550cb61f440338ebf267a4be467681f5045e1d7c1f792530fa21f7c72d8b7f05422ad45e485af0ef22f3a1f7c04b26d2027c20783ee9d7f3d740c58f0b02ee396c9298e750542038c3cf810d045a24ac75f4f0b83161f443ef877306d23c2c7ac839901320e8a7acc7df0fa21dcc48c87d90fca2c5c9eb92c11f7a0cc41968aa90b4e2e52785c7df0fa21dcc48c8eaba4ce50443b382f120bd019e1c7806904aa1f44033804725f233b411792f51235019e12a8069071e3aac023865f0cb61f9c3f2818b1eba040c082879f00ce3c2c2998ef71aa202bc1068f6502ce3afc78dc2a1050e43c2785ce751f821f443ef87730d2a246478587691f71019e17e80470cbe19e432c87e70fca446488b82d921ee39d40578ef721ca0834145869b02e63c6c88886b100ce241c94a8d809d5719643e887df1eb24be4676841b1d561d7a883c7d90fca1f443ef8b1700da52b27acc18b020a040c7ae8693008e197c32c87e70fca3d642998ef7015e08340b98f1b09193d667ae87090fa20da434987d90fca2c5c960938709190e3e03482551eb2441c1c75153981a0c64544438f8fa2454c676838f1f96396c929829f1e0a2f7c3b4928297bf286c1998bce871f1f4467692f9045e07cc3ef86930ee649dc8e08e750fbe1f4467692f903e608bc3b992771fee1d7c17e841d17be2a2c1c786e914ad2f7e1958ecd17bd49de93b927906562ad45e783ad24da2e0a93cca1915120ed44fc527786660cb450d89e7075a2834936c369073547068e0906105ae46b2933d06305e24842929d4972231470617882d92079454e085818b179a0ad4182825302ed3d6603487d11eb23a9e97c8ced1d4d2856199832d142944b6509850b142d3aae0f98051019a3aac1b4801f073609e27acc0691eb2441e12982b6979b2f341988333063628827fbd27d24061c3c9004fe59722142c5cc4f9f80a6125a7accf5903163d74071879f1f3d3f0e5d88fe517913ef67de8329076a2b927decab507662e6a7ccc07504f10e3e9068ff723e60e3c389916c9d7f2ad45cd83a51705376e20a80d49233376c194832d18f505de7cc8fc280d32464034809b02ed39ce32d8659264639cc086443ba20e44d20bbc91900d20aac12a836f0cb619e43cf809d225a0f647de81771cb610ec75f82fd06323dd4544864709f316bc54141778cb6095448c836f225a3ef403483d907860254046809d0f3e0aac8a981770877119c3238f7d289d05de32d86590e1610ec3f387e5091a11f427c80d1004e02b40bb51bd816203428a9c65b237a454c18551bd9aa21044957512d84aa0dbc3cf87d10fbe44b472d92830ee21d9c8dbca89065e31ea896c25512320dbc3cf8bcd0e1201a404a82ab0fa23aac9538f8901a202bc7c34f77956a2f447668bc9178e3ce610e8e5c9e2b2ad45e785a717812dfe5bf8e5a92832ad45dc85ab17911d7e7bb833306360cb4505418b8ebe25041988333142101a612a891906de196c32c8069031610ec0128f38831701a412a891906de1e7c3ef8f5d0e12038c04c818b021a44ac0f9823507560f741b18695073e122c2338f15216e2c741c8c3291771062e048809901c6197c3f387e5020a0eac1ee8f0f041a0e4494780af0a6501a632d825512320dbc3cf875f1f7a3ddc1d580691cb64a0c3238767289d01a621d87e70fca011c8968ef700d2062c106915381ce0342896c7d90fca1f4458b806d078a027a7decf871f7a44ac057841103813afe8968ebf226a135c815512da2a60bc480f912d2029454e89a90f3225b0a2c3b1512ba2820bc4812510785b243ea7eec5a318d5))) (q (q (ReplayFast.packedGroup 6 0x49fc1e582b70562110c99e92f9011a0fec207841d0836083c13d8709066627dc4f689fd13ca27cc3c185f70a164d8a946c32d0666279a929c5f524a54a2677a93e8a4a74ed45cf508fa4a62caa7dccbd106562a2a27cc0670de601ac7dc932509f2019a7dccfb900d6019c3e8928d2512019c03592911f721a443e88709211e2a0c66a91fb1a2e086431480db17920f2c93c82b1088630ac12c840f083610ac0b0949b18822dac43a81a103dd423e033806b25260f2c3e8908ea5274a2403592911f7216bc883528da51a1d7a944c06700d64a447dc87d125124a341969110a5231f443ef83cf0ee54a267dc806b00ce1f44944928d8796423a944c5af17bd49fe03580670fa20eec847527b8a1a2ec293cc3c304ce0ac293bcf9314c5494e1958a06a3f70cac54151cd8666284a888c333142d2f7e1968bde978716945e15107979e0cac544508f8886400e20e86f29fd7422c3b4908e9fcb3f9480d82d320793f9617482d721ed3f06541831918153ef6503831916613ee6033806b1f1351d43794f7786360ccc5154e8d86360ccc50f4d9186660c6c51344f98f6e08da035c06b1b2213e40c58e8d01322ad41948ae49d1b13e40c587d1275e1f443ef87711d1a13e46c8832912323ce62d78bc89d1b13e40c58d910fa24ebc3e887df0ee231d42d7891889f33644035809b013a13e473ac9f9065e2b9227cc7d10fbe1dc4035809b1b22019c3e891b71d1a0cbc27c85ad1cea29ba27cc09b065e13e2746cd9100d6026c8db80670fa23a342d68e7518c53a9e0f885d09d1b075c8db4e6f87660e946174d91866239bc0c5806b0fa21f7c9d78771065a2e6404c8d909cdf0cc47374e759d121bca737c7d10fbe1dc4737806b013a0ccc4f78ebf1cea019c3e886f30b5a3d64744c60f0c7d39d603587d10fbe39bc73a87711d7d39d61998331148e16bc04e89ee9ce7099c1de82b09cdf026c0354e0b8b5e2ad26dbc3531bb136465ce85af1551322619f8dac973f085c20093ba962f1fec97788e4916b31ec57281d78b5e31d2035c0670d1e125a033c66100d6075c04d80668f4b1064385c3cb19d910665cf831b06622af2033cb170cc2019c16982eb03ae03cc035827d04920acc12c870b060a10649ea91ce8e171984033824900d60acc15b8b1705a60bac0eb865b0cb21c2c3d288b5021621248e791c90e2a2e7e5728317158d2c5e330806705d6092403581d701360acc12c82d3162e1064182928501c605e434a846b08ce043c11380d5004e057c12a4b178cc2019c124806b03ae026c15982b71d120b4c175865b0cb21c2c3d2810b1092473c8e48715092e12547af85ab08ce11f44f8c5a519c5273673688768f4b196c32c870b0fa208cc22383c30fce0aac3d245f98bf21eb2478c4670d2922d6072939890b34a3c1cd8847825a08323e5ce0b0e22467417f91ce899347ec83090570992416237bc8230101075e035806704921f440eb92851cde1bdc3e582b1139a0c140f992f917991f2e17582e904fa1a741248e5b250a1bdc8468679055640e434d86b1120e4a543e582fd107f0f2c5e647cb8d364a8c49446f78cb6196415982b7060a2f3416683c329411b660ba839c8d3b0bac17484e88cdb0f2c99e44e9a12e1c54846430787960ada0ebc30703ad10667f883051fd50c1e3e8888501a5075e03387d105ce0bac1698bcd0e120c1c20c804701a6034405781d7237510661838bcd0e12019c16982eb05ce01ac12487d105660c148dd80d303af1f2c0eb91c90c8a3e22183cbcd0e12019c16982eb00d60cc41998a3f060e011c51e80d10a0e02bc8e4430786662f343848331147e0b4c17582e70492196c3ec82b3060a46ec06992fb147a1f2c0e891c50936174c522425582fe42f2080d2910201085634e8d9080d709540358215046639ca10ac06b04aa019c175928505d23d7473a83070e1240e413f8215174e2ec4086908d046a14145e4421585d20bac7ae870904fe0cc45c88b8f0a0e42320f4c21503b3102c3f8406b84aa019c32c82eb05a601ac0f4827f052a076420c83470cd9106632d865910924f3c8ad41e980d6191c3e8806b04aa08cc223806705a60bac32d865903d22f245d380250e1621240728419008e472427480d50162471427e84bf091646fa274c41f03be2f442f991cc883308cc74643478fa208cc22380c903a210620f4c06b00ce0b4c17582550cb60c6c012884916f22dcc28891c8833f16bc5be406b84aa0e1c0354077834650b4a24406b9eba1c2403382d305d601ac03b819f052e09fc194829518ea07640f480af216e47220f4c047233a197c3ec87e50fa22c5c88383c1077e31ec2d78ae483b33fc473a8fea833f019c7ae806b03b201dc38482eb05ce02f432d86790fb22e6c5d88bc91656088c3fd92fb174e17d4282863b11e220fc45a8cdd191207240e384e9178e2e2c0208e43033e174c42c8417113e0d1c30f40778e120bac05e824906620cb403b8b99164e1fe410b8b8f0bea18ec47888b509d2116c34a41d99eba1c2416982eb05ce19e48dd8e75015e45dc13f81d917622f2406a8ba7008e013c2828fff219e400c02e86d883b348a403bc3311fc901ae12a8f5d01c61c2403382d305d60b9c32f865b0cb21f9c3ec87e5044e0324065827125f601ac42381e903a2077c0ec820d0ba61bdc7cc807713e2) (ReplayFast.packedGroup 6 0x25de01283330f8e0074542866d17bd1f1e3e88885004a1f1c00e87d112ee268420e9324934324e417d49778f8e007432387090fa21be417d8b6b19aa3464541892b042218a43f580db079630ac221842b0e86058420792cf188125be17582e92021183e30782368f8f00943e3495f8e6a07223e3c333003a1f1c4b7895f0cda25724b7c7c712561fcc199801d0e121f4437c83cb267a4be42218a61145e07c411483fb083a103c3148743140a2a1c51b8ab90dc61e0c49787a90f561cd42eb85eb14da4bc453e495f8f8e0ccc00e8067267219b44af47c78fe60ccc196801d0e121be48e691110c524c941fd87c7141a10742078743143a283c55c86e3125e27fc55347c787764cf229ccb21071f0cc4573420f875a0ecc60e401d8fbe007410780e30f8e25bc590853915ca0ca455a809b071e043a4b7c7c7041e038c00e87030e121f643ef85390b5e31ec48c809b25de39bc087810b03e2089c05e8b6f080e16ac4728cf51126211466e8d110a7a4bec2ea496992d20bbc16a91ac92d3469c16c91ea929f4a0499f48f3a92e52523e3c20f0662253c3e3802515cd1f1e3e383310a72253c033870918b6142c10e87f926962d1c9998417186e314406292528f8f0cc429c894f0fbe019c3838703003a083c48c870918b625a460f850b013608743ec8c7f0dc623cc5a3840d0bee1f1c72e9363074231cc3c18c3706b606cc15a830507f123ce2a68c3708061e0c9e68c508f8f1b8c0b0821d081a38ac2fb85ab1cba23cc9b18c6518e621cc3e3853d25860e224b4d2d1287d153620a854c929f083c19685af066214e4554809b0e122b6c28580e3003a019c4a785a90b462b7456f9333261a259e1b18369056d253e3ec87df15d2253c7658a92929f1b8c10b840d0bee39749b185a915c21e0c56e88b515a515361ad854c9293182c98948b58a7a0d6c395477f8b462e5229cc025041f18cc31187090fa222d41078539236e441ca2f8cd915122c8497c84431256036c110822907f630bc5b7842b02c202fc20e8d1d16fe38ac0bf877e8a73083c45a801d0fa21f7c2d789f9065e2b9497c838f83e618cc2d18f7d0a722c42107c8b50c661c243e88333041e3afca2f89fb25f2110c10e822907f62824207841d14760e3c546420f86660cc445a87090fa216bc4f789f325f2110c285820f045227941fd840f083a27b44fe838f8dc60e3a45ac94912ce22d41e591b6916b259c4a78fdf0c660cbc45a49679292259c1e58ebe92cf0ccc198894f0b5e27ba4a7c3cb12933ecc4a485af005525267d985af251900ae4fc832b156900764b7801d00ce4b2c99c845308aa026c249401d80ce1f444b3908f267225a44f1801d00560ccc4d083ad12ed00ae4a783ad1291007600e802b12aa1f4497c8229019a110c3818067081e107416793512381278e1e5895492d3278c1998968a11f0914121830b03ea4b344d9c9b312c60cbc4d849b386620ccc4a949678fbe24ac7dc933912ab25544d9832f12cd2556198833312a925be033896f25964ce40128985930a26cc194898a930b0cb4198898492df019c7d9908f267216bc4b7508f8316019c3e8801b048a090c0148241061607d4223841b083a03349a881769f7309141218247289925be4bb832d12dd01a6034908e9f672f7c8834a1d9f720cb41998a1c942b28547d95397813a4bd23dfc1450325184e30984210f7d4e46a0d8496a7174c2406b804b02154dee101810ea6db080c0865367867e4c3229cc5390b314d7e0f88446a5eb0f4497a47b98fb21f4430a87b8a6af11f42ca53558c0619129a8c6c30ddd4d2e2109332a68f1b3442453338fb21f44999533b87ca10140d09446a6671eec98fc6c30de1358e23e92b68e0b1c146b1531b86b60fd273ed2231cfa486a98ac7e70fca4ab40af53138a7a06aa980c16726014c4604d8256a5df0ef413392eea61b1f643ef85390e554bfe29e872aa5fb502421c52d184ce4b4297ac15903314bbe1ab8398a5bf4e1c24a52dd88b211542ca52d182ea0e7c95c824708b21ca433b52cf8f060684986492b87865084133892aa59b0f2c97c493987961074221488186ae0e6a338c7e70fbe4cc444089390a8e02b40278670a59709141218532a5870cfc39552b78a72165295ac7031f0f019c3784de78a724ae26c5cd8b1bcd24de49b8f86a56703c410652b181660b3249bc2eb2561071649b81c4a56347241699140a557089c06a47f188120ecc3f8529f8b5e2ea293cd27906520c545f6527996fa0c5c5ce4b7196e249e2942c09b092d49e689f827f23152dc614b828b21d917e63f587350bf12c8e2d68a40839303142068137039105de9428176843f0304205821e95ab27a418b89ee953b0f4c7824a218c1a4f2241bc837030d282e1f482ca8f5b1d0c55c41c98dd217f40e489370f5913e627c86d506520c5451046d589f2282c18b8a1089f30cac197831916e101ae0ba839e80cf1f44035929700cd0bee8fd8bc880cf1b5427c806b00ce1a443e8929116420bec676802507961fd6563831515690bee3e886f913f23dd41958ab5079649e4221933d159e0fec207841d08362c6c215874315aa2c8c54e87f503421e0c05f82fa8dab01ac3e886d5252f0f3498846d589f201ac3e886d519da00941e59293865a49fe18d8aa28dab13e403580670d221b5432c87d1251a)) (q (ReplayFast.packedGroup 6 0x743e893dd00ee075c1998ebf148e027497a85a91eb1075e00e87d127ba31ec63a809d03ad15369ad827a8893059c3df802e87131f7c33892dd2671075e2d492f518c501de03b801c812f0bac8dd4077812e0f449cc820325c5007600e807703ae4a4c3fa41d7803a01dc3e887a50f8d072e2d18b04839319cc2a740778f8e00743e881c90a9a0c5403b8f5d179e08cc223866d081e51d41fd821117162f443f584490bfa2e9a03bc7c700ee153418b81c90fa21c2c63d81cb0bce075a0e5c7d10e160e2463d40778a9a0c5c0e487d10f8e1c2c63d801d00ee072a215c1f12825072e18b81d680ef0c5c3e8870b168a0844033823503964c7c6278d33018a31f43f5840d0bfa1ba403b935518e1072e18b87d10e162d1403387d918c6221c63e931f0f760c5c5a28c63189e17ec062813704220fec20b81cb085630d441e82bb0342220c43983e70fe21e1485d860518e1221e4aa8c4e9057116422985828fe3013c06a879b804e057a321c82b22460b5487e461383fa0fe2307c5af0f35112622481a11166221c17893b28a9b072400e80670fb21f44606854d16624c7c307841f0b5e184c7af460f803a07245f8854d166230343e88c0f110a1ba45f5821b08121fc444789210bf22ffc2d792eb1ebd15360e4801d181a1f1c4a48c0f12be190c307854c8c871f442d78f5f046a190a4afc1c9003a30342d68bfe929308440e4801d181a1f1c3e887eb129208d45f886e90bfa03145c68be112aa2ffc4af8beb081e4c924afc40d0fd608443f8888f124251243228603180d25563f5895e9293072400e8387870e3032480c1f326d91f1e48087c706320c6c4fc49038bee1124459888705e221145cf4901803a1f1c4f48333158d22d656a8319065e2af2459c40d089222469438aa68f8f00740e48bcd0f8e454a439c0c5026e17ec804904506ea1edc0bb4843908628ac1978bec90870c6418b8a4a8f8f00742a687ad26791ee606981768f5b0f2c3af47818796110a2a6c5af0a9a0c540e4801d0fa23f043858bc88cdb22147de870b165515360e4801d070f16bc605425785b2411a0e4c01d03920c6c19687d104ae2df43858ee684af095c00e8387039110ae36682ca84af007418d833104ae16bc5f4425783920c6c19687d119da16bc1e58b7883931d7c5e68f770b5e19b46c8401d803a1f1c0e4825715ca2c6c197832913f24c4455a425783921f1c00e832d06620ccc5548ae3262227ba0e4c42b070e095c0e487c7003a019c63a8d1707661fdc10d8f7d26660fec21c8893108a4c7c65687b91a762dac2eb8609018a071c0d18d0a885707243e391b704ae0074215827089cf007c07593e88857019c2158389065e16b453743898b5a318a138cc75065e2a0a12bc257070e095c033935103921f1c3e891b704e20cbc545821b0fe2224c42284090b5a29bc97580d3140e295c2fe80c5038e1ba40d190950c0629fa138c7c7039246dc03389b312aa4ce412b82711492086463e87eb0fa24bac5a28c4f0bfa03143748b8d186a169c1ad930d18d509c60e487c718c616b48db425783921f1c00e80671a2e277c4ee8d1918ea1fac99c84090766086c21c889110e63df42d38cff1bce30ac3a1816126ce0e220e4c7d1039209c427382350c86019c13881c909ce4c7c198832d0f8e08d4071931104ae4eb45938b9301224c5409b8f4c89cf072419887c7003a1c240338c57256a15343dc93331a762d0c1fd85d70c1208446378c4d0346126c3728507018a071c42184e68a9b0cc43e3801d0f5909c60e4833306621f1c00e8067148e09c4215d31f1a6509c63e38ebf06620ccc59141c986620cb43e3801d00ce07242a682710856179e3e892ea88571f1c198842b134231fa215c7d103921534033801d0f8e0cb4198827126a21c0c38486e3044e038c988810d1c6a2e445c792fb172e141c24d924a84e3089c96580e30e121f6463b89af1732315c63c87f326721b8c3d68c4d0a0e252463787810bce126c138809b020d09c63848c570c5226bc11392cb01c61be405e80cb019209c460d842b0e86240445984e68f5b31dc3cdc5ad18c115360e4833306621f1c00e87d1148e4bac3ec87c706620ccc0e48a4d00ce26cc4aa93390a9a1e6c51e454d8806153451a479b86620ccc5208a4d0dc61c2451f862900ce26cc4aa93391d7e1fcc0c587d90df21f7c2fc892f25de153451687ad14690726198832d0f8e007403387d10f364b2c0e493af0e121f643ef8c77168626bc5cc8c5718f21fcc20693390c521b8c9778c1b075a058448187830f0230cc45a8c6e92071d0c21587d90df21f7c4808903125e21cc3d58dad0bd60cfc97f8c6e83931e6c19887c7003a25dc0e49311123107263e38331039226862d68c66839300743e3832d06621e6c4bb93110fe62c9c5c9873503922e3a4bbcc77168631e463087f30e6a0724626479b80ce4d4419983310f8e007438487df1d7e062c4aa89b3147e291c5268a010fe64ce431486e3081a25dc7ac92ef145a0eb40b089a10f36108c1ad930d0b4e290a3cdd2370f3648c24d0c603148a171451e479b8e8610ac3ec86f90fbe17ac3cd8a45120614f44398c890e5525de3f98735039228f23e3c0250f8e00744bb8b1b13f24cf419583cb156925de3e3801d06664a3433689f68f8f00743e389771a2e4cf401283cb1f65) (q (ReplayFast.packedGroup 6 0x189c311824100aa319c6e08c611f7e19fc6328d6d0e2a146445e88bf101a228c464889908c2000c00292a1094e3d9c7bf845500de02c40178127024a3e8476987230a69319e01f84d70c52188c07e851b117e2264a148fbe98cb18a431180ff18ce370426b8c6498cf03fc314862318c2319628d88bf113237e47df4c6180aa134c25f8faf26d63dfa62bc723069931464008442962f1fe431d422384462c5a624c0bb1a8125b64b68640988308c43204c3783ea1402619d26f04f530be3a9859a9857116429d9384983f0fb4a2547278256161a075c30d0f8603ac13c47258e4e1c943f44c1b9b1e14643a4c8c111351d1e3a487470ced301e40283cf2655300e3a5877097d711f49738be9840614025f3c47d09292f7e23e945c810f1d2c2cd4085810e00040424bc3900618fa5dfcaad005e4e140368310976f2e7450d833b179d2e7e13f829322d52e5612183128a4b14946314b8d82d2064a292c52518fa3d8c39a925e948329041978b8c948329041988a6e971b3d6463142d18cb20b425c4c2310283200c953413b8282001409d49cd80be1c3c33d82a31399284e360850714262c1c5d94b7f85420a2c8b34277860a09da5b9c6831ad51a8634686a094c3076c530498b8432262a49cc801127122063a8888096d71d449774b478e9e4ada5a1c0391c8d2c1e40193ae94431e2c51046d98eae1b6256cc6a71fc511ce3128472950f1edc1c043b5866e0c945b943b1a0f22c1c26a84dd098641da1d7ca8707620ebc62843b187620ed456c4b3b96762d0c26a84dd20ad2d0e82d84e323dd2cee90191f309ae418259cc6eb259211721d7c3af15ed2c8e025934e8a27144c6794b0b8a9a0ca43604b07960e131426b923a960f41f425f908495d31d9c39f4ab397962efc2d38ab293e327c467845f5850a34a218ec31d17e109de03682768bd317a42fa8ce8884b1a3402284248e7f1a240218579272a1cfa567caa90b562e4a360cfc3159e14443604ae3846a0672570c5a518d527c64f88b090b3a2c424f8c5ab13e12ac65708ab70b462ac2570c5af17852b7e2d28bc095bb2c745578bbb0b5e2eda56ac329065a313a569c7d90fa20dbc3dd4acf974a142c5d04a058a0e335a4f1c9e314092af614c828322dd2ae63ef87fd00392a4e17f8712950f2aac5d483b3171d1f9e08b856317091cae3f387d90fca1f7c017872b26711a86342867f229d1a1e34086870d1a491213bc6a104ed29b601c92f28e270a443894a61809e15f44394a4580322e2251fc71b0e7922b645684a887ff2e2c1ff8b2a946f02b406a47018e024bdc3d24a35806e4b8496c4931926200e47d34847848e211a519c0430af24bca4bbc72912ed289634392d8941f3ffc9199129243600e46fc93e529a528165028b42941b44ac175908d05d244aa502c401186528062ef8c9093ff0904128802e841f083c57249b59e66183e30789b493fb101c1fe8b3a93e70e9c1d98ace93db006c01480d48e5704ac39549eb86de0ad24f2c2530de126d64f28ae292e726d42d7897293cb16a456e49e3880e0ff459c451399ca169458541cb8a264dd40e58b0693bf277c26984c12425277e90f84bf242d07160e287aa91f738ac47d93ee8f1306bc3c449b3a8c251424d7ce030925268626591f686af0d5c960489191224fba4c2c50919a90d161a2898518c5262e10d8211140126161918bfe908f211c0174101820218ea4bbc1310a9d2466a03891892bf257c4f583b3075a28b24afca4b13f60e9451948b98fde22e2193c32712be2892193c977064e0c8c635497797ce0cec601495f94860c9453b49558fbe358c382494982f236fa4a2d0c50e2a430a423c7e70fca04a442343ef83620fba459c23501ca0432443c887116524663fb84389167511468d4887a88a32dca22894490e7049c0af47f59eca20f43fa8b1a907b16bc2d38cfe8feb168c588469f8d3e12223f8d2290e1e489a3e3c6e11cb91e263c485d48f4b039427e47898ba614fc30f477f959e0e9c57242e19cde0b821c4c07507111c2e29d859882e305c4a56467183e63a722f3c1f326f5153685b854d18ae141c626454d8a16144462443898fce1f643f287d10a990c263f387e500ef02b4055820c803b0c2403b801d0fa24a5c0c54347883e034a184c01d01320c241988329086a0074116807700ce1f442f380e3259624644c2810726724ec433887a517910c2600e87d12762007403b8309065a179c1a38b99071224621a3c09901c608b408387070fa20d1c6764389845a0264071810700ce4b2c1c4832d0efd179e3e8801d00ee179a184c01d045a01dc3e880990e1631ec5e78ced088e0c54606870706124ba2385c067003a01dc04c822d0f12038c965810707121c2c3dfc02518e91c2e3e88067003a01dc04c870b0f121efc6c5822d01c6041c3838fdd068f111c184c3471f3e0c223dfc09901c608b408392cb13162f2499c86710f4b168c5e047898fa2179e2f38f5c8e1708b498485e7020e19b60718f5c8bcf0f3467641d7816e083203bc01d00ee075c2f3832f06622a2404e83d125ea1e24537859f14ed179e00e81d700ee1f449ee83d10bce0ccc75f809d25ea1e247ac859f1485179e00e83d103ae1f449ee8c7b013a4bd43c48c630b3e31aa0ebc7d1003a4f7403b81d7065e0cc45448271013a4bd42d48a6e83af) (ReplayFast.packedGroup 6 0x22fc48e8ac90e22147a42ac8551212319e3b386b698c31c5428f481386c201544098ba3967e3bfc34882e71c412cfe3db86f290270d8402a80030c52188c79e8813167e22f46334ac981e6196c7388f2d1592034a59fc65b114623242528f251ce214bc796481380aa366402a8f3d0006188c31480fd0a3622f445184a51e4a230c46d83610cba3cdc32fc6270c461d9c2d885530ae215646ef8b3f1e590d8602a8f3700aa3cc4001836109b23cf43488e210cf2189c31187670ad216c446d890d0e2a0a5c35b43619e6218a431386230ece15a42d888d911820d8202ac0030cf22e8c02a865f1026306e269860c9697232429648138cf23eac34ac4d50c19197e33c86910d2a134c71e80450a9f189c311856d0ece153c23140559746000c33c805505b7135c306405580aa2e8c00186610cbe196c33c862105b631842b08c1b0a5a00c401c80431196204c452889d0a6a117426a84bf18e61a446ff8f611a4e359c7bc81db18d62d2a639c6610cbe196c3108d231a6a371c7138e2d00de076c5a5c0b125f600bc0908b4a98c3000c5d1805505b6196c33c8c610d2238dc7388e2d18df12fc3064c6180062e8c2eb865b0d2a135425f8ba08d2b19e4306c6270c4615b43b3845d0a9f3a2c2d842db8cf218a43118d790d2236ec26a870d0a3222fc44c8c7280ab2e8c00182490d2a31843798055097e011431486230f6e0b6c0798715052e147ca6c88c685b719e40228c1b0cba0b6c6d18f6d01a637bc30686150a9d0b6e33c80451836196c6378dab1b26171c62482db1b0531be73892f71c4a034a02ac71500a9318626b80fd18c12e8e0018679174615b426a86290c4631bc22e4c778afa4d92639c56d08b931be44c88bf18cf1c4428c429b8c4a188c14d4ba38cf2319c0228c1b17463184199805498d718a4313805b00de11dc7b04ba389a62e8a60dc5611835319e7db86911c892e8e26b84bf1745306e23193830a592e8e32d8db31f4a3dcc7388f9497433eac6dd8f791ce23e6a296c6250c4e1c6c2964b73820a35fa5a5c04725ee13dc05885c9258a0832564c1db03be377c5b98efe8a5f1c6c31286270a5d23a675b930b1cd12136058802e8a5f156429644a7815e00ba14dc7a10bfd000e14d80031c0a189431384a71e86010c26b84d309aa12fc6e08faf1f8a3dfc3638e711f42045c2b1852f10262274231867f1f7d129e2538d6d000638144268fa1001f189c311817f0ab616cc00788a791922352426c29b109a196c3478fc509ba13642618dc11f5e39c47bf484d894e35b47df829b0006381431386230e2a21346e08053274e154c2bd8faf02fe136426085b31f8a3dfc46c94810162230429b88e8909b0a6c26e84c509b63f147bf8faf0d8e15ec6e88017274d129e7df829b00063814026884d274e122c2538f671f4214d42bd88a71f5e230426d84d9098237047e28f7f0162520429b871511d318a431386230a3e03cc0678da119fd21367df829b0006381432d868f1f8a137426c84c31b823ebc7bf8e711f42129e2458f670ab614d4a64800e85373efc253829b1ad91f0646d88a8894f18a431187c1094e3be40018e0502fa231c41280ff053e02122aac0ab01624a92253c5551ada3efc25388bd109a203429a8f67054618a43138ba108fa2e8a252c6290c4a1aec252484d84fa3efc2aa8d6d118e216c4268e85054e3114729484d918e20940018e050aaa35b401a805d29711f0607f851a8aab3efc14dc4a7117a203414d8f430a6a122c7b345358c52189c73c44a7894e3efa14dc0031c0a18a43118895113222fc28c87151f7d06fe14d8e42801f189431381170a5d000e7df80031e86306c0df8f7f001e22f4253c6290c460d8638a8518801f18a431286271146232425284a70caa1aec00780a51f8a14d46e08fa10afe506a0dfc0031e86015c0df85811c06394c174936b1b8106fe60d80031e86015c3128faf037e3f141b093a70cba3efc38687c119224d942aa8fa08f83188c3e08cac9053049c01747c18c7e31046d086410f9a21cc7534361837e3f1438883608ddb18a431286270c4632946428c9b0c8211f40f9859686c3000c7a1857f06c220a460d8625194d0d860df80031e8615fc7d085531f8a306c31286270dda232c296871906c11bb660d86290c4622fc28c870d1f7d0d867d085531f8a3ebc31286270a5e1f740898ed306d60d8478e87c1257221320dfcfaf1836000c7a1805708a61894313868f0d8e4e9c2a9857f1f421bb46e088cd0a5a1f7438c8ed3048e19dc474882902b606fa474c6250c4e12d464d84870ea616520dfc5530c4a3e843ee8ed30c4e14b438c852f02260dac1b08f1d257206fc5a548cd8c4a188c46688e9159217fa376c0031e86015c34793a70afe1b1c05894810dda035260dcc6718363dfa633c0031e86130c2608c66983731ac60d8dc098d7000c7a184dd09b6319e7e28f111f5d306e0018f430162306c0ed8faf09b23f14347893b29021b1c2bf86ed9c4a1bb2632c8c11215306e0018f4300ae0352001c0031ca6306c6b68c6501fe3182632c4d709a612fc6e08faf28e63dfa630c6290c46318260dc0031ca618a43118c1b1b82135c07e8c619b1e1d2428d4c1b8006394c31486231836363c02a8899117e0ccc28d4c1b89a612fc7d78f7f03b64ee202ac6290c46306a001c6290c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ec018804d1af235cc695829d0ece15c40bf88110106003493840fb800619f402a855301f6175c9d5857b0dda1d9c17c88d511b6235c464890d123e14b46d58df10916030c09b934304fa1acc3278db881f7000c2a9846700aa122c07d804d08a618a4312876705f2235446b880d0d8a247c29a857f1b3e3794a598ebd048e04c439484ad0f4214dca408c8509823d1a256c70509f6140405880ed81da00ba233c55308a60154001876705f22354464852d08ce16146d586c500ae181c256851f090211f423f851b0cee1e3c97885cd024602e4017451f8f424bec2e685cf0fae07ec2cc44678006154c17c88d5101a14d446b891f0ece114c02a857f0a3e36bc6b98d9f2966119c6c484c1048e1ca46d186c70cee120c23f87a08a3f114c02984950a3e181c29f853d0a6e1e8424087050aaa00ba3d0c6290c4e188c6648bc31989181e314862529021a4c31f87d1100625b4668451f8c52189428d847d0a6e270228dc6270c46273c5e189d4817b0b6c15280030a3602f4701855305f22364460851e8a37114c02a8003009a4e9c24585530a36181c07d857b0ddb2b24362c80d119214d42968f4e81f703ec7aa460780aa18a431286270c46175c26d85850c0e26ec6428c9b194a255461b86408c0f18a431386230a7a14dc4dc8c9d190619043828c368a37015402693a70aa6122c00193ab0afe071426d86ed095a23342968f4f01f714d43e082f8817b0b6c1528055000618a431180bd275624ec2a9857f038a136c37684ad119a14b46ab80fb05f2146c2ffc8c111b112b636286c70b9907163d08f8e833b229c29640bd85b60a9424a8003095a02f42a980c305f204de2a988d511be232442d852d026e15ec6228e3c826f311471b40c38aa6356c17c857b11aa2d2c6ab40bd85b60a9424a84ad017a015400193a70bfe04dc06186270c46067423e8ce115c629a20cec6290c4632f452d8b070ece330209bc4c5002e204c07d81371ae215c46f441378a9e02f4313862308fa04dc53a819d044e03145b241378c4a189c5718647148629cc31386070c0a280c53d87c903da07ac3e286270e6a29e45c4840b13ea04dc0e248138ae234ba2ffc0bd000618a43138623019e32746418ae301fa294a067c6290c4a188c23e8c87190232142a78605191a1cd40678c8a8a9f15c46fa44ad88a6015400186290c4e175c26d84670ad2323c5f38c8088cf18a431286270c46161423389b9193a320c64d863f08fe14f4a1886c70ced119e314862508fa14dc64242a5895a3eac16d80030c4e188c3b385690b62235440685351ec20a942458d66854b000c3138623095a3eac2b487670b62235c48f82db11aa23242968f9b00aa237c42d880d0a6a3d84233857f1bfe52cc767882502fe3114726854f054a0d94779454f81fe0212256c2db00aa000c3138623275637fc3b385710b62235446f880d1192216c29a88131ec2119e9d38e03091600c472694d31acd0b6e001867d095a0b6c25685ff000636ec2a785610a5a232c46b84668a9f19f42a78c6f1ef1153e33e8c1b09323e6c33e8fab1742171c3358c771bfe010c2a747a18a5a232c46b82f88bff000c02a85ff097e18342b6867d0f42153c02280431c5a0db46f447a18cfa3b0438e876705f21cec33cc8d7123d183636386f08bff000c33e860c895b01540018f3d095a3664174851f1c42230c475867905da0b5c77f8e930bfe25aa33cc4c509b63c9479886c70dea1edc1768efe8bff1e64312862306ea1edc6ef8f310aee17fa28fc6290c461c5407e851e895b015433c86f10c52189431186b90d8e1b247928e93015212b445788a5117e14d479087a101a603cc63047a18d26288437946938c521894313862319f211f466646798cf24eb4379467981a650343794601a75a4ebc06941bf8cfa15c402082f911aa237c46b880d10b6247c29a81bf25b252cc7908edb04fa0a1447444a5819211ae113810c86c31c3431486230a32231c42d8c4483bb18a431184c3094a146445f88ae819f200c6014055800619e432d80550d260d840ee846b05d61c3402986290c461d9c2db8d350c02146428f84d9098603cc71e8e2d01624bdc73880cf0c1638dc303855919e1180645e880d0a6a122c71345b78c52188c07f82a30a3e319435b446b83ba1a3c34986791c9a1c5414b876708ce1adc46d890c88cf1d9c313862305f216dc2b485590ae205e47d58f9b14c237fa17cc6270c46361a0eec71508ce1a3c34986790c52188c3d08519117a2314406890f0a6a07747268f610916359c14e8c6683bb18a43118519117a203429a88c311d6236c0da81dd08d618020eec6270c46215417b8e27091634d43b385b705f205fc70d81dd1b8d1e863d084dd10ab21546bc47a19c9a0ba46dd446b8c4a188c17b846b1b5d180631286231c9a38f4235c7a10c01119e34786930c52188c5128e4d1af21c3426e8519117a230c40688db0a6a389c23586930c4e188c233848b1a6a1d9c2db85b102f205fc2ac8dc710e638da512c68f0cf20ba45124ac98c4e188c46a8d86944b36ec3868855959234ac01b829d10aa2892564c48b1b3e195e34c85350ece203432b48138aa615ec2968f9a8a5f181c6d0436180aa1a4c722868f05d63eda02ac65b000618a4311805506c2204c5d18f3d09ba130c6cc8f251ce23cb429788cb1192) (ReplayFast.packedGroup 6 0xc402a8627191e02f43ff8ce319ce14543708a6909fe34e47db40bd8c4e191c62f81ed03d61f1431f93af27964a9c2eb860514d22d741188ce701822c1420583b325f902e63ad800f010e000c31387d10c7e4ebc3028603038a0a6c02bc75b0e6a04dc28a8d06801f00c4001800f06c2003c05c808700aa189c311805701d2115423e848108fe273c67081bf0b06161c05e85d70c12182c09a8d0316ca03b4258815d290503b63138623139e07ac0d992a5187a1f7c38292c3267503a6007848c80af003c05c808700aa1884313862308b203a42478057139e338429f853d0e0a13ec28084b10b96171c0fa82092832162a074c459001e02e4043803100aa189c311847d08fe273c670853d0cee12bc1528c9c801f02e404380550c4e188c2298357001e03b423e8481139e338429f853d08d200bc38284b101d24a92076c4530c4e188c02b89cf19c214fc29e84690af61c1417c8501096203b202bc5430a6e272c0a7400f81720154018808706ae000c1c484530c4e188c24a8d611f2a003c23e848108fe37ec4e78ce1037e160402b82db0ba212c40d743898c52189c311848b28ba3d6c7ca852d1196229446b847525ca16c434b8e7b0ed64f3c1558eee86af000c02a8031071107ee2b88dfa82e7154c9d380570ad2153c2e385710ab237c205cc6290c46015401880870c4e33144e189c503f60d5c05c8173197a000c1c4c5690ae23e949d58dfa82e714dc2348173090606fc6b08f950b9a003c2c08dfa81730d5c0fd86290c4627144e18627198a021c0188055071232f429b846902e6121424181bf1ac23e540078dfb2756174405c81af835e00ba1c4c35703f618a431189c51386189c66280870062015400184950ab212142418f950a8a150c2e38677096600bc02b85690a9d0d5e0fd8496842715b42b485591e62171c79641fb8c52188c043803100aa07ec6438f37054a135426b8fb71de236ca0fdc6290c4627144e18627198a122c02693a702e714dc5a394850b2e1f5c3a981fb02e619dc25985d4829f1c1427d8501095e080c6178676817b07f427b85d4810f18a431286270c46021c05e8cf9199a1a4c2cb859504061f7c28040bd817a189c31284fc817b0d5c323808700061f24314862503d61f141098599266216540f986410282175c05e8611071231545ac8afd19a2334c6678c850766102c370814f08710e26109808726ad02f623e80bc8427021c3e792a703e6165c118863f0bae4f2c9d7874b06ae191c23e86290c4a07b40f587c518aa2d6452f8c8515fa334466983b30816084ca03843886af191c043800308ce1ffc9d792a703e608c41ab83890b321d2c23e86290c4a115a1abc6250c4e12b463440878c4e021c312835709fb13f467d864718d2146c3208235067629ca28dc6270c4a33ec3148cc30c7a326c28a8a73066e515c5de44fd8c8e189c3128c69275e12b6539833b19f5119e3ff8e88810f000c1ab80870c5211f4312864718aa333c19d8a5f064a0cdc5fb93111759021e1c480870c8215ec2464087a8d6191c314862503da07ac0f981f5046a08c42cd80870f9e1f7c31f8e890a02175c6698c8518aa334457e8b5914be102c1d9891904250e263148625071207cc0fa82310b36021c3ef850108af32ec66885ad15f90e260a092a70f9e1f443ff859b17d202f63148625017a32ea1b0c56d1e6d0d5e311862513ae18a4666862719f2116402a869306ae33a44aa850101ca29f465285151a150d5e31186250c523334349945d180a189c67c8dcd184e01540018553194a342c28a8a7d0f4a039428087df0d961c042cd84bb0ce20e2400b809b274e2f1412d856d1cd10be627d84fd0fb2509216dc5cd0b9e1f64a1741b383664f7a152cf73097e3cda14dca6903bb145467141c59942328c39a8c8e817b18a431280bc837f1e3c3c98676833b0394280413794f61cd453c40cf802e1e6a061cc8d0e6a322a05eccd10e6a334a018c003006202f4386867d00aa030c0ee80cf033a04dc32b8f211e8e15ec22b804d0929067638686290c46136428c88c311d615a414d41378cfa195c7aa40cf8186000c01880bd033a06fc09b80ce837f15a437640c3800600c405e870d0c52189c31180c3033a06fc06784d90ece15a428c85ff0b61067631386231e5a1d9c2ac819d0b6106fe061813780aa000c09b85710ab24eac6f8413780061d9c018870d0cfa0be446d88d7121a247c07dc6ad0c9e1cea067cf8f0ab20712061c003006202f4386867d0c52188c3b381dd0186146446188bf118a236c489890f05f21ab435b85690c9a1a6c13e86eb0f4603ec2459327019e356c1b08e3c819f000c33e80310e1a18a431180c30a3222fc4898767118a243c356864d0d6e09f405e81dd1186236c34d86eb0f4603ec99382f90ad2154c02a926b019e38b417b8da2819f189431385c719364eac06740fb85f215c42b485531e4a3cc46ef8e691dfe197c2e3812725160dc41ab854a818700c438681dd00061d9c05e867d09b213740618f251e6236642e38e710cd6197c63b88db11ae377c486891f0ae206fc35694b31c42193c75b8de306ca3b6a061c03109ba136438680030cfa030c6d7857b1c062152061c03109b2000c3b3870d0cfa015402993a7091616dc06140bd8cfa1a52018c0030cfa015416d82a5017a03ec9d38e032836)) (q (ReplayFast.packedGroup 6 0x23ba22cc0e30621115e3a58598842f085c2ef863a888b1b246a843258f0a0c9221cc1691f31030638e80c087af4e7409d43b587f60b9c74c406b8eae01aa1c7c5c712ed0e2602e838883bb07749c34389851a3a0a1abc0710f8500462c78699089a1d9c2ac871b06ae0044006847b115220344528917120e23fc36b873686c30bfc0b943578e361a64341858f0ece14c446588c9121224746b2434587ae23ba192c2170bbe2c5c47085c286430c844fd833316410c865908025071d0c762c58dd10b0d0c4e11381e485f30b8459042df809220a216dc5110f8d0a961528b1b15e6141c57f42a59d5e2baa14dc79126350a3e1198c4684c708cc1dd84408463104c223421387961102104c0e30a661f0c10687071f31075e16480b303ad08161e7877683ff0f1c3a6877883f707ec26b84e324b107ee92284dd248107de84b87692135076e3eb83f483a719bc33086f4839f073c82b905b097e41620e7c1cf23de13148f641cf89ae26820e4c1c9171e2f8c1908c4e83930ed418e8ba6801f36840e481db0c5608ac29792a70f9e1f5404881cf001d07262978da10c2208ac95387cf0122003c96e87d5275a18ac0fb81c91202077c0e9824706fd072696e85990b3601bc0e4820d01be040c07181e10de605dc20a82c883ef08ac6d0800f254e1f3c31587d525ba09040e98647021a038c0f6c09b1eb9074e08180c903a64c5ca0041c9825e07240d341cf839e24042cc81ed0ce631da0f6d2dd0b320834093880682831a1433f868924c900c603781a70b260832007d3ad0de608ac29792a7001e122c01881f701ca312404d87d102821f0c56c41418a5e00c411592a70fa2191c0a081ec83ef2f5c33184b48283312404d810306263d72018cda10c22026411581410062003c245809b254e1f4432384ff07624e1c08181f6801f024411592a70faa1f446d086110c8e18ac04d848d001e114c32c866103f619b408641fb8116069c04d810301920834947935d03ef0c447ae403183ee00c465085a115ed00c62cf803083ef2bb464785a7192d07b6459940f096d07ae1228b9483bb4ae494541c586aa0e5a0d7c1a703c105ce407826282bb1c7c482414f829e3cec17882d91862365a0a7c14f27da3b7a0a7c14f1dfa4fb459b8e9105ae001c12c815d040a0dc4158415d83fe3ad479a80070faa10c43f1843306de3b643b98f41070a1da45ed414fa7da3a440a78d9726860b4c70f414fa7da0b5c748413788b6137c26b84d3212903a632a864f01d21ab4396872f167103a632a890f1216227c48a845d0e621baa060c69b070a0a3c3598907252a219c132800d069902e605c8d5d018238fc3f2820b0fa607e409b814f01d23eb47c280090e2a02e46ae80c11c7e18c498486590cb62d5c2228f57187e3dc20a7c7e50fa6030471f80b91aba012c10581f9269e04de15482ad06224be4076c09b179903a67d68f8500121c5410581f91b62043407e8d3c8173030471f8109006a03a403d80b90012054c7c2820b03f218b4318810f0e2a0a8c07f8a6312c225940408a7f103a209440589110946373c0768f70814708f4051880a81db38547d640e98c5e18c402e805f0bc9030606082d31d49030e25f88ad1b1d030606082e91b6103067d880ed0172030c06080af026e3b1c0a78867069e0f7c074414f80821a2c429852725b104de05783e901d3343c07440ed818637dc1748db1015e013c16f40e985d63eb2061c2e71e1902e608b81150171030638e871b01733b1c7508f90810f07cc97c4057808e213202ac233088100c62d68aee801f12345c084948007000c02a8087001e00c405c92a703ea030402b80e92781015e060800f01724a9c0fb81f503e6021c31f8603275e00c402a86210186256c4ac805701da1f7c38285430b3103b60df87e9254a1d3c25786768187030400780b9010e18fc30180310c8e2f7c1a240c1801e021c05c863f0c064ebc31480c114b6320428a8cbe8183003c05c80870c7e18149d78031000618a460180c1018614540a740b9810e003c01887cf017a02e4323862901da314c65f8c81066e14545d58a5b26220c945fa40ed8c52000c00788030ffe02e4061814f0c8e03b462e8337026e2ed2076c6290006003c40187ff0172030c0a785150182191c39a80ed18b64c4419b8a12829f336c39a8cd8826f02e400787ff1006191c00186290a2a030498880ed18ba0c945fe40ed8c521cd462d832517f50306533873514c902f630180f703e6190205cc0310fa21f3c5f540578cca19a4243814e8063003c0438055000618a4313805700621f4440187ff199234246828ca10a2a1b8453c823509fe19042e38d390c0624f47cd4031801e18a431393af0182003c043863f0c064ebc313803114d207746474031801e021c31f93af0c8e00c402a80030c4e02e410992a9064d02e69d581fa80af003c0438055000618a431380b9017a1cd402b863f254e18140fa8ccb01d24a9202bc003017a1cd405c800f010e015431486270ffe332c651805709fe03a60b98212817b003c04386290c4e02f465c86030c8208d4060ccc714ba145464140bd8172003c04380550c4e02f43018467105618fc6d08641286207c40fa8235095e34e49788501018226e49e840c18c4e030428a89d127a103063138a7b14ee280c37085fd1f5502f6043800f0172) (ReplayFast.packedGroup 6 0x17243ee9161048e00bc0948b73032208321f1cb710916121c25f8483090a13dc94c84d307c6011c058945b095e43bc96d90e305aa439a257cb710916121c25f848307c6121427b929928b602c402384d30516440c8a582d501aa077c8934487890e43a41459132890f0a5c13f917e890b2dc426b84bf09063bc41f1829704fe40da241c483052e09fc8c34483a2760a2c87544258d12304a1f1cb7109ae4054145902886970c74732402b83ea0c42002c0050056027404c809303061d6c00e818b0ebe23bc117840f25f21f3c234928b03460c4418680d705f7039c677418388ea00140158093013202743ad8455143200740c5875f0c8e23bc0c18bc9081e106ca198069176202fc286905a83072ab46d481c102ce0544969402b88ea02f4015809b030616bc5e4831506521efc6054183956a0c541948ac7004a2b92015c75b003a02f4002848508ea01bc015804b26d2027c13e90d90fea11ec2a9847d030603f41c8834b05f6417a1a5c67f08ba2264484834a805700ac242800508ea02f41f184250eb6007486c87f50aa611f408c847b01fa406c17dc4830b5e0bea241c32f063231d46058da9038211fe20d934088f73f7c541402b800a11d413e81a30056062a212d2012226102e14b842487c71d6c86c87f50aa611f41c8920122260a5c6944391854a16bc4c28a8286f7039406f84b884c31154241816f04c10d362b6920e86971ac434d876722dd0c06344867f241d0a0638e834e84cb19fc3b142618b32151c33b421f9b5203420f4ca170b5e279a0d1c0d921ca0a2c88b40d9852e2e7a05ec005090a11d405e80d90b5a167c2ab856f0ace2c4423e8b0103d2068c57a420fa22a0b7c84f41a38c8e011c28489f901364ebc00781a283d347fc8fe8a612185036623a8485000a02f431980d903d2034c079809b041e087c33f876708ba226445f85212409087e90091170a424d0c45f920d11321a1422e420f884a363c14b8899240222fc29041e9a8d632520e7c1c709aa48041459168838f4834145916c81b311d42428005017a011c32380d928d6034c04d93af03471f447ae81899b5203520bdc14d0e4d036606c86471612169c671817b001e29020bdc47d197e33dc3238c6300f62d8410f8a6f01360e4206cc7ff0c0102f606c80bd02f6135c0c1d2010ece48120bdd05f0ece418a05ec647192a51ac2338b5115ea313c65a82110b4e1fdc64f817b0bae17ac31f8ca70f9e02f20bdc467196a191c62781e9111e24844498845081605ec3018ca70346512417881c682f7190482e91ff046a536a06cc48b0aa616b42cf856f0ada2c4423e8af5039e2cec7088d710a5e005c013815f2191001624284750eb600141248293090e154c0bd85ad21b22ad4323809b01b20ac20bdc09d013204ec2d48bc88277191c0c540d995ca22d413389f2800b1dbc002876b01b20db48a840d98ed6437c002876b02f6091c242848b008615bc0c081830096496c91a813b0312036425f83d724a206d49db41898ade010c0378455112a228441a813d022600bc05782d523a1060e1c0817b86d2454206cc381048e122c037845524b6050425f813b2686494402b809b1bdd0016002876b23c50016242800501b21dac0c491510ed6437c1548183070a05ea0c4c0d921be060c1c18385251605ea0c1c1150ade06045c2864b050103663b5915106ea48d2002c00908ea01bc22a83fb086e0dec02483790482001406c828702f61a9c56c847b251609dc96093871cca50cc05d802f295a048c0ed417b8ed6467a06cc37904823bb4024800900de115406c809f11de05140c4818d0ed62844017807708fe496a06cc055173500161fd837906f60124242847504fa027404d82a907f610dc3b687610ed6496c8cf8385095e4984093800510e64d04307852f0a964b041074005870a3eec7df84370aa615f40ad92630c6a134c25883b7030605ec25980050c96193c390845d112e226494a88bf04ca0984290800d01b20c041a4890507c607ba002c34d069600141f0845f23a2226495788bf213203f429044b390d621a444f885f08ba117c324800104c912c643c887f10ce227c22e845f0c9600141a644af8aae1c8c08f8c5710d621a4468887b0a62169c1db437b87f60dea242c48b095e12148f844af89161dbc3b391f48903343c16580b3062111d623a84810ece1dbc902448188ea48043b5925a88eb122c38a8475090249f488b91f10d1a01142579209095a12fc26b91f920be1b1c73892070aae118c19693e6895f134c256c32d0849120638a848b090212163b5924689031dac23a8715090212142439150891f36a45df4487852604663468118890b155c2b3915124c2498c24284bf09ae49446129098890b0a4c21244818e22504223ac7112822120438a848b23e2012c3ad848508ea417a242c6910e2a0bb416b91e923560dd41b486c9241e25148eb86ef125a1edc90444818d22012c06b86910eb6027404d82a9003a12041d985af0b4e0eb418d8333090a257c36c8a42890b191c513892b145d120618d8333066227a44f7830d127225aa23fc0fd213111ee56c928b27464b049c3413b86da437c84c9247246a15bc02181b909ae117c994813a88eb4d0c04d801d0de6034449c8da9179900ae56c80250c8e00aa17dc50d160100ae01585af05f511a61dd822f1cae))) (q (q (ReplayFast.packedGroup 6 0x1ddc65941c7848a01bc22a8047094d03a607482491cb603a40378455008e07240178245038d072605781c785d6067e16991ce83234afc53040c780de1154063824111e903ee84b8711211503a60378455018e090402580e9270a0c4494c87d10d3e300c00e40e981d211540378241009600bc24580fb017602cc05783b103220c6c1998a228323026c0868233039103ee07480650f9603ec04c809b15463d74323823316f2311c0cf40fb86661d7c5e6809d055a191c4f48a270b5e1ddc51540e988aa01bc120804b005e03ec0c881cf08aa01bc120804b005e122c0e3831901fa425c07482d905de411c83880b306de2fc409c8310838f1154120804b00ca286404e82ad13f204e40e394391506191c5e641cfa4b20bc484541c79f261694531847d14ed06460578ef5016202ac3af8bcd055a191c0c881c7150604e49529276838f0c64605850d02724a945fc4191a4b20b648e341399e0a0072074c1fb01d2422a07dc4550482012c032809b100e03ec8ce80d70cb6019c1888b7b1eba0bfc1199453239d03ee22a804b0482201c04d806501ae019c1888f5d28ea3b32074c1fb09aa41ea063d14f00de115416c8e5b2206011c09c4065891601bc22a8065018e2dc4243814109aa1c44074819104fe03ec0e380470122536c81441c782820b6472d9103027302bc122802e81f7122c0638487038e010c5b880650282135435080e9032209fc07d845d114220d408981cf02f2026409c81b50e22121c26a8a5701fa1b7481441cf804e044c00c848b018e121c0e3804316e201940a084d50d4203a40c8827f01f6117444c88bf114208ec388844b000609f4037809f01e6148428e863309d6073c4f890d902de115c098854500d633ac611825b04ba2ffc00980e309460c446ce8482839f044c2438043026a1a8422e889d122e225c43388a11c822e142d285870a4604c429d853f221645440308cfa838f031c032814101d2064413f8287034642941778371224d064607480c721e20194175814081d3031c5b880650282122c24386a105160a5c07490f482bb0fa409940e98e2213542b6876701d105060a0828b052e43ca0a0d14f04fe4672063c0650916031c0c8814102ba49148ce8287038e0dcc1b7836521ba499491991e10086249a0aec19102ba073c1779234839f0dbc8cf8287241d05762458065018e06440ae814100de07bc00281cf050e462c26a845d113a245c39d82ef0e3a45d41b49160839f073c22e889d122e1cec177871d23d20da48eb41ef80960dcc1b7836503de1c4426a845d113222fc13e82ef219a4764021871d18264bcc0bc85af013e03cc29041efa44e435c8ee87a300861c74053415da2fe0a1c8f8836f05de48620a0c1410d0a1a0c0ae4141828249120c8c06509160a2c0c8867b0cfe46020c8c06505160c040c8848b018e07bc8d0834d85de45e2180c7150e1e46320f7c76705160a840f7918122da0dcc1b290b31d52458a0f7c28b054207bc18081cf09aa0dcc8b990b10f461cfa180c28b16fe45f48b8837306ca130c3d190af22be45ec93483df07c219d48ab41ef81d20bbc8b840e988ba03a49c9419185160a84032848b06de0dd40028b7f22d242ac180916f22da49f40e780e91465031e063856d018e06448bf938106e62dfa0c8c287051647c41b9857121a5031e063815da3060a2c92340c7818e15bc8cf82a122de0dcc85a40c7850e0a2c063406584fa122c0328b23090e03ee2b680fb02ba0a5c87a415da33e03ee145827f22a1031e063856d0ade437a063c3730699019613e8b2300c902963c4861c80cb09f40378b710322120407d82870516068c0328047014a440c17f80c7065605740f7809f020a2cfc8a586410c6a2fba0f7c04701324b5c8a58c410c6a289a0aec533274a0c3400e83db0315031e07d848105160194052910305aa449a052c04700de1154122945b015e111401780a5090a06b41a8831126a6019c1af9338814b11540378047048a02bc222945b12360fa4052831100ce1caa052c44528b6038c20a92ae80cb03ec14584810322122c2438b71205200fc07e845f113222fc032914b0c6a0cb4290406581f60a2c240848b090e0644814803f08be225c176912705ae440c122886700ca005c0248d0f214a0f7c1f4910b022a0a048a8406581f60a2c2408b710916121c0c89029007e117c44b88a1104e0bb489387b7113222fc07e82870346112c001806f08aa029401780a1018e0cb416b851d0a42440c31b86390d9202ec059848309e213bc1a8806506e24292032ca0b2216219c720823b036e0454405806504ba07bc0ae435186220d26033935082bb390450582cb22160f7c1a8872102b9029607d828b0902122c2438191205200fc22f889711420bb48938899117e219c2258113004e2dc407e828b04760cb416b851d220613ac68783df07d2442c1a4825d0026029440b8482890b038c6f740fb89020644245848721e219fc87a845d113a245c3b3889912122dc438a80fa89030644245848716e201bc22a829704fe363c44c88bf05a64564122832d06560ba41738521206e45d431a8047015e465c01781df14890f8e36484808323122c2438b7104fa01bc22a84d709a612fc24284830c6213dc36383e30d1a011414b827f01b2118c8cb8007206e225c738804701624bdc46491910b76) (ReplayFast.packedGroup 6 0x4dc220844303ea1f444028311060104de20d840f0eee070400e81370cea0c34180d15304ef3d347fb8181066627ea09bc3b119660ccc52c40ad809601bc04f88ef045e34541ba81970ebe0074101816925160c42007c04b00de0ab4007809f079a062a007c137055a0c049458393001e096c9df400f826e0ab418086a71e3202b494583bb001e4c2c025848b00de09dc1b780d70cb60cb470486a726320e3c9c38e65286602ec1fa879709750e3e23e834d902e0ec407dc329189d02b603786a72632038c219804b048211540828077041a00bc0978031835a50cc0ee400f86020ab49458099026e0f04018938703924aa400793b9116500c6156830126164a2c1c1813700de1a9c98c838f06e63d341a6836f06be0f0478c80e3013210cc025824108aa4ae401880fb0256083408680ad005d03ee082823501f606e45948b2d0b5e2a3a1c7c3c106e6038c21982ad0742122c5cd8bcf0322169c5e092b900622cac0ec8bd115a64efc10d82351e71086e09581c7021900c6025824108aa089c01841d9a572148c10d85ad03b22ee4449858b283e222c2eb9427178d0d7e93987f0869b1c54387925d1286477a180c13701c60c4413fc7df04b71f443b8801c826f0ab4025813701ad073e29d858683932ac4559417b813e0f3436a4137855a1d7c1568f5d013201bc32c93190cb60ab456c8057004e0194245842d0c8e08cc1b9836f088e0d941e787cf026e07f410180e5020604cc2448545097a0ec45d2929f155504de04c812b02f62b740b7859881d315bc2b690e08157015c032848b01d204dc05584610086155c2b69149024e42a20c8c09b01322ad20a7c5570ace450c09390a2826f44d4178901f026e44c42b59361024e428209bce23029e009c177911d123639840ef90a10382156c081812b225d03a602b8065091602ac22e913521d208ec34d86b1121a245c483848b01d2049c897913708a21c6c3b388fd0dbe1cda074c48b192a428489b8587296604c488440b5800a2f3a055c89912121ac435b869b0ece43d202bc06501d2072433f80ab016a1c5402b82eb09aa0bc409b845d00ca03a40e480b500ae0bc426a867f05d61c5405585670322409c87781c70ec60bfc8804191839215b402b80ab05d60bc481681c90ade155c05a805709aa019407482eb0156071c16c87150cfe427487190ff0ec6298417e818f813a02643af41379132242416c86b10d3640540e390e280af03a405a87150156072433f806500de115409b90f30d361ac4483890f252a227c0f7902b038e441417f8763254612fc2698463227a45342ab80570162451c3378dd0826f03a405a8715039219fc0328045026e118c2b691a10d3624a209bc89912120ba416986b10d3640e40e3915a816b02ac07481c90cfe019405a9141231a1a6c09b86b105d2063c2744137921e227c09b818f838e24da05ac67f00ca122c38782eb21da1a6c358890f113e0b6487e81c7204a3aec0e740ab8156072405a84d501d21c3c032818f03222e9a0fdc09f160e25020c8c4d50cfe1c3c03286b7121e227c22e856d0ace155c2a98895263a2314037848b013a026c15681910ec60bf40fd825b0b5616744fc8b110a1a11f4580425b995a18cc40185190ef213ac124c6a30e9612220fdd0d90c8e210a0c8d349216a4654530919a831f01940c782ad0305063e07487670ede02ac0e480b509aa1c3c22a806f0482012c017867f00ca064434d87630d620bfc487889f08ba22542d681fb156a42fc0c791ae83231d9c3b7916f06de0d3205ac0e9032202d43b3918e816b064407480ab0e1e11540378241009600bc0e4867f00ca1a6c35880b505b21d9c2d691cb03f7122c0e380bb07622e9c04e8af48323072407480ab0e1e019433f86b7016a15b42b790db06ea0bbc91540b5921e227c4839295015611540378241009600bc07481c90cfe019449f84630b12117405a903521064a8c05d82ff208502d622a806f0482012c0178057015e46148e182ff254502ae22a806f0482012c01780e9039219fc03280ab231a1a6c0c886b3120e243c94a889f026e02bc8e482ff254602d20c8c76724b904de33f908d007e02d6231856d24b902ae22a806f0482012c01780e9039219fc0328715016a213c0c886b7121e227c0f7903900ae02b40559189097e04da0c8c767234104de003845d112a155c2b390b3232606448cc40b581d21c5422a806f0482012c01781c90cfe0194245869b0d62243c44f81ef016a015c0578ef5026e11743b182ff0ada474a09bc7150cfe1a6c358890f113e241c94a84bf09a6471492782ff25462dec231809d0aae15bc9268a6121a902d633f869b0d62243c44f8907252a07ec1d88137017602d4824830b05fe2dec95182ad08c641842a9855710da42441c7905083f711742b6909a83df135c0e7c03f08c107260748065091601bc22a81c924861c540e791bf048a071c83e80fd05d244d4025802f01760ec45d3809b14ad073e24581c9039e0b4c89a41cf891607248c082ff01d2490c38a8065039e0b5c83e41cf88aa01bc120804b005e122c77a8b7b055a47cc3b78777181907260748065091601bc22a870f05d60bc416c82ef039210ec82091b10482012c1b7802f0eee46a477a8bcf0136454a0e4c48b00de115412281c7203e4194025836f005e415c05d876f0762)) (q (ReplayFast.packedGroup 6 0x1a9c78c80c708fa1c24a1992a5274602ec01781ad16e64c8c4598e5b0e2a03c41948ae515c231d2078c19115be2f22063c019015a038c02b86a7009202ac78c8091005a003c245806f08aa031c01780f1038e02ec9918e5b07621c541a68ba681e34efc0bb81050611031e0558019015a038c02b81dd270e01bc3539319013210cc007848b0a7604ac1198235020a396c0bb8715071e250202bc019005a01bc02b943706221f7c34f870300ce0982056c0ab00320124037818b0c8e031c023809f078a4a2c0329437015a0ccc89640c78156062c3238049001e396c38a80ad0d4e2a641e283c71f661fd423d847d06562ec42868bc8815b00640329437179249ec50c40ab8092003c04d82ab00ae37bc506801900920aaca1b80c707b2191c04d945f0916003c02b80ad013a09f417e82191cb611ec1c880ab01fa03c2063c04901360aac02b8def0916003c024801901360aac02b80ad286e031c0bb40f185d641f43b19038818f205c1d88c4f065e295a056c79f1bde1a7200cc049005a003c03780ad00ca015c00c8027018e1e7c18d83330d3a0b9c1af891b031e04dc04d8bcd13d20704216864707b203c44a44137826e0c6c7ae864716f104de3af8099026e0c6c9498b7d0b4a16ac5bb830116e904de2d7927e818f012405680570032019403780c7013a02640bd40c7809202b402b801900ca01bc0638137013e053c5e48647160e0f720a7c049015a019409b8ab515be01240568065026e031c0378057003205bc0a783dd04ee07ea0a7ce0b079e2f3a09bc04902030f2c07640f188aa11f40789302818f01240568057018e040404d83c307920c9c42185a71169040602480ad00ae031c0328ab517820f042d38bce818f01ac09892b8817b2ad45e785a706aa01ac5e040ad85562b62024c04901361ddc05680051e1501263bb80ad001e012422f8005066d012602480bd25164b043bb80ad001e122c063879f1fee04042308f4d000a0dac5ce843706bd031e3bb80b4817b01243bb80ad00ca015c36c813702de02641d18ff7179e06442d785ad07c101263bb801d0eee02b4016800f00de1154024806500ae0ac400c8027017a026406393e10d461224a1b8f5c817b02f4024800f0562019405686d5286e205c18640bd8092015c0138019001e0ac40328777015a00b40378455017a122435193e1029e031e1d18ff71e2902f6a1b92a501ca1b52024d38700924aa423a8ad880934e1c05e8ad9274602ec27b84eb0eee00b4245800f043201bc22a8049018e3fdc22b87f50c66063488c910f2226135428c88bf1132117444a8557041d06367fb829723e24804906804509aa14643a4931c818f1ddc056800f09163fd41508293226644fc26a80c7029f026409bc005026d031e007879f227e122c89982190fea18cc28c88bf1132053c0634049a51601bc353931929561ddc016800f091611541a5879f00920404017928f08c23d349568125031a0e6c0e4809f0f9e4eba1a5cbcf1e2a2f0421c85a30b3e2f245dc883926dd02f69c386a7005a01bc22a827d013a025404d847504ce4e8c23480bb0da200bc2408ff70eee1fd40379319091602f41908d050b4233d40a6834a89031ddc056848b001e257c0c182f90f3e040425681190aae15b428a925488eb026c13e8777015a060c4214469a70e4e8c22a806f012a00b405d802f02620b7c007837c88c315bc08c445f8f3e0a4c7fb4457815a02640c543018a760c02016c243005a015a180c16f08ad09de3a5870a829f07bc22e88952052155c852814f14c2451210cc6870d4244d433d9132815b1ddc056414b83ea1f0a080c45f0e2a3d42056c3011bba025404e827d015a191c007806f08aa01ec00e8939030604043cf827706360ccc34e8a2b13f62a146d485ab005e07040a58a7082032a245908d1722a6347410c87ef08c2106c2078b6f286602fc2fb8cd928be036c0804461a2a62a2400e8441268207d45b787c3017e1034957907305d6407222fd2410e22491219acda903810c06056806f08aa0c0402b8019004e00b404f822f02ce05140cb4301a5160c040ffc80503fd0c0694580ad0c8e01bc18087cf0eae4be4117809f00921fd2180c06f251602b4180801708d2027a180d28b015a191c180809300920cd40ba87f4866b003c0568301008e01240bb928b07360d4c24586750762001465940498092024c007879f1fee3d34149818108ea2ada180c06f0d4e4c649458ad90486115404f802f251e08bc96a8196815b191c21684550122026c1198ced0f9e1f443e98805015a090c56c928b01c64c8c9df8da910b2071a056c09b0132019402b80ad1fee07240b78599024e3d340c08005156d02b604d843a801f003c056809b06020cd43238ced100a009456c80650877064479c8bce87c32f245dc93af0a761f3c2cc4335860202b404d800f000a0cd45e78337865231ea19ac00f0eed0c060078ff7015a026c04c830100aa00941ba929303023d32180c00f06021ddc7fb80ad0136026419a81811e9a0dd41af8437065a2e7219acae7066e2ada180cff70ede50443b5871124b504de5db813706720cdc525413795120cd463d40ad815a003c00287771e1502b60078005091602b404e82a900ae009c09b8123024a0dd40a493c50882110c3bb81f50f9a1f4418883f50592454c92b835e826f) (q (ReplayFast.packedGroup 6 0x26643f98023025e263c714899d0f061b8c3d4892f110604c40c6c2470482054420d8376826304bc4c7897b05a64fba07ac2bf057a0d0c1a0824d04963052011c02300fb04bc4c784030802267420f897a8047008c4bd82470482301c20d899b06fe056c4c98735083e2672011c247048204c44ce818d12e210741bc837f07420f2c1dd8135131a0584990898112e204bc4c780230036253404f807d1a9203d20c6c1311c522672098c12f131e085c10c8971042208ac09a8231031a211449a8131133108c62eb85f7046e265a115c3cf0437091c120837c8433345410b41318fda04c210bc2470482266c39a8993041e25c40ac83cd06f9083e4cd85af0c8e265a0fdc211106e0632097c247048a103c1f881f1025e0fca0f4c22b0c22078a0f2ccaf1916142ca2841dd87ea0fc4367884883b30f2c23f41cf8d361a0414286b2838f0f6415841c382a2056430c40c7900a110c1b480c6834b1ccc396879c8347274c843923d09a241fa0c8c67d10b9063e33f8e3b0d324cba0c6c40526f9037637f80dc82f71fe428586fd120a23dc10b416f83520fc20b5c8050885057622984550919053e20a93e8828f105416740d98822036209dc39304f104de114877c809308bc1e2816900920e6a098c6e3154d04be3e684468247143447d40f19002104c9af935281b349d49c740c7878e1d341cd81f3247102f60d2814903c902d6114841b03c901ce5d38331171d01ae893828b21cd01961e28acc8063036478d81a2801f438c1459102800b00147ae820500610016018800f000a01bca1b82490ff9003e002806500d6062c00780e306a101ae7ae806580620014007880500ca1d7c1688351180601ca032c28f006300140328123025e00c4323843a806303c40028065025e02640918ab5179e2624048848b00de11545cd83b30b4e2f0431780b507ba10c405e806b100e0d9c01880c6816b048c0028065016903c6002812f28ea03c47ae412f82460014032812f01262ad45e7818b0c8e3ce2097c123000a0194097813b179104be037800f000a0194091809f179e262422a85a30b522f045dc816b031600743af86f3062250e41868c2b271a07f4073814702ba343a093c0772565049699086f2824704940918f89001d04963af8123000a003c0928801003a0c4418681f504620f8a092ca1d000a50dc091864700ca11bc0928a1b28be2ecc5e586fd01b6088445c85f31751049609280050246191c032800f091601bc22a801d06a22ab40738127012650e40978333142a16a450b412f9072073a093c33303d100ae0158446824b0014a1b800f00de0b442444123800a03c47cb40f784c21a7a078c18b003a116200cc30327fa343a002d28b003203c41dd80050eee3eca078c0190315031e5e88b9b03b22caa024c7cf25f100b699c86770d921f0a00cc45500de090ca5586a72632024404d928b15b2038c018802d003208cc67693230fa24edc9df92a904360772018c1a7044e083408680c9251d006604d8ad901c600645838235003a04349df8a45038d0066007809b15b2038c048809900de090c22a803100920064439812502460774a1980ad9bb21bca024c031005a026c9458ad90122090c007848b00de115402480ad003a4efc06380bb0cea4edc16f8e630f1a38241fa87b70b05031e04d8ad9251600b402480ad003a4efc018809900de1a9c98c8243091611549548e6503ba4b043ab85930a7603dc16f857d038e0b04002836b167a031c1d78ca90386479a063c9df244a4854270906a80931bcc0074031805a003c04d8ad9251601bc35393192956122c01886f3015602b400e93bf0092031c3f487571cca02ec18e40c78f5e162a024c7b30b1500c6016800f01362c8c945809100de00c402480ad8e9a2062024c06f001e024404d8b23005a00c456c928b0d4e4c641218455003a4efc024802f1a1e06b46db40578fea0cb40e44049a5162b6435382c1017602dca198e6503ba4b044bb878b150e174a018d28b15b2090c22a8777003a4efc01892c1257204c401782c108460e02018d3bf0d4e4c6422a93871cca50cc05d8e6306f900b6007809b15b202ac071928b013201bc35393192956122c78c83930062009c12d93bf1a1e06b41068233046a089c02b8e65005a0c741e089b506522b72016c02715b24a2c1c9825b277e343c1e08127035a4c2c56c8dd9029a0dc41fa87970c3600b40248acf065a149463d4057813600c402b800e81571b0c36493be80af009c94592b9025e0e4c56c825b277e343c6db86f280930ca402485ab0b520c82024caaf0b5e2eea018c09b25160e4c56c809100de1a9c98c824308aa00bc12d93bf1b5202ec732932301364a2c95c8ad908aa01bc0488243005e0e4c3538f190742038c04c931929564efc15c82c1043608d4113802d00620ca419883ff11ca2ad45c58b2b111a16ac0d0888317720f9c07b8785178d00c695c852308fa00c41968b91164e2e1c55485ab0a1606845c980f7064a2e5a018cb4515ca30d401885ab18c500c620080f718e250ac0628c4e805b00b463a832d173100b619483311791006601784a502bd003e007802d126e28340e38def001e00b449b8a0d038e02ac00c84330092038c082805704b21a9c78c8933041a04ac018402d815600642198049005a003c0378455015a026404880e300ae) (ReplayFast.packedGroup 6 0xf54578433b8bbe17dc65543398b4a2bc2191c7db0bae0a3a18fc5d70fb61f4c37987bd08420bcc2eb862f0c5a29142a88585012f015c3168097063e17c4500431f969a17645a442f38cd61974378405785e6015c26084c71e560bcc02b84cf0982002418f81e71b4e3d2c029848b06450cde317862d18122b142d38c00864700246aa829100ba09643f2820b03f2043c1888e491d3e0bfc6c688611046057408482b30ebd0c2e1858860863f0bcc02b84c1089e00240a987d30fc218b43188f8d0ee219f43b3831f1f063d4c75082751d8608fc38e94b3123a23f424e849f19a10c7e317862d0b7a16fa185c82302b90bce70a82f280af0c8c19b866b06163dac26d8da50672122c7a4862b0c5e1f84379831f0ffa026404d80568673354c7b580090c5618bc318849508de4e1c0f382910d820ce408482b28673081c31581f90c6204d40bf819505490cde18583278d1e1bc2192c05d00be079a191cf2709a63daa18fc62f0c5a10f46f785510b1e3dba18ec71b0e3a0c567978ea11d710c2e18584d9099a3daa185cf7b09823e2a179c62d0c624c1c1798dbd09b63e2a179c4d909ca369a04bc62b0c5a025c5af8b4f0bc22d9a04bc62b0c5a0bcc04b8c9286132d8c2ed416d9ce6099c5b5825104a605b410b824a8603159491b42df8c6626ca15fc5a50ae9029e34680450ac2029a15ec89d1132245c484929a8577072c58e851285274884266922e851f200420e87bc84ef02ec36882cc83570a5c340803700be03fc7368d2481634bec32d93a9260e1e4c05880531be60344982860b062615fc0d542618d1e1832000c001001a04f2047c023085e08c4047810502060d641bb83f50fb64ab20d9d2fb0365096e38a80ff010a2094488824d8d6e192435a415d806a52e2016c15d0059092e0ae9438837f05740df41af82ba06ba123c15d177d069e0ae81a6848b05743a3424382ba211a11bc15d13fd08c60ae83ee82e305740b8422b82ba1122111c15d100d086e0ae94ac828705740a1421982ba4bb210bc15d2671084e0ae8786841f0574947416782ba059a047c15d011d00be0ae802e83f7057433b41eb9eee454a0e9c1d305a64faa0e9d0fd05ae40920b7c16f2505071e0ae84331b524c040e041c582ba0244247810c831b0c140bb416f85d20bac84d416d82da07120b1c15d05fa006c9c240618c4a0182097c7ef120503d62068e58812f17ec2f44029874a21ba011c023048a006c01482bb048243e4330866f0de2025a014c247048a03d49bb81ea804705bc123824501ea4ddc01493ad00460ff40b14023804605bc07a8029275a04ba011c18d004500a60148247048a03d49bb801b04821984337824513521bc415d940a81cb039495241639352269428889a6825f26c44d585111359008e01181c703f604bc4c1820f135a058c0e98972841f03d49d6816e83f7008c18f801a804704bc01183fd12a5008e123824501ea4ddc4a88023038e268a0e9c24704820f4c1bc416382de091c120815102c5071e191801a82df05bc16a82d3038d05be123824501ea4ddc0f58245048205bc20090f913da01920c6d32101e905be00d831b12fd03d600d80f5057605bc12281d3031a46ea07ac0f503d704bc00d831713450636122824102de006c15d82eb21f103d607a8247048a0fc40d489ec81eb03d40b7c1eb025e091c1228409081a06340b7897c83d7006c0978317136d071e00d82410486091487c82ff21cd058e1e88376825f00a4097801b02630c544c4412f804603be119821280530c6c00d402380460904123837880470f2c6fe801b804604bc00d92cb038e03bc2868962803707ac011801b048609149658aad0616252c3e8896303ea4b341988952803704c407981eb0046090c1228aad06161f440fa81631306111c1208661005219bc122801b110a107406686ef02ed058e011812f0262058c6ee83d107a625ca0b1caad048a090c18581f528f104c609781eb004607ec19d83df086a03bc4c4813101b608841208243048a2ab418587df0df21f640fe82031f72267c0b183a1074a0abc04e897482c71fec21388e50446224c2eb88bb09ea13cc23784990b36174c4e889d90e8a058c23941fb80460cec1238243048a2ab418587d90c2626a2077c0ef139104be097802303d6261c4ee8243048a4b2c556830b12ba1f440fa833b259a26b20f5c02301de4b2c0f581fb038e258c28689c883f7090c1208b7083d7008c965812f13ba0ce44ae41c7825e008c07781eb038e25720f5c12f004603bc28b850f1385071e2858956831b26dc20189a2826326c41fe89a881df03bc38481ea825f008c5568243048a0c2c0fa8aa48047008c4c88331133103d6120824500ca01f680e82d721f1019616982e9207d008e03289710046260403e899b079616bc99e899680fb09041218023038e2602011c06512e204c44c6816100fa008c097898f128e090c1d4818d041e03d420e8c07133a25ec10b821b157a04d411881fa842f008c120911a841f0f3c0c640f5848e09041218245221a47548d380f522c90636032820f12e104c61dd82470486021e1cc83970f9e021a032c247048604c4032898c826334541e6818d12f604bc4c78e29133a1e0c4cd89990fe601f401182410cc219bc12186ef0dc61ea4497888307ca04c48798385223104c603e899b079a))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c7a28e070aae29547d142838bda015c05c856d0ab2378452a8f2e83270a5408c413f83f2081c09f81350326351402c8e17051e00dc1418edd0512208441880971dd2045c2ad813c812f015c05c87d30c5618bc3f0857b012d0a2601b80830ca222ac143c29d00110a0e34687e71dd23a8477d84251d6504fe09f8dd6837b00dc14187a6827f081c3e9862b0c5e07e43f0819b012e015c05c8a551dd2016470b862b0c5a160477d8edd0e36029c3cc815b0c3901660848059037a0a24774828704fa04fc6a28553006a0a3c08b813d105e207c455815d00ba1942144c059027e06f477d805701722954750857b1bae3acc76e828f08490a1e02c81bd1a8a0a343e9862b0c5e1f843ba81c905c60a1c3f080590fa606f47748775027e0a346a28057017218bc2c78289162616041478dd685c70164535800885133ba477d85531dba161c01c8dd306da225c1a08eb2850f0a2432841bd80b20a340de82870fc21f4c3ba862b0c5e0a7c0e442878fc201643e987751ade1dac0de862f0c560a340e4820703f24be41d182870736194c19f8369023a352c2c7843718d906f602c800914d604243f080590fa61dcc00481bd04fa0a3409f855300ae02e410382e302fa00d45738337069a3c7c1b4839b1daa2b4408a8385027a079c417881f0ccd0d362038409153e1854592433780b20424171817d006a002413e867d269a4ffc0f342e38012054c129827d027e154c6b7867d05c6079c226834d1a8608fc38e8336869b00246b7867d02a609f409f8553067e047438d8de306974a7448f42e3801235bc33e81530212094c13e813f0aa608ec171811d08a21c6c19bcde30d5e247447e86b90db61bc46b442e38e3a0e145b488b71bc506f602c81bc851b016410381f9033502d6103862b0c5e07e405a42219ade35642b08d4c83c3054430c413f80b2081c3e9862b0c5e07e43f08775016b066c15d40a9851a18b43188185071221044108825106222842b984630d0a38046f68e11097e37aa02cc13f04fa0424153884f00b2002433f804308b6054c10587e506220dcc17181e1064a08842bc80b526e20dac2a48e5f1e5219ac4248f8101523ac20f0cd6f0af207846b7867f023a1c74609852914650b8e09f8109054e213c02c80090cfe010c22d815306e6154c1108d6f0b0e148c3b38ea90239078638d81170cfe0b8a02cc05903c10c2e14d81fa80b30c2c02c813f04161f9415383110fb607e4100836f06ca0f2c1fa8bcd059202bc083430b827e0a9c42782ff06160cdc16c8d68866f04fc10587e5054e0c440048373040e1f4c315862f03f21f8431686311c22354c0ca87711ade521c3b3833709362fea185c13f054e213c17f8009021209f4192830b1b19016609f8d3f0212002413e836f1d623a3c02c82ef1d590166192803500b24e242a9817f0ece2c7a0f0c13f0012054c153884f021209f41b987e50fb608043168631069a3534192836f06ca3ae41fa811503c2384479380a907c63a52054c44f047602a41b041e19e020bbc79f41b980ae02e43ed87d30c5607e4100862d08c904fe0848373040e07e4100862d0c62065499383791c220dbc9a1813f03c20d2c7808d4d1e4e06e454b434b86f24d0c993813f06de18c43168e1106e60d3408480090cfe17b41a584cb1e0e354c0dc817f07ad0d2e1b9820703f206543e987e10ee20d2a1bcc7d30fc20dbc3b887db0fa61eec02b80b90c5618b430b861d264e0dcc317862d06f239442c34379a64e081c0fc8373032a1f4c31787e10c62124c9c3839f110a0f721bbcd4d25e635ba110c28b06ed0476317862d1a8639446ac40db9e8a35bc3bd803701b652d208dc09b013a18ac31882a5289e169c21e40dba61e020e01b805d0506020a03fcd210e36015c31086fb06aa017c2da853108ee16cc03f87650236047406d850d04424cb431d4377966a11b21b5c0f900ba19fc549871709962eba1afc9f713ea168c4fd43559c72163c37d4291a57a225c43381150e3a2da434492bd052222741d68ec8869b0d3402180391a610d366f080351a990d0e71c86bf1b910d064648ad68677054c6af431f8e361c7418f8e3886731aec35e8e2f1e12383a191c62f0c5a3b447288f9c863f3a847094309822a3b52148d2bd008630e2147c17f030235120acc259137e0a4469b40b58c5e18b408981170a963e8a04bc7750575015e05a828f036a025c0ac80570c560c246568343051e06d4191831e86130a3c0da80570c5a0c242ef8338851f02d4147834102b6015c315862d0676329465885e319250d061a0828e869718ac31794868683175c561433b867617bc2ec8caa867732642ee8c90851f02d402b8097051e056454a428f80ae18ac5a785a50bb506f63e981f925f102d602b85d703f2080405a81e3037a0c241478b510676169454a433b863e015c18487e106622d0419d85a316a50cee1ed8818851f175c10081f9016a078c3168057037a177c653831f0fb60cc41478c4a837b175c10081f9016a078c18f827500ae18ac6568b4f037a06ec6ca841d06850c7e02b862b0c5a0c7c6588ca50bd62d3a18fc33b16aa17745a640b5863e18b402b85d70c56080474b9335068232c465285eb169e02d41a1c33118990d062eb831f1d2e015c6bd87d30fc2168c2d283410bba32dc1ea8af886831f4c3f0862d1952) (ReplayFast.packedGroup 6 0xab477240598bea0042026c011008b116c66f40418022116c1414011807a015c05c87d30c5e1f8431686310082122c02680111c224e242bd80090ee201147c68f4b1ed63e0c3b3858f11c5011602c820b03f2011408640598fa61f843b880090c5618c421e80590ece517a022c07f0089016602b80b9008200f40268011271215ec24580591ed101163e987e10082015c05c803d00221dc4004804d271215ec318862d1c2218ac31780830d820a2c47381e70b1e10f404c94870fea1aac02240838fa61f8401e8771023501fe3e987e1007a00443b8811b26850046020803d09161f4c31787e100121dc403f8f8d1e963e2c0418f830ece19f42c780111941020e0208057017218ac3168a550af6157c30b8619084206e203fc7d30fc21dc4004862b0c6201fc3868fc70ece079416f8a0480ff010401e87d30fc21dc4004848b0c5618bc31887f528a21d9c7b48fc7187e3e044448f29161a01662c78fa2808b18bc3168631199233f4283849b1ed501061418f45063a01040228179001219f43b3873b0cf216e2022c0410fa618ac31787e10c6201146628aff0b4e1dc466b40459e5601041418f45063a00f43e9862b0c5a01142958f2304762d5c34b88ed001219f43b389e10e76343448e891f11fa2424250833b1e4e1c3470a8f3e808b01042768f271e1238544448e951e7e366c26e862f0c563d1418e8283047a1a0c35e8d01089a1cec48e892311fa237423885b080831f4c3f0877105063d1418e862f0c62002433e87670e76247c484833b0082011415f8b02808b142c79540419e8a1d9c01e862b0c620264a2f8f2a807b016401e807f1a9900f602c80410742081c0fc819b00ae02e43e9862b0c5e1f8422d8d6f0eea1dac15d804514aa00f203fc05900820e8410381f903361f4c315862f0fc235bc3ba811f0575011602c8d6f1ab2088438d804480b31f8402083a10fa61dd410381f9033601fc14c805900ae02e4315862f0c62029c2a98185290e04640548f450b02020c58781c915f502a6020807f10c60c9400440a78fc201041d087d30eea02d204bc71b014d01fe02c807f1b9234dc02083a1040e07e40cd805701721f4c315862f0fc21dd472a82bb163a0c7c3b5858114da388a03fc0591a6e04d403f80971d420a3472a409780b234dc020818500fe17b47118035026a38e41a181170fce02a4416864b06aa2c5203fc0591a6e00d402081850742081c0fc819b012e38e42ad8573105a20bc40688c9103e235c1c4807f1ca901863f38f831d423e342128ec2808304fc06d8d6f00c2016469b82070c5618bc0fc813d1a6206542b88041039627c40ac871d0e3604720acc0591a6e1a2c39d892510b60cb496c413d80c2015c05c8a551ab21c6c2ac813d008a016469b80570172157c7888d2d05ee35a2022c0591a6e35340228376827b015c05c8a551ab21c6c02c8d370fb61f4c315862f0c5a072c1b881510c361e643dd80a71e223532030c0591a6e015c05c85531ade1a2c08f8d4d008a52d444b889d10ce245c01e8a551ab21c6c51f837106ce352c6a184031c3100f602c8d370aa6047c6a68045296a227448b889710ce228468f8d310b0e148c08e871d084a0ddc030803c823f016469b868b0aa6015c05c85810af634c46ac80410e36045c08f85310b1e194c00481530ece05649fd411f8aa6015c05c862b0c5a234c4648835123a4aec2558a3e81b7276c08f855301b5047e02b80b9040e18ac31781f90c5a0aec0f0819481b704fc08f805901b604f41b88f1f05ce395209ec9db032618bc0de813d162506f602c80831caa06f409ec17f1c0d020e02b80b90af63e8c72a8e07022e163c01b817f0105036e09f811f00b2015c05c82010b4e036c0e1857b1f46395470381170b1e00dc041c13d0ef620bc40f8082838704fc08f82010b4e036c02c81c281b7016402b80b914aa16047d18e550b1e036a100c1930fb618ac3178201050e2c3c0bf8e0706e20d9c0ad8f1f07ea399c5b2428793b6064c315862f0c6216bc57d9487039314147c641c39caa06f67a28e070b0e1a345c28ea10611064e10381f928d1047e09f8057017218ac3168193038604fc0c9836706e204d40de89db00b2015c05c862b0c5e2c7415d858102b607241448e131c46387408f803916864bcc3448897113a219c4648917069e2f4c17a85a70b462a6a0e4c0370012054c3b3829d27f5064e0c981bd13b60164103862b0c5e07e40ca8b1d051e00dc34581c904fa4b6442b89170e761d9c00441c980b206f40c9862b13b618bc10381f9032a2c74147828703910a3e6e4803502fe0d0c41989231b720022146c28f1c25064e02b80b90c5e18ac4ed820703f229540ca82bb0af601641468193051f3724711817f0849064e4ed828d00ae02e452a862f0c56081c0fc8195057615ec58e828f02fe064a147c62b13b618bc10381f9032a2c74147819383263782147c68b0c5618bc58e8115052a49c2146c057017218bc315820703f229540ca82bb0af62c74750852300b2384c0c98314837b276c02c80570172081c315862f03f218b43258719063e1c7438d828d032a0a3c58e82bb02fe06f417185510af6044c5c2831c85c70a34147817f006e2d6c004829d29790a3e317862d13790a3602b80b914aa0d9c762428980ae02e471c8a551b910a0e02b80b90bda)) (q (ReplayFast.packedGroup 6 0x66e22d849682e303b47ae4157920e243c406889f02ae46cc24581712361064e17482e7010a41ac838819302162f320c9c2e705d2019413b90690d020a5c38a81ed09f20aac819869b0d6205ce483890f101a227c0ab9067091641940b8c4bf1b1d05ae0238e48811f011c03680a681131dbc8384085810a01540f682b7032602160cd875f056e1d7c046809505d2022404281730562029c838808f088620140f5876920e9029e42480af0cc605ac164408f85d202140b990710eee029a044c08902e2023c0cdc08502e6449c5e6876f088620140f5408f810a019404482b70136023c04480ed056d029e3b78842810b029c0b88084814f064c042c2ed05aa0b9c0429017179a023e9a080d2810b1ddc0538055010a516c0b9808f02e3026c15b408f85da0b9c047927882872fb418d8c7a814f0214a2d82ed05ce05cc5e68443100a07ac047d0290ed240b2042c0850113064c3af4085876a02bc16488490cc64d1c0b982e705de3fd413b8437011e050c079805501120abc7f380a7002a013c13d90a7070605f404240a785de0b9c89e83b5086e05ac070826d00f201d4281913902e2029c06a4171845a45042768c5b18320eb456d416b804600bc13d81ad06ba0772044c0af0592008c02380890462059c0ee4143876a02bc74d814282cf0d64017414383360ed405782c91092198c17782e71c9605cc01182af1fce05ac0a188b502fa429c9e2804f039a077405181710169050e0d280cd02ce06a49ac80a30285069600a804f171a09ea0b5c3b5015e0b24424866305de0b9c72581f103e607d40ee8059214e05f445a8225255e00540b5419b876a02bc16488490cc64d0422092af038207c400a82af03ba05ae1a9827a811f023c0b58bcc811f0ed404782b682e705cc17382d505de0bb487b911928b6406a0c9c0551eb905ce88682d305d60ba48d391eb28b641520b8c35d058e00ba0b4c2e10efe0be20aecab9084505663b48de30542247c484824c82ab02a4a38415383ea4f8a0a2c43102d200f209fc14502aa058a09ec22d01c600f2095c2c103624fcc3e141278d1e00b2060d2730d61004e11f81730026205417e885110d61ae41a783df0595028e03a80710079018e1b291db246e1c7413e804b013e0dcc867806324361a2451980430af210943ad8463112e20344338b6907060f74012827322ee001412e825f07164872031c373219e48dc245921d245248cc34c867d024e52cc48f890924e61ab201fc689007e1c7422681150af24af4212811d112e227410892f3036e219c48b8b69069e1cf40b087830fd61eac44889210146018c425405fa64e09f402f9232810b021409583b680bf049c993813d120e243c488929510ce208c40d805f23d604fc7ff82a922ee0304867818107720c5c10a848b243903061b6923723b619f4060413f830a021419783b880bf4c9c15683731ffe433c91b805f02b904f60939327027a47ac156837307a20f2c1e98fff219e05fc29c413d824e093491b867d0d661a6c8bb82a91ffe0ccc1988185010a0ee4095c87d1041049e3b39236823f122c90d92370ada001413e82ad023e44a44ca890e823f48cc91492370ece49cc126405f80b6017c02e921d22ee1a9c1538e7f04f104762bc88f92652374a08dc3bd02e100060009414822f00040e3401980020062084c001024d036e00081d6818700041044077800201da05cc0010e4902d60008c32815300046c240a78002519a041c001043101fe000812a80b30004963405780024d6a026c0010425011600092ac808300043f4403d80020832019c67d06961cea008d03305523f42004c3e906a622c2000c001006600040088009007a310c6ba403d8aa6000402b80b90c5618b44bc82748013002401e801100b201140f3403d802200f433f8008807b004400480010212020c22e889d122e0a2472a871b182d002e32a864f0952002c23c40018002222470a8499007a3f1c6e182e5175d00f6004804d0ece000470a80410022010c00480a728522264484867f02a61ab4519870d0e3a0c8a000c0410022010c00480a728522264484867f02a602a40008f7b0e1a1ab43b38f80800302a400880430012029ca14889b122a2264484867f02a601fc2258001007a1ab405a81e704760a1472783390dd6069472a40b58152000401e8041014e18c4614403d808200440218009014e50a444c8909112e20340a9807f0e1a1aac72781cf03ce13b47e384791466002c32a80c28003010400880430012029ca148899117e228441a8897101a054c03f803d0e2a0a2c0f3884f0aba13b423c851d000203cc0bc9368815301fc13e803d164602a400880430012029ca14889d122e395418f8db88153002402080110086029ca14889912121702053c011001219fc0a9807f04fa010c02084d509ae12fc0538463113224240548f7b1b4a4d0c39c80828153004402084d709aa38544448dbc814f004422d85ec80ff0044021804100fe002433f942903de118c25f8e5f0af222247c040838082004425f84d50c5a18c47278e111c5d01fe44c89090082004400481530cfe2f92026c0110ac219fc71d88a1113a20d448b80110af2010c09a845b00ae02e4315862d0a464aec51f85871b690106026804080c3116c24640419e9600240f380110cfe00f402080591c6604240308181000a) (q (ReplayFast.packedGroup 6 0x3a6403e86c905da0194027805b0216026c00282ed223e1a648918715001a038c0c984d701f6040a02dc04f00fa016c74c86c9064e125a02dc04f00b60bb474c807d0d920c9c80f8061009e016c176807d001a001413e9029204a1c5417e848b203e01bca1b90150212205c811406f8916407c002809504fa01bc81490250e2a008c18182ab20361dbc1268907121e219c46e80f7286604ac017811307be40b41408359203103de81293870b1a40a480d876f205a1ddc2b6945f0c6616c202dc04f00b6439c035901d1d3201f436491270d36448c38a810300c9016e027807d203a3a64364805b00ca3f848939123012f19fc07c82a30e2a135c0f789311132242445f824d0b5e148202dc04f1d3201f4364805b00cb0c9c88e405b809e449c03e800d203a448c33f82fd0e2a03f426b81ef114222644328909117e147402d8877049a0cf488f875b086a001413382ab013a257c886405b89d609f400288170371016612183f4809f0bac17382d300ca46ec1749073015e003417e9233052e013ca1b917700b2038c1888067003a1b343ad805b252a241c0e7405b8fbe008c6c68d81042a3ffc02d921d008e03dc0174083806e0ccc389405985d60b9c032800d05fa013c8bb82e705d648cc340829705a646ec174907324521c5442e816b1ffd013e02c82eb05ce0b4c03291bb001a0c0c1749073015e020c027921b00a6023e955810e809f020c1819233052e02bc914810f044e025c25f84d301aa488c918804f0da239c4867808f2459025e22d8a0e81070c1418192330d020a5c0578433008e01b412381050226020c03f90cf245a03540da83011575023e2b1811880b30bac173806505d241cc16991bb011e486c006830324660a5c21980d300b211848674059815e01640ea8075010500a60148a3080cb00340db80e300ca1b2404b81279f0e0c4204bc00d036e025c135809b01c6008c1798127092d025e0328097001a06dc057844501c61b2400c842b021e089c37993530de20354a388659009e30ec1c04019815e111418280e30866008c0238105038a06b400c820f02523e649a982d08387091402641bd888231440fa8350836f025c03280af0336125c04b816b00c906c63b3856d057a2d0a04bc2e705d20194364906b012e0c9c8324097a0e21b2420584bf09a61bcc834906f0f3202ec6e89075012e41b20d5c0ab0de1069e0cd931f1b51066e02980d080cb0034032811f815603067c393be80cb0b9c032811f03160b9c1698065001a008c06082b304d6066c8d880530d1e0bcc6f781630059030617382d32372190c38a818b00ca0034060809d0556099c8d381738eee05a2092cee306620c6c5f140b3981616bc563408f80a63922042d12905b205ac87c400d811e00340598e99010a05cc215812505aa0bbc8828fe7229e450413b9347109202bc16482a301ca198c0ee81a705663d7499286c0834f392c1c680b504f6089ca514125811e05cc215800d01661e7c74c8085224e3f848949123024a0a8c16c90f904ee02bc164912103ba130c0d882b3174d05ce00680b30f3e02145e6875f05660f641e1801d2916049416a82ef220a3f9c8a0913904ee03fc89e84fb0eb90496059800d224e3f848949123223e03fc16c89cd21f2233c0b9408f82e200340598e990f3e049404d8105000a111c3e8819d034e0b541779105228244e413b808f227a05040db41a7800a0034059879f1d3244a489182d921f209dc04781b900d62ec2092c00d01663a64023812505aa0bbc7249104824b00340598e9922520b6472490f8816702cc09281ab28b6190c00681bd05aa440c38a80b3034e10ac3799345033643ec347941b0de24c7c23386c701ca153418b83fd17c106960d28494837b06aca2d8643001a449c38a81a701661bcc771819b223a1a3ca0d86f1263e119c36380e50a9a0c5c5fc85051815069e0d380b283734484276911e835702cc0d3810a80fb01f416a82ed202d069e09281ec82e709dc8904157a24e0bb4814403780ba1a6c15180390cfe00da08fc3470de5042625f8264820719fc6ea81ee816702143d68bcc806f217435883191cd9003600682eb05ce021401b83c30166040c159948b0212516c7ff9229246606ac90e410985a60b9c32191b91fde06ac8d9410381660214006803707b2007421682eb05ce008c023809b05560234060827728b602bc957811f059200bc06c8229034e13ec09481088183011c16982e70c8646e48aa91bd0d3646d40ab873881670034042803707860ba4173806520d641c413b906901660acc7e8948b0356419a059c2ab20661a6c0b98738806f003421682eb05ce02cc081875f01e6179c2158233264201dc01e80e10372516c6a78fff245248cca3e9177006e1a0434d805d1cda03020dcc2eb05a60b9c37991ba82070bac17380050ebe041408184470fa214040dc827728b6023c9119229243a05042769273176106e617582d305ce46ec32191b923663bc438a8297236a06de2768bb081670ba417582e700ca41cca2a80b30ebe064e119810c801b0bac16982e7010a064c0b88f5d05662f34079842b001a46ec7ff9229246602bc0d582c9243a07740d8c38d29150036159827d05a60b9c042945b0c8646e47f78681006e06ac8d9948b07060e348d1824f125228d4429864f001a30b20d2c3bd2915) (ReplayFast.packedGroup 6 0x15e4396823f031d03e60058373264e0bbc176840d212e41f48088a1d0cfe010c9c683bb26d2426c9458fd30af242041518e3108d903c69a78015002e0d941e783bb003a09e4168880101e2111c687814a80ff0044003818a80733f44832803920e23f44832900d20ea41342bc84250e3a11b40bc92f3112e1d6c43383dd07062da2017c6a50275004600582a70192001c008802f017a2f343c08805021a07aa017c00b054e045c00880071799004600582a9054e0324003825904d609a4016894f017a0c0c03f8675005e23bc3c088050212002c00882f11ffe48a491180f924e6131452b4011a0e241cc008906920d61c3c07f84c314ad042617782ed212e3f4c3b7818526e500be064802d00160a9c05e82670552001c12c802e80ff04ac03f8236805f002c017810905e23ffc91480f924e6295c0628a06805f0bbc1768437212e3f4c017908c805b002c153802d022f3144379402d84d2099c135800b04a2094c15482a70192001c01186f10cd61b2401680a703ea039c11581138eee03da086c10d01120bc49198769246d043617782ed03ed042613e907120d641cc008870f005e03fc51883a7074a096a05ec0bd05de0bb4830410383861bba053c0a705aa0bb481e407f835a01fa064c0070016032498486590cb6019c069818b26820d943af818b0776036413c8d5106ad03f69a08bcc81f703ec1988e7481f727bc1998ae481ef05a4199895e8193002c00380c901a607645e640e58552125a064c051010a087a039cad500e502f682a82f123d502ee73e82f11dc102c6008817d2019029e82a82d7234d01de3ab817500ee086a03cd48b0925016e0b483310175001e03c800b00b6026c003810a80b74c9c9c58ad90cb24f3c24840078016014403c805b04b2001c011809b054e179c215805501924a140aa8e03014e04e43bb93971cd625a420c80bd24e609bc44080e51be6516405840e580a2039407b8077046a51441d9854c81ef094c08d81fb0fae1f7c36940c9a50a098404d807900164a14a0d9397054e04e402a805b01ca1ddc379841908ce03240c28ffd1ff640042a687150ed23baa064d1e523d2153438a8317070d01e6005807901c6016c005810b1a26064c02582a9000a4d3ca2e8b0b1ced023e01c811c80f3032407b805101c609640038023264e4e2c32d80671b524efc6a8807926fe0414123820f011d01e6011842b092201e4945821b06a6076a07bc0510136021476b81888193014407182a72716196432d80671e3236a49df8d51019207c421581ad038903260718259000e00f40828018815702ac18d80c8815702ac5a240c997ba100459740bb82860c6c05d407d8d2206aa02dc00b00fa016c9bf826302e1016e02d82ef05aa002c2158497264e0a9c02a80c91cd6473c4b48715086e02ac5a282271c06515ca35854c8193002c08580510856179c03e8259000e02bc05380a901a902f620c80bd02d10306908920b0aee431a05ec33106363fdc5f680bb875a2f52055c40d080231f49a28c3480fb016c17682ef0016038c03e908d1a26064c08582a9000a5174585407d81c60964003800b0046014403e82a926fe04149c5865b00ce36a412393bf041e3544047c1ad007901f60058ed7092e4c9c03e93bf010b2a7400e407f858601b203ec00b00a2527a036c02304a60c2a02dc00b0d224e2c04d810b0356516c15380550856179c12c800700b6506c37984670eee4e5c9a2841900da032411380a90c2a02f411b406d93c616bc59e405b80161a44942938a8043008412340599b520062027c0530033034476b80d4801b038c05581268017002c02d804f001a0164071801900a601ac03e912905b201b487c407d80b6014c00680e30016013c16a82ef220a01b6057808e80d702ac193406194ae0cc451e405980b6003400c805301a209fc6d4402f8e2a03fc5244019892e002e02d8047001a008c0058ef500b2016c006800b1dea3a6a005c00b05de016c023804f001a10cc011806d00c2038c082809b000a517403580af003200bc8a0913900fe01f489e84ed0f3e2ec4194802518b101ae006806100160bbc16a804f023e4412030c05b008e392400582ef05aa016c023804f001a441403082ab00cb04e410f400b80b6013c032912905b243e40578047001a008c005806b00b3038c082808b25120c4401781ad0fb20162035c04f00b60194042400b809e449c02d80470046013c032912905b243e4057806d005e003418191230e2210cc33d806b01e6041404d807f000a4494a2e911f08a21a6403e912103721aec26189c70a3a22f440688a3001623f203ec0af0da219d40d984bc80d7016c011804f00ca44a416c90f9015e01b400683050606448c38881c100d6027413382ab221a4d040b9406b808e062c04f8229022d0196027805b001a449c032806a80df36a474d406ba2461c5417e943700d6439c77a8ef12242042488e868f0356066a032c0650156026c00c80c080cb448c023806105560194221844126821f440fa92af0f850196023806105564434133809d0e2a05ca030c06d0316027c477938d078a0b4413c405b801a016c085809b000a51740458091009e055c071810d044e38240c9807d00c2407481290210e2a3a8c032840706522caa032d01d004631645a284ed0802408c61a80bb02ce4d4a030c04f02ae)))) (q (q (ReplayFast.packedGroup 6 0x1c4a780370096035c32d82cb059a02dc3af805504660d9401f8446800f0004009800b001a4c9c003934f1646005c01940018016001c0068013004610cc9938043005600dc02580d700ce0c440fe81f508820f34000402b837a0d941e7801d06220c3401581fd007e0f8a021c00b000e00340098023031500e67e7903120be004482b40238046038c1888067042e035c00b804b27d2371414d4013801a001c00580512612004c3af800d00164c9c9a180512612196c00380131092028400280670132022c082819d1cd605c4992844700aa1f341b9836507e600e405f86c100160a2c03182d9237100ee5c58b7b16562f240978bd080730b5417791d322b642f48df91a5239e010c08e828b0e2a10045c5401380ce196c0118ef50622092c18682cf01c60d6495780d90315003601c800b04a200340099341000e0ad404d8bcd010a008c04b8149049500e601c800d00264d0400380ed056900e60058251000e004c15a809b1f6900d6111810e80675154030401380160ab400681b504fa001c12883cb06e60d941e983d1003a004c1868035014e253c45a80332712154c01d8069007100ee16a82ed011100ce003805f006600ea01ac035000e0f4c00e8013061a20fa01dcfe922e24574856808f22f100d600383d3003a004c18683d100160d941b983cb055a09f420c80350142380c2a9800700da00e401d817f017501b616a82ef04aa3fc201ac00d00160dcc15686f308560c4c30a939080270f4c00e83d100160d941b983cb04a2094c156800d04fa001c036809704ee029c45a807f006e380c2a980130102020c0bf803a802700d418c8012814f3714743409780460c4412581f5291101b6057806d016206a4164406d88b23922030c05f012e00ce019806105ae46e400891b0806f001c01b80830102018417892330022486a006c00d019203bc1a2932504fa001c1e589390f020ad422087cf0f9a1f44402808d03e207cc0fa839d062207ac0c186a900da029c1fb80f306320ccc059406d80160ae413b80f90a0602f4078806d01e60c641998c0f16622fe45f08123181503ce079831b13d20eb450f406d858e01b2078c23729520b22064c0f101a5028600380c9017e02ec050801123720b6491940f3940e28e45418a8b025e28a2078c0ef0019032616a82ef22b6473c7f88011237d02ee7ff82d91fdd02868d882d92435020e7ff82f11fa10186838801120c9017e16a82ed205e411c7e68011208100de17782ed1fa6425c81c907d0023020c18d8036801b001c00882b502e200340038011056a026c01680bd004605b404e811280230f4c00e800b055a0d941b9800d04a209f4003802300222f3417e943706220c3412581fd04064abc09980350102205c02e80bb1c06017c2bd82f10dca1b9c149885d1fa10176030832f0666313a01ac2ef05da425c84d90391fa6404433e8d8d00ba00d442e886106661bda008c3d3003a002c156836507a20dcc006825104fa001c22c80ab083202840088e6b000e02fc93980c91fde05fc85c40c985b20bfc9198fff032248da05fd15505b245da050c0f304fa001c00582770162049400980810176380c02f855305e200ec0bf8fd0810340cc178917680270bbc17690971fa6404484d908520a240e434d805d006a045433e871d089e0204009881d01422c62058c0af03ba0b22055ca371b89025e8aa82d7206502267e6817f201101fe364945507c602dc6ec86f4801b002c12880070046003415a817100fb04e4188824b03fa0c3407c83e306b23762016cef503810036003800b07a60d9400e800d179a0c4418681fd07c64d4c07c400d801a002c156836507a20dcc13e800701e601f46e289e50de610643648799002200b470180390aa601a601d817f00673fbc16b8fd0805b001c016400d87a600740058251000e00345e692af061900360058251055a0d941e8837304fa001c079800d28b6106451b80110de61e640168e030aa600e401d817f20023fcc0198ffc8077433486890c100671a6c38e8767006500e67f4817f215900b601c802d1ff240047ec8ae91ff900b60bf90cd005a42e201cd1711fd245d40d89178805b2a4c865401187e202ac19889fc800f001c016875f005a0044003807f019201a4005802d264e00440da800706e60d9401d803907764a2c248403ba6d20efc9bf403980164c9c044803905e2433c90d923723b600ec08e408985de0bb47e9907d21364044047905080d3002c0168011000e01a403fd341031501a6078818a805b0044003800b054e00b407e403f8f9a0fd2016c00b04a209a406482a7005a02f400893410552001c12c8023007e06bc11280fb00d202c417890cf02fa3ffa034c2ef05da40440be8fd2807f0324016800b0022099c15380bd2682001c0a88112805b004400582a72682001c0168bcc8023001c008875f00220324003807f264a002c034803f18a223bc2208443143a4da40fa87d1100a10343e18fb301f202f4044840d00164c9c17880bf1ffe486c919829f012e1da450c80f5142d03e6348896a807f002c078894f007e2874400844703e220041b283bb1bb21eec36782cf002e007c06b865904f100fe07c800b06e64c9c1b283cf07763ecc945810905e20314867921b1e263c5c91b91db243a06ec01f4109a0e241cc832900d20ea413483386df0896) (ReplayFast.packedGroup 6 0x10843da86c905fa006c2198ab907c6010402b8279072a00bc3ab800d0ea20df434785510b06033a021c439027900260218009000e001424640438012125a01fc05704f100b650b8333179100861ba8371056d006600a802080131a3c4b540078012001c016801900020dd412881d9010a0dbc9df87c303fa039c0a9877701f63c2c01f85ad148203440f4402d855202141864023a77e1f446764019800e006400482fd003600041ba8251010a0dbc0b693bf0f8607d40738153019a008c3be805b00be0bc416c900920963f34026904680471f0c0a993bf00b9001e00080230836001a008c04300220bc40169264802341fc84c80111fa900b68d0924900224012003c02300120bf400d800106ea09441e58085000e08bc016824b02ca065a016c023000e00041e5800906ea0aa40cc40078002008c207867507964cf4012800904a24abc17e801b010a10741b483751256006413e804f056a092c188802703ea080c60f877d25f21f3c003848b0b360152003c0011dee080c0999437000e0bc40528789076212342c58183005a517c44380e9247d001ea1b82fd0036015461585450c3e0ec40308007008a49f499a905c80c3517c4439088808b07dc0038111054a293c022404f8002008c207867507964cf4012800904a24abc20e825306d20dd400c82fd00360aa413582690eee016c030855300be0bc4031804f0642044455080650af618740df949080cb1dbc849405f8eee5044190818503023f6a027c77700b6018c190804f0ed6068a027c04f00be414c08a901280c300241288253274e0182031d33703023f22030c0e50011017e027805f05e2018480290e11a8e499202fd01320fe3f546a39098809f1da4027805f05e2018414891e080bf41ec148904e809f403c17890dc805b29441998c948047006400482fd003600041ba808506de05b40118421009e0aa41888459005a07d410181970eee3c2c07b8eaa809f000401182fd003600241b7816d04a20dd400c804f0332017a030d2490ed2491202fc00108424abc1b7837500bb1ddc07b805a807f03ec01f8f0a809f0004004802308420214027810a80b73aac190805905e2527202cd3371f9d013e128818880874684178903a80570fac0e8842280470bf400d800100120dbc0b68253010a09441b48375003209f401182a901360274a1b8ef704960c440278203026600ac02187771e1603dc9338735148214fc2bd8f0309920172021c1df066900ae3bb831103ea03ec17e801b0496000477b8f0b01ee060c72481e30086108c52082c30a7615040fd86a90f9e19147fb883c80470004004836f0eee00040048085004600ac027836f00320164785404f809e0cbc1988a8a80570dbc15a830304d209ac3bb802a80b301743749410807f16bc01f404381820bc4831900b0aee4172015c25306d20dd417e801b08664c446e286711d02202421182c3058207ec11b80b90265008e004808504a2016200cc00900320bf400d804b05520ab403e401980321ddc004825100020da400c82b504ce09ac09c837500461f0c0fe820302c604cc37982fd003610cc3d887b5008202e43ac8c2b0b2226ba011c0090d2235da00cc00906de0002006c7550ea207ea004c0430eee010c1588009005605dc18182b9031a23cc72d82b7013a0254134826b00324cf4495800d05fa006c219800103b21074207876f0642060401b802302de154c478814d048e0b140fd871902b20ccc38a8a0914762a1447d8a8c808b0eb4610402382ee00042078873019e057c0b78c1f059e01140908769292219ac21f80410e821d642cb90d908fa1a4c011402b80860adc04a8019001a00ac09b8139066901563fa833312920d7a021c3cb0033010c3bb801880870f4c00c40298ede23ca00cc00d0012006472d8f0b0ece05ba00cc01d003200340374019801a002400c8fcb056e00041b883d1006e05fc07d40198052125c0298019075636a2014c2b3056e003400e8da91e16099c12c800106e20f4407d80290086034c0ef84210336013c12c949b10e2248400083fb00ba1ba42fc858b1481013e526833318f900fe1388331007d003604d8085056e038c004800d1cb63f2c9ed800107a60dc40b78037009b1d9c0bf8320806f25bc80382f1214d00366d4804f092d00260068001010a01343bb8001001a00243478037034e02140268e73013a400c07b8d771fc9013615583630de63bdc1868dd907c500de0358009801200ce1e98776801300dc006807b0136023404e8033056209ac133800920060002004c0fb01ee3f9418182591e1600a4021949b10ea20ec0b0801d000216b4520804d06fa00246e58586809b04d40ad898b030d010e5168333183900de00e800d05560c3401b83e2807f0ccc5234037801a00041f482ab1dee02b2019c00d0136025401983d300c900ce0068095013600ae00e821e801b125c347800d056609a4135802b0de600cc1d593a305fa006c219804d04921252019c2fd003610cc3648305020500ae159826704b20adc00e806b00020f2c1e88f0b01f61bcc3da87b700564e8c3e181f50052074c322854c805300041fd832f066200a2015c68f1aed008e1998a3b14ca2a045428a0908521e140bd401387d602dc687400d892e1a3c03581a68017016c20c40079fd6416a000c0010026002c00693271eba)) (q (ReplayFast.packedGroup 6 0x640bb40038012001c0b8809b0132022c048801100064cf4119842d00020074002819d0836103c00d80af003200047878015000e003c00f893700160a94a2880771079000e004801d000a0674000836f000e106c20783bb001a09cc057800280370024003817119da1f3c99e809b002a0044002809101160004207821b059209cc0078019a64e1232007c007003e00c401d400d80020dbc003840f07760b241398003803e24dc001800d02820bac16c800e801b00345e78bd117162dec5c18b2b17621fac21481a10f0605843a1821101b9005e0048007083a05c2008c0010de6002404d841d0021005600d831b026100460038f5c80130004004841b002200540048007000210741dd86f3267a005c3af830712ce031c02492c100a9005e1dd8001081e10b4119867119da036c3e7926d02ed004e74680208023002400380110ebe0f2c15a948b267a0c1c2498e030eee4e5c00940118012000420e86f3081e00542168007046619c40838c4701b603840bb801906de4cf400b8273264e004401282a10ed200ec18d8b7c804b00e416b82f12359005e00a8dc5001208cc21686711afe000420e86f3000e103c06d817706de4cf467687cd06ea38341b4810701be03846238237056a04cca4580b50cc60dec3c484931c0614ec00b40239eea0ccc18d89e8804328c418c8bd88027004c0f540198032095c84b401985ae0bc48e74017802e1fd200ac0010032005200fc9370f3e1c4438a819e8033002411980010836125c02989ed148a00d200bc6f3000e00041fd831b0032005c088941116d9006655f8acb15222b142e28ac0802f08742d78bf318220b6c60440159f520022009c01308f60c64059401386660c6c7eb400da5262ad2005c0a304e500260038bcd0216001c7ae8013001a005415a80090002259c96080510842035455c855525bd0026000800d084251c40038f5d0026094c0108015056a002413d86630d4a1bc440c80171c064e5c20c800b1fda0b64a4e4017800e3d7400a807905690056000836f002500360098007179a3d74000896706de0ad400a822728ae003496092de801b001c0008f5d00260dbc00682b4802b000421180071eba259c004801300a228dc1fc879506de0ad412982410f2207ec35384948027001c7ae82b3034a0ada006d48b092900260038bcd021600240038001015e105c1644009800e3d740048bcd0002042c05782c9001a01446ed400d877a0ada004c0071eba00040098007179a3d7400681250012000400b8021002a0a9c0038bcd0ce24de420c877700163aac02c8143018a0c5c599401785ba371474082272562198c05a401580123f2c0038f5d056e000401083d1006e05fc20c400d800e3d74000800d002727ac159400d800e21243318001005635f45e6827b00ea0552004c0071eba0004364945527da0b2c00f83ed1aee1bcc32c869100ce1ed415982b700820e4c13d4007800e00640048007002a002400680070026000418686f3002e4dfc9b483690091005e3e180e700263a6c0bb4013a77e14cc1198023003a1c1c91c8a98800f003400480070866062c07193bf0a66022c3ef87d1003a004c1874015802e0072006c015001a006620e8000801b005400681ff0de6002400e87c3040607d49df800d002a000420d83bb25f21f3c1cd83690f7100560068009000e062c9df87df0fa20074009c3c10ee500360008007002a00240068d15003a1f0c01380e7040608bc009801902ee08e40ca40198002006440087b10049004e21980e30a6608b400993d8802b0024006801700290096219830d0f8601c401f401985a20d240754017988e07d494887c2802b00040038009001a005400e830d0f8601c420e82791f660b4400b803d02ed005e000800d08360024000801d0f86039c003800d002a0c3494580170199005621980e30a6608cc9748013861e030c00a81d101550036003818b0012001c17e801b0866000407193bf0a660c3c3ec8067002a01d410b800d02ba02a40e88e80801b00340d480aa801b0d6c1fc4009802600b40048d15045e007400683c500924be43e793d30606051405b812d0126091a006c02d0026002468a801d000e0004049800d083600ba006d37f01ae103c17d83108013001c01680130012010c0ff801d003200947d9809f008e012c72d83bb0019010e00080430836004a00cc01f0031010e0008007002600b4017937f0096009420784e7013d00be009820500860024017816e801b4cf447982a1001900be0038009008600bc7d987671cb5010e01780d2807b0dbc99e803d06560cb47ef91fa807b00041b7933d001a3eca016c01300864ba40048007007a4c9c24b400d801a16bc016403d9cb63f2c50682a30079010e009802f01a6106c000403d8e2a03fc50c402f804a004a013c13f06de054a00bc0530925004e00380170316038c2358012802f02bc0098017000e062c071814f0001005e05780070316004c06582fd0036089c21980e30002074401e820f1f32198c0a34013800e00240098027000e005c009c0af0025009e00280730316038c689945d1616205c50693270761005e085818a802703540298047092d00364f38333156900260008013000e10cc0048417083a062c6bb8ab9001a196402183e2801b000420b8d0f002e4d3c013801f0cea004c3d887b70ba6) (q (ReplayFast.packedGroup 2 0xc003875f0012001c0b8800b000607ac04e8023000a0004006800f05520da40438013075a3aaa007c0050052396a006c0090002001c0b8841b0006034a005c009000e0402002c001002e1bca001c009000e00040b8841d0012001c0b88233188e002400381710136000c0c980df000a0044000840f0592) (ReplayFast.packedGroup 0 0x1c001875f0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34696 : (runProg 6 (evenMask 217) (s34696,get4 s34696 0) p34696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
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
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h86 h88 h90 h100 h102 h104 h108 h116 h120 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3294 127),(R Z6838 u122 122),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),Z4757,(R (R Z7670 u104 104) u116 116),(R u79 Z750 79)⟩,⟨(R u22 Z1508 22),Z5494,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2372,Z6164,Z2372,Z2372⟩⟩,⟨⟨(R Z164 u36 36),Z3587,Z7007,(R Z164 u36 36)⟩,⟨Z972,Z4896,Z972,Z972⟩,⟨(R u100 Z1798 100),(R Z5789 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2545 49),Z6288,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z375,Z3769,Z7198,Z375⟩,⟨(R u24 Z1136 24),(R Z5033 u120 120),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R Z2028 u104 104),Z5858,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),Z6496,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4194,Z7360,(R u44 Z581 44)⟩,⟨(R (R u90 Z1340 90) u122 122),Z5243,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2180,Z6042,Z2180,Z2180⟩,⟨(R u63 Z3127 63),(R Z6628 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3355,Z6908,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z4802,(R Z7709 u116 116),(R u15 Z767 15)⟩,⟨(R u90 Z1545 90),(R (R Z5622 u102 102) u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2401,Z6195,Z2401,Z2401⟩⟩,⟨⟨Z194,Z3641,Z7043,Z194⟩,⟨(R u24 Z988 24),Z4920,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1885,(R Z5805 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2633 113),Z6326,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,Z7240,(R u65 Z434 65)⟩,⟨(R u24 Z1189 24),(R Z5054 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2056 u36 36),Z5886,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u49 Z2930 49),Z6535,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4460 u120 120),(R Z7397 u122 122),(R u15 Z621 15)⟩,⟨Z1394,(R Z5277 u102 102),Z1394,Z1394⟩,⟨(R u44 Z2246 44),Z6068,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3194,(R Z6671 u122 122),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,Z6936,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4852,(R (R Z7751 u104 104) u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1653 u88 88),(R Z5702 u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6221 u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨Z262,Z3691,Z7096,Z262⟩,⟨Z1063,Z4958,Z1063,Z1063⟩,⟨Z1926,Z5821,Z1926,Z1926⟩,⟨(R u49 Z2719 49),Z6419,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3884,(R Z7276 u104 104),(R Z485 u26 26)⟩,⟨Z1247,(R Z5139 u102 102),Z1247,Z1247⟩,⟨Z2119,Z5978,Z2119,Z2119⟩,⟨Z3018,(R Z6566 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z692,Z4630,(R Z7452 u122 122),Z692⟩,⟨(R u90 Z1424 90),(R Z5300 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2304,(R Z6099 u122 122),Z2304,Z2304⟩,⟨(R Z3228 u122 122),(R (R Z6708 u116 116) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,Z6980,(R u1 Z100 1)⟩,⟨Z939,Z4879,(R (R Z7841 u116 116) u122 122),Z939⟩,⟨(R Z1735 u36 36),Z5734,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2529 113),Z6248,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3735,(R Z7172 u122 122),(R u79 Z331 79)⟩,⟨(R u22 Z1084 22),Z5007,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1942,Z5839,Z1942,Z1942⟩,⟨Z2767,Z6460,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z518 15),(R Z4037 u120 120),(R Z7329 u116 116),(R u15 Z518 15)⟩,⟨Z1287,(R Z5175 u120 120),Z1287,Z1287⟩,⟨Z2144,(R Z6019 u116 116),Z2144,Z2144⟩,⟨(R u44 Z3081 44),Z6595,(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨Z718,Z4715,(R Z7630 u116 116),Z718⟩,⟨Z1452,(R Z5451 u120 120),Z1452,Z1452⟩,⟨Z2353,Z6132,Z2353,Z2353⟩,⟨(R u127 Z3258 127),Z6753,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3316 u120 120),Z6886,(R u1 Z7 1)⟩,⟨(R u79 Z754 79),Z4766,(R Z7682 u116 116),(R u79 Z754 79)⟩,⟨(R u22 Z1515 22),Z5501,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2380,Z6170,Z2380,Z2380⟩⟩,⟨⟨Z173,Z3596,(R Z7018 u104 104),Z173⟩,⟨(R u24 Z976 24),(R Z4901 u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1817,(R (R Z5793 u102 102) u120 120),Z1817,Z1817⟩,⟨(R u49 Z2549 49),Z6298,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3794,Z7217,(R Z401 u104 104)⟩,⟨Z1174,(R Z5039 u120 120),Z1174,Z1174⟩,⟨Z2034,Z5862,Z2034,Z2034⟩,⟨(R u127 Z2852 127),Z6510,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z593,(R Z4242 u120 120),Z7375,Z593⟩,⟨Z1364,Z5254,Z1364,Z1364⟩,⟨(R Z2187 u122 122),Z6051,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3152 127),(R (R Z6644 u104 104) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3395,(R Z6914 u116 116),(R u65 Z29 65)⟩,⟨(R u79 Z787 79),(R Z4810 u120 120),(R Z7716 u104 104),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5645,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6200,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3647,(R Z7052 u122 122),(R u1 Z213 1)⟩,⟨Z999,Z4926,Z999,Z999⟩,⟨Z1894,(R Z5809 u102 102),Z1894,Z1894⟩,⟨(R Z2645 u116 116),(R Z6340 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,Z7246,(R u65 Z446 65)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5069,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2095,Z5954,Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z6542 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4502 u120 120),Z7424,(R u79 Z647 79)⟩,⟨Z1402,(R Z5283 u102 102),Z1402,Z1402⟩,⟨(R u44 Z2254 44),Z6078,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3199,Z6694,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,Z6944,(R u65 Z63 65)⟩,⟨Z864,(R Z4856 u120 120),(R Z7768 u122 122),Z864⟩,⟨(R Z1657 u88 88),(R Z5717 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2509 49),Z6225,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z275,Z3697,(R Z7117 u122 122),Z275⟩,⟨(R Z1070 u86 86),Z4964,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1930,Z5826,Z1930,Z1930⟩,⟨(R u113 Z2733 113),(R Z6438 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3976,(R Z7282 u122 122),(R u90 Z491 90)⟩,⟨(R Z1256 u26 26),(R Z5158 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2130,Z5987,Z2130,Z2130⟩,⟨(R u127 Z3049 127),Z6572,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z696,(R Z4638 u120 120),(R Z7472 u104 104),Z696⟩,⟨Z1429,(R Z5307 u120 120),Z1429,Z1429⟩,⟨Z2330,Z6104,Z2330,Z2330⟩,⟨(R u63 Z3239 63),Z6713,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3555,Z6984,(R u65 Z115 65)⟩,⟨Z949,Z4883,Z949,Z949⟩,⟨(R u100 Z1753 100),Z5738,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2533 113),Z6255,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3745,Z7178,(R u79 Z341 79)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z5011,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z1950,Z5843,Z1950,Z1950⟩,⟨(R u22 Z2773 22),Z6472,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u79 Z544 79),Z4044,(R Z7336 u104 104),(R u79 Z544 79)⟩,⟨(R u90 Z1319 90),Z5185,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u44 Z2148 44),Z6024,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3086,(R Z6600 u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z726 15),Z4736,(R Z7640 u116 116),(R u15 Z726 15)⟩,⟨Z1478,Z5460,Z1478,Z1478⟩,⟨Z2357,Z6139,Z2357,Z2357⟩,⟨(R u127 Z3263 127),Z6768,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3320,Z6899,(R u1 Z15 1)⟩,⟨(R u15 Z759 15),Z4773,(R Z7687 u122 122),(R u15 Z759 15)⟩,⟨Z1529,Z5508,Z1529,Z1529⟩,⟨Z2387,Z6182,Z2387,Z2387⟩⟩,⟨⟨(R u100 Z180 100),Z3616,Z7025,(R u100 Z180 100)⟩,⟨Z980,Z4906,Z980,Z980⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5797 u102 102),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2574 113),Z6310,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3800,Z7229,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1180 u88 88),(R Z5044 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2044,(R Z5866 u120 120),Z2044,Z2044⟩,⟨(R u24 Z2875 24),(R Z6524 u116 116),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z608,Z4326,(R Z7385 u116 116),Z608⟩,⟨Z1375,Z5260,Z1375,Z1375⟩,⟨Z2229,Z6058,Z2229,Z2229⟩,⟨(R u127 Z3163 127),Z6660,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z6920,Z35⟩,⟨(R u79 Z791 79),(R Z4835 u120 120),Z7728,(R u79 Z791 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5656,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6206 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3665,(R Z7061 u104 104),(R u65 Z227 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4931,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1912,(R Z5813 u102 102),Z1912,Z1912⟩,⟨(R Z2670 u36 36),(R Z6348 u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,Z7253,(R u65 Z452 65)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z5099 u120 120),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2107,Z5960,Z2107,Z2107⟩,⟨Z2971,Z6555,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z658 79),(R Z4542 u120 120),Z7434,(R u79 Z658 79)⟩,⟨Z1412,(R Z5289 u120 120),Z1412,Z1412⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6088,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3212,(R Z6700 u122 122),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,Z6969,(R u65 Z67 65)⟩,⟨(R u90 Z904 90),(R Z4869 u102 102),(R (R Z7816 u116 116) u122 122),(R u90 Z904 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5723 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2516 49),(R Z6230 u122 122),(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3704,(R Z7127 u122 122),(R (R Z296 u86 86) u102 102)⟩,⟨Z1075,Z4989,Z1075,Z1075⟩,⟨Z1934,Z5830,Z1934,Z1934⟩,⟨(R u113 Z2745 113),Z6444,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u90 Z497 90),Z4002,(R (R Z7291 u116 116) u122 122),(R u90 Z497 90)⟩,⟨Z1261,(R (R Z5162 u102 102) u120 120),Z1261,Z1261⟩,⟨Z2135,Z5996,Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z6580,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z705,(R Z4682 u120 120),(R (R Z7487 u116 116) u122 122),Z705⟩,⟨(R u90 Z1434 90),(R Z5311 u120 120),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2344,Z6112,Z2344,Z2344⟩,⟨(R u127 Z3250 127),Z6720,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R Z6989 u116 116),(R u65 Z126 65)⟩,⟨Z960,Z4887,Z960,Z960⟩,⟨Z1782,(R Z5744 u120 120),Z1782,Z1782⟩,⟨(R u113 Z2537 113),(R Z6266 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z349,Z3759,(R Z7185 u116 116),Z349⟩,⟨(R u24 (R u22 Z1092 22) 24),(R Z5024 u102 102),(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z1981,(R Z5847 u120 120),Z1981,Z1981⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6486,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z555 79),Z4062,Z7343,(R u79 Z555 79)⟩,⟨(R u90 Z1326 90),Z5211,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2152 44),Z6030,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6616,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4742 u102 102),(R Z7649 u116 116),(R u79 Z742 79)⟩,⟨Z1494,(R (R Z5478 u102 102) u120 120),Z1494,Z1494⟩,⟨Z2361,Z6147,Z2361,Z2361⟩,⟨(R u63 Z3268 63),Z6791,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z6904,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4781 u120 120),(R Z7694 u116 116),(R u15 Z763 15)⟩,⟨Z1536,Z5600,Z1536,Z1536⟩,⟨(R Z2396 u102 102),Z6190,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R u100 Z185 100),Z3633,(R (R Z7035 u116 116) u122 122),(R u100 Z185 100)⟩,⟨Z984,Z4916,Z984,Z984⟩,⟨Z1871,(R Z5801 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z6316,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3829,Z7236,(R u1 Z420 1)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z5049,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨(R Z2051 u36 36),(R Z5870 u120 120),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2912,Z6528,Z2912,Z2912⟩⟩,⟨⟨(R Z615 u108 108),(R Z4358 u120 120),Z7393,(R Z615 u108 108)⟩,⟨Z1389,Z5264,Z1389,Z1389⟩,⟨(R Z2238 u108 108),Z6063,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,Z6666,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,Z6930,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4846 u120 120),(R Z7741 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1629,Z5662,Z1629,Z1629⟩,⟨(R u44 Z2472 44),Z6212,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u65 Z238 65),Z3684,Z7071,(R u65 Z238 65)⟩,⟨Z1023,Z4936,Z1023,Z1023⟩,⟨(R Z1920 u102 102),Z5817,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,Z6412,Z2700,Z2700⟩⟩,⟨⟨Z481,Z3880,Z7263,Z481⟩,⟨(R u24 Z1201 24),Z5134,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2112,Z5966,Z2112,Z2112⟩,⟨(R Z2987 u26 26),(R Z6560 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z688,(R Z4598 u102 102),(R Z7441 u116 116),Z688⟩,⟨(R Z1420 u26 26),(R Z5295 u120 120),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6094,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R Z3224 u122 122),(R Z6704 u116 116),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z6974,(R u65 Z71 65)⟩,⟨Z917,(R Z4874 u102 102),(R (R Z7830 u104 104) u116 116),Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5729 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z6236,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3727,(R Z7156 u104 104),(R u15 Z305 15)⟩,⟨(R u24 (R u22 Z1080 22) 24),(R Z5003 u102 102),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z1938,(R Z5835 u120 120),Z1938,Z1938⟩,⟨Z2756,Z6454,Z2756,Z2756⟩⟩,⟨⟨(R u90 Z501 90),Z4022,(R Z7304 u116 116),(R u90 Z501 90)⟩,⟨(R u90 Z1267 90),Z5167,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2139 44),Z6008,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3068,(R Z6590 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z714,(R Z4698 u120 120),(R Z7585 u116 116),Z714⟩,⟨Z1438,(R Z5440 u120 120),Z1438,Z1438⟩,⟨Z2349,Z6126,Z2349,Z2349⟩,⟨(R u127 Z3254 127),Z6737,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3581,(R Z6994 u104 104),(R u65 Z130 65)⟩,⟨Z967,Z4892,Z967,Z967⟩,⟨(R Z1788 u36 36),Z5749,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2541,(R Z6282 u116 116),Z2541,Z2541⟩⟩,⟨⟨(R u24 Z365 24),Z3763,Z7191,(R u24 Z365 24)⟩,⟨(R u22 Z1096 22),(R Z5028 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2022,Z5853,Z2022,Z2022⟩,⟨Z2806,(R Z6491 u122 122),Z2806,Z2806⟩⟩,⟨⟨Z565,Z4116,(R Z7352 u122 122),Z565⟩,⟨(R (R u90 Z1336 90) u122 122),Z5218,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2156,Z6035,Z2156,Z2156⟩,⟨(R (R Z3122 u108 108) u116 116),Z6623,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4748 u120 120),(R Z7664 u116 116),(R u79 Z746 79)⟩,⟨Z1499,(R Z5485 u120 120),Z1499,Z1499⟩,⟨Z2365,(R Z6158 u116 116),Z2365,Z2365⟩,⟨(R u63 Z3272 63),Z6829,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3296 127),(R Z6881 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),Z4762,(R Z7671 u104 104),(R u79 Z751 79)⟩,⟨(R u22 Z1509 22),(R Z5496 u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2375,(R Z6166 u122 122),Z2375,Z2375⟩⟩,⟨⟨(R Z165 u36 36),Z3589,(R Z7009 u104 104),(R Z165 u36 36)⟩,⟨Z973,(R Z4898 u120 120),Z973,Z973⟩,⟨(R u100 Z1799 100),(R Z5790 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2546 49),(R Z6290 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z380,Z3773,(R Z7199 u116 116),Z380⟩,⟨Z1167,Z5034,Z1167,Z1167⟩,⟨Z2029,Z5859,Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6498,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u44 Z584 44),Z4210,(R Z7361 u122 122),(R u44 Z584 44)⟩,⟨Z1341,(R Z5244 u120 120),Z1341,Z1341⟩,⟨(R (R Z2183 u108 108) u122 122),Z6043,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3128 63),(R Z6632 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,Z6909,(R u65 Z26 65)⟩,⟨(R u15 Z768 15),(R Z4804 u102 102),Z7710,(R u15 Z768 15)⟩,⟨(R Z1550 u86 86),(R Z5635 u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6196,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3642,Z7049,(R u1 Z200 1)⟩,⟨(R u24 Z989 24),Z4922,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1886,(R Z5806 u102 102),Z1886,Z1886⟩,⟨(R u113 Z2634 113),Z6328,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3848,(R Z7241 u104 104),(R u65 Z437 65)⟩,⟨(R u24 Z1190 24),(R Z5055 u120 120),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2083,Z5887,Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6536,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z622 15),Z4470,Z7412,(R u15 Z622 15)⟩,⟨Z1399,(R Z5279 u102 102),Z1399,Z1399⟩,⟨(R u44 Z2248 44),Z6071,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3195,(R Z6672 u122 122),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,(R Z6939 u104 104),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4853,(R Z7752 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1654 u88 88),Z5703,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2503 u108 108),(R Z6222 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u22 Z263 22),Z3692,(R Z7111 u104 104),(R u22 Z263 22)⟩,⟨Z1064,Z4960,Z1064,Z1064⟩,⟨Z1927,Z5823,Z1927,Z1927⟩,⟨(R u113 Z2727 113),(R Z6424 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z486,Z3885,Z7279,Z486⟩,⟨Z1248,Z5144,Z1248,Z1248⟩,⟨Z2121,Z5980,Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z6567 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z693,Z4634,(R Z7461 u104 104),Z693⟩,⟨Z1425,Z5301,Z1425,Z1425⟩,⟨Z2318,(R Z6100 u122 122),Z2318,Z2318⟩,⟨(R Z3229 u122 122),(R Z6710 u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,(R Z6981 u122 122),(R u1 Z101 1)⟩,⟨Z940,(R Z4880 u120 120),(R (R Z7850 u116 116) u122 122),Z940⟩,⟨(R Z1736 u36 36),(R Z5735 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2530 113),Z6250,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3737,Z7173,(R u79 Z334 79)⟩,⟨(R u22 Z1085 22),Z5008,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1943,(R Z5840 u120 120),Z1943,Z1943⟩,⟨(R u22 Z2768 22),(R Z6466 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4038 u120 120),Z7330,(R u15 Z531 15)⟩,⟨(R u90 Z1315 90),Z5178,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2145,(R Z6020 u116 116),Z2145,Z2145⟩,⟨Z3082,Z6596,Z3082,Z3082⟩⟩,⟨⟨Z719,(R Z4724 u120 120),(R (R Z7631 u116 116) u122 122),Z719⟩,⟨Z1453,(R Z5455 u102 102),Z1453,Z1453⟩,⟨Z2354,Z6134,Z2354,Z2354⟩,⟨(R u127 Z3259 127),(R Z6757 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3317,Z6889,(R u1 Z8 1)⟩,⟨(R u79 Z755 79),Z4769,Z7683,(R u79 Z755 79)⟩,⟨Z1516,(R Z5503 u120 120),Z1516,Z1516⟩,⟨Z2381,Z6172,Z2381,Z2381⟩⟩,⟨⟨(R u100 Z174 100),Z3613,(R (R Z7019 u104 104) u116 116),(R u100 Z174 100)⟩,⟨(R u24 Z977 24),(R Z4902 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u100 Z1848 100),(R Z5794 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2550 49),Z6302,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3795,(R Z7224 u116 116),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1176 u88 88),Z5040,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2038,(R Z5863 u120 120),Z2038,Z2038⟩,⟨(R Z2855 u120 120),Z6512,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z599,(R Z4244 u120 120),(R (R Z7380 u104 104) u116 116),Z599⟩,⟨Z1366,(R Z5255 u120 120),Z1366,Z1366⟩,⟨(R (R Z2188 u108 108) u122 122),Z6052,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3153 127),(R Z6648 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3397,Z6915,(R u65 Z30 65)⟩,⟨(R u79 Z788 79),Z4811,(R (R Z7717 u104 104) u122 122),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5647 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6202,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,Z7056,(R u65 Z221 65)⟩,⟨Z1004,(R Z4928 u102 102),Z1004,Z1004⟩,⟨Z1896,(R Z5810 u102 102),Z1896,Z1896⟩,⟨Z2665,Z6342,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R Z7247 u122 122),(R u65 Z447 65)⟩,⟨(R u24 (R u22 Z1194 22) 24),(R Z5070 u120 120),(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2096,Z5955,Z2096,Z2096⟩,⟨(R Z2961 u122 122),(R Z6544 u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4518 u102 102),(R Z7431 u116 116),(R u79 Z648 79)⟩,⟨Z1403,Z5285,Z1403,Z1403⟩,⟨(R u44 Z2255 44),Z6079,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3201,Z6695,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,(R Z6945 u122 122),(R u65 Z64 65)⟩,⟨(R u22 Z876 22),Z4857,(R Z7801 u104 104),(R u22 Z876 22)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5720 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2511 49),Z6226,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z284,Z3699,Z7118,Z284⟩,⟨(R Z1071 u86 86),Z4965,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1931,Z5827,Z1931,Z1931⟩,⟨(R u113 Z2738 113),(R Z6440 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z492,Z3982,(R Z7287 u116 116),Z492⟩,⟨(R Z1257 u26 26),(R Z5159 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2131,Z5988,Z2131,Z2131⟩,⟨(R u127 Z3050 127),(R Z6576 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z697,Z4658,(R (R Z7473 u104 104) u122 122),Z697⟩,⟨(R u90 Z1431 90),Z5308,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2339,Z6106,Z2339,Z2339⟩,⟨(R u63 Z3247 63),Z6714,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3560,(R Z6985 u104 104),(R u65 Z116 65)⟩,⟨Z950,Z4884,Z950,Z950⟩,⟨(R u100 Z1754 100),(R Z5740 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2534 113),Z6256,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3746,Z7180,(R u79 Z343 79)⟩,⟨(R u24 (R u22 Z1089 22) 24),(R Z5021 u102 102),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z1977,(R Z5844 u120 120),Z1977,Z1977⟩,⟨Z2774,Z6480,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z545 79),Z4053,(R Z7340 u116 116),(R u79 Z545 79)⟩,⟨(R u90 Z1320 90),(R Z5187 u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2149 44),(R Z6026 u122 122),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3087 44),(R Z6604 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z730 15),Z4738,Z7641,(R u15 Z730 15)⟩,⟨Z1481,(R Z5461 u120 120),Z1481,Z1481⟩,⟨Z2358,Z6140,Z2358,Z2358⟩,⟨(R u63 Z3265 63),Z6777,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3324,(R Z6900 u122 122),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4776,Z7689,(R u15 Z760 15)⟩,⟨Z1530,(R Z5589 u102 102),Z1530,Z1530⟩,⟨Z2390,Z6184,Z2390,Z2390⟩⟩,⟨⟨(R u100 Z182 100),Z3618,(R Z7031 u116 116),(R u100 Z182 100)⟩,⟨(R u24 Z981 24),Z4910,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5798 u102 102),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2577 113),Z6311,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z406,Z3811,(R Z7231 u104 104),Z406⟩,⟨Z1181,Z5045,Z1181,Z1181⟩,⟨Z2045,(R Z5867 u120 120),Z2045,Z2045⟩,⟨(R u24 Z2877 24),Z6525,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z612,Z4342,Z7386,Z612⟩,⟨Z1376,Z5261,Z1376,Z1376⟩,⟨Z2230,Z6059,Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R Z6662 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,Z6921,(R u1 Z36 1)⟩,⟨(R u79 Z792 79),Z4836,(R Z7730 u116 116),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5659,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2454,(R Z6208 u104 104),Z2454,Z2454⟩⟩,⟨⟨(R u65 Z232 65),Z3671,Z7066,(R u65 Z232 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4933,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1917,(R (R Z5814 u102 102) u120 120),Z1917,Z1917⟩,⟨(R Z2671 u36 36),Z6404,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z455,Z3875,(R Z7254 u116 116),Z455⟩,⟨(R u24 (R u22 Z1198 22) 24),Z5100,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2108,Z5962,Z2108,Z2108⟩,⟨Z2976,Z6556,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z660 79),(R Z4544 u120 120),Z7435,(R u79 Z660 79)⟩,⟨Z1413,Z5290,Z1413,Z1413⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6091 u116 116),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3217,(R Z6701 u116 116),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R Z6970 u122 122),(R u65 Z68 65)⟩,⟨(R u90 Z905 90),(R Z4870 u102 102),(R Z7817 u122 122),(R u90 Z905 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5725,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2517 49),(R Z6231 u122 122),(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3706,(R Z7134 u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4991,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z1935,Z5831,Z1935,Z1935⟩,⟨Z2750,(R Z6447 u122 122),Z2750,Z2750⟩⟩,⟨⟨Z498,Z4006,(R Z7292 u122 122),Z498⟩,⟨(R u90 Z1262 90),(R Z5163 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2136,Z6000,Z2136,Z2136⟩,⟨(R u127 Z3061 127),Z6586,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z706,Z4685,(R Z7488 u122 122),Z706⟩,⟨(R u90 Z1435 90),Z5312,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2345,Z6120,Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z6729,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z6990,(R u65 Z127 65)⟩,⟨Z964,Z4889,Z964,Z964⟩,⟨Z1783,Z5745,Z1783,Z1783⟩,⟨(R u113 Z2538 113),(R Z6268 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z353,Z3760,Z7186,Z353⟩,⟨(R u22 Z1093 22),(R Z5025 u102 102),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2001,Z5848,Z2001,Z2001⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6487,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z556 79),Z4078,(R Z7346 u104 104),(R u79 Z556 79)⟩,⟨(R u90 Z1328 90),(R Z5213 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2153,Z6031,Z2153,Z2153⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6619 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z743 79),Z4743,Z7650,(R u79 Z743 79)⟩,⟨Z1495,(R Z5479 u102 102),Z1495,Z1495⟩,⟨Z2362,Z6148,Z2362,Z2362⟩,⟨(R u63 Z3269 63),Z6807,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z6905,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4782,Z7695,(R u15 Z764 15)⟩,⟨(R u90 Z1538 90),Z5604,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2397,Z6191,Z2397,Z2397⟩⟩,⟨⟨(R u100 Z186 100),Z3635,(R Z7036 u122 122),(R u100 Z186 100)⟩,⟨Z985,Z4917,Z985,Z985⟩,⟨Z1873,(R Z5802 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2598 49),Z6318,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3830,(R Z7237 u122 122),(R u1 Z421 1)⟩,⟨(R u24 (R u22 Z1186 22) 24),(R Z5051 u120 120),(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨(R Z2052 u36 36),Z5871,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u49 Z2920 49),(R Z6530 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z616 u108 108),Z4362,(R Z7394 u122 122),(R Z616 u108 108)⟩,⟨Z1390,(R Z5265 u120 120),Z1390,Z1390⟩,⟨(R Z2240 u108 108),Z6064,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3183,Z6667,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R Z6931 u122 122),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4847,Z7746,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1644,Z5692,Z1644,Z1644⟩,⟨Z2478,Z6218,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z239 65),Z3686,Z7078,(R u65 Z239 65)⟩,⟨(R u22 Z1025 22),Z4953,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1922 u102 102),Z5818,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),Z6414,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3881,(R Z7269 u116 116),(R Z482 u26 26)⟩,⟨(R u24 Z1202 24),(R Z5135 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2113,Z5968,Z2113,Z2113⟩,⟨(R Z2989 u26 26),Z6562,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z689,(R Z4602 u102 102),Z7442,Z689⟩,⟨(R u90 Z1421 90),Z5296,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2295,Z6095,Z2295,Z2295⟩,⟨(R Z3225 u122 122),(R (R Z6705 u116 116) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z6975 u104 104),Z88⟩,⟨Z922,Z4876,(R (R (R Z7831 u104 104) u116 116) u122 122),Z922⟩,⟨Z1712,Z5730,Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z6242,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3729,(R (R Z7157 u104 104) u122 122),(R u15 Z309 15)⟩,⟨(R u22 Z1081 22),Z5004,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1939,(R Z5836 u120 120),Z1939,Z1939⟩,⟨(R u22 Z2757 22),Z6455,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u90 Z504 90),Z4024,Z7305,(R u90 Z504 90)⟩,⟨(R u90 Z1268 90),Z5170,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2140 44),Z6015,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3071,(R Z6591 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z715,Z4704,Z7586,Z715⟩,⟨Z1439,Z5441,Z1439,Z1439⟩,⟨Z2350,Z6128,Z2350,Z2350⟩,⟨(R u127 Z3255 127),Z6746,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z141,Z3582,(R Z6998 u116 116),Z141⟩,⟨Z969,Z4893,Z969,Z969⟩,⟨(R Z1789 u36 36),(R Z5750 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2542 49),(R Z6283 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z366,Z3764,Z7192,Z366⟩,⟨(R u22 Z1101 22),Z5030,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2024 u104 104),(R Z5854 u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2808 63),(R Z6492 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u44 Z575 44),Z4130,Z7354,(R u44 Z575 44)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5219 u120 120),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2167,Z6036,Z2167,Z2167⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z6624,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z747 79),Z4749,Z7665,(R u79 Z747 79)⟩,⟨Z1500,Z5486,Z1500,Z1500⟩,⟨Z2366,(R Z6159 u116 116),Z2366,Z2366⟩,⟨(R u63 Z3274 63),(R Z6832 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3297 127),(R Z6883 u122 122),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),Z4764,(R (R Z7672 u104 104) u122 122),(R u79 Z752 79)⟩,⟨Z1510,Z5499,Z1510,Z1510⟩,⟨Z2377,(R Z6167 u122 122),Z2377,Z2377⟩⟩,⟨⟨(R Z166 u36 36),Z3591,Z7014,(R Z166 u36 36)⟩,⟨Z974,Z4899,Z974,Z974⟩,⟨(R u100 Z1800 100),(R Z5791 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2547 49),(R Z6291 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z390,Z3774,Z7200,Z390⟩,⟨Z1168,Z5036,Z1168,Z1168⟩,⟨Z2032,(R Z5860 u120 120),Z2032,Z2032⟩,⟨(R u127 Z2849 127),Z6500,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4212,(R Z7370 u104 104),(R u44 Z585 44)⟩,⟨Z1343,Z5245,Z1343,Z1343⟩,⟨(R (R Z2185 u108 108) u122 122),Z6044,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3140 63),(R Z6640 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,(R Z6910 u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z785 79),Z4807,(R Z7714 u104 104),(R u79 Z785 79)⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6198,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3644,(R Z7050 u116 116),(R u1 Z201 1)⟩,⟨Z990,Z4924,Z990,Z990⟩,⟨Z1892,(R Z5807 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2635 113),Z6336,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3849,Z7242,(R u65 Z440 65)⟩,⟨(R u24 Z1191 24),Z5056,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2084,Z5919,Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z6539,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4478 u102 102),Z7421,(R u79 Z645 79)⟩,⟨Z1400,(R Z5281 u102 102),Z1400,Z1400⟩,⟨(R u44 Z2249 44),Z6072,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3196,(R Z6691 u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,Z6942,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4854,(R Z7766 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1655,Z5704,Z1655,Z1655⟩,⟨(R Z2504 u104 104),(R Z6223 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u22 Z267 22),Z3694,(R Z7115 u116 116),(R u22 Z267 22)⟩,⟨Z1065,Z4961,Z1065,Z1065⟩,⟨Z1928,Z5824,Z1928,Z1928⟩,⟨(R u113 Z2731 113),Z6428,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3886,(R Z7280 u116 116),(R u90 Z488 90)⟩,⟨Z1251,(R Z5145 u120 120),Z1251,Z1251⟩,⟨Z2122,Z5984,Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R Z6568 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z694,Z4636,Z7466,Z694⟩,⟨Z1426,Z5303,Z1426,Z1426⟩,⟨Z2319,Z6102,Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R Z6711 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3551,Z6982,(R u1 Z102 1)⟩,⟨Z941,Z4881,(R (R Z7852 u116 116) u122 122),Z941⟩,⟨Z1737,Z5736,Z1737,Z1737⟩,⟨(R u113 Z2531 113),Z6252,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3739,Z7176,(R u79 Z335 79)⟩,⟨(R u22 Z1086 22),(R Z5009 u120 120),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1944,Z5841,Z1944,Z1944⟩,⟨(R u22 Z2769 22),(R Z6468 u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4039 u120 120),Z7332,(R u79 Z539 79)⟩,⟨(R u90 Z1316 90),Z5179,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2146,Z6022,Z2146,Z2146⟩,⟨(R u44 Z3083 44),(R Z6598 u122 122),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z720,Z4733,(R Z7636 u104 104),Z720⟩,⟨Z1470,Z5457,Z1470,Z1470⟩,⟨Z2355,Z6135,Z2355,Z2355⟩,⟨(R u127 Z3260 127),(R Z6761 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3318,Z6890,(R u1 Z9 1)⟩,⟨(R u79 Z757 79),Z4771,(R Z7685 u116 116),(R u79 Z757 79)⟩,⟨(R u22 Z1520 22),(R Z5506 u120 120),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2384,Z6174,Z2384,Z2384⟩⟩,⟨⟨(R u100 Z177 100),Z3614,(R Z7020 u104 104),(R u100 Z177 100)⟩,⟨Z978,Z4903,Z978,Z978⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R Z5795 u102 102),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2551 49),Z6306,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3797,Z7227,(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1177 u88 88),Z5042,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2039,Z5864,Z2039,Z2039⟩,⟨Z2871,Z6520,Z2871,Z2871⟩⟩,⟨⟨Z602,Z4318,(R Z7381 u104 104),Z602⟩,⟨Z1369,Z5256,Z1369,Z1369⟩,⟨Z2189,Z6054,Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R (R Z6652 u104 104) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,(R Z6916 u122 122),(R u65 Z31 65)⟩,⟨(R u79 Z789 79),Z4827,Z7721,(R u79 Z789 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5648,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6203,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3661,Z7057,(R u65 Z225 65)⟩,⟨Z1010,Z4929,Z1010,Z1010⟩,⟨Z1897,(R (R Z5811 u102 102) u120 120),Z1897,Z1897⟩,⟨(R Z2668 u36 36),Z6344,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R Z7250 u104 104),(R u65 Z449 65)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5071,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2104,Z5956,Z2104,Z2104⟩,⟨Z2966,Z6547,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z656 79),Z4538,Z7432,(R u79 Z656 79)⟩,⟨Z1404,Z5287,Z1404,Z1404⟩,⟨(R u44 Z2258 44),Z6080,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3203,Z6696,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,Z6960,(R u65 Z65 65)⟩,⟨(R u22 Z877 22),Z4858,Z7806,(R u22 Z877 22)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5721 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2514 49),Z6227,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3701,(R Z7125 u116 116),(R Z294 u86 86)⟩,⟨(R Z1072 u86 86),Z4980,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1932,Z5828,Z1932,Z1932⟩,⟨(R u113 Z2739 113),Z6442,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3990,Z7288,(R u90 Z495 90)⟩,⟨(R Z1259 u26 26),(R Z5160 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2133,Z5992,Z2133,Z2133⟩,⟨(R u127 Z3051 127),Z6578,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z702,Z4665,Z7484,Z702⟩,⟨(R u90 Z1432 90),Z5309,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2342,Z6108,Z2342,Z2342⟩,⟨(R u127 Z3248 127),Z6716,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3561,Z6986,(R u65 Z117 65)⟩,⟨Z951,Z4885,Z951,Z951⟩,⟨(R Z1763 u102 102),Z5741,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2535 113),Z6260,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3756,(R Z7181 u104 104),(R u79 Z344 79)⟩,⟨(R u24 (R u22 Z1090 22) 24),(R Z5022 u102 102),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z1978,Z5845,Z1978,Z1978⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6482 u116 116),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z550 79),Z4055,Z7341,(R u79 Z550 79)⟩,⟨(R u90 Z1322 90),Z5188,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2150 44),(R Z6027 u122 122),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3090 44),Z6607,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R u15 Z734 15),Z4739,Z7644,(R u15 Z734 15)⟩,⟨Z1482,Z5462,Z1482,Z1482⟩,⟨Z2359,(R Z6144 u104 104),Z2359,Z2359⟩,⟨(R u63 Z3266 63),Z6781,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z6901,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4777,(R Z7690 u104 104),(R u15 Z761 15)⟩,⟨(R u90 Z1532 90),Z5591,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2393,Z6186,Z2393,Z2393⟩⟩,⟨⟨(R u100 Z183 100),Z3620,Z7032,(R u100 Z183 100)⟩,⟨(R u24 Z982 24),(R Z4912 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R Z5799 u102 102) u120 120),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R (R Z2593 u116 116) u122 122),Z6312,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,Z7232,(R u1 Z414 1)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z5047,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2046,Z5868,Z2046,Z2046⟩,⟨(R u24 Z2878 24),Z6526,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z613 u108 108),Z4343,(R Z7387 u122 122),(R Z613 u108 108)⟩,⟨Z1382,Z5262,Z1382,Z1382⟩,⟨(R Z2236 u108 108),Z6060,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6663 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,(R Z6925 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),Z4838,(R (R Z7731 u116 116) u122 122),(R u79 Z793 79)⟩,⟨Z1606,(R Z5660 u120 120),Z1606,Z1606⟩,⟨(R u44 Z2465 44),Z6210,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,(R Z7067 u122 122),(R u65 Z233 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4934 u120 120),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z1918 u102 102),(R (R Z5815 u102 102) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2672 u36 36),Z6410,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z459,Z3878,Z7255,Z459⟩,⟨(R u24 Z1199 24),Z5127,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2109,Z5963,Z2109,Z2109⟩,⟨Z2977,(R Z6558 u116 116),Z2977,Z2977⟩⟩,⟨⟨Z671,Z4546,Z7436,Z671⟩,⟨Z1414,Z5291,Z1414,Z1414⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6092 u116 116),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3218,(R Z6702 u116 116),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z6971,(R u65 Z69 65)⟩,⟨(R u90 Z910 90),(R Z4872 u102 102),(R (R Z7822 u104 104) u122 122),(R u90 Z910 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5727,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6232 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3725,Z7150,(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1078 22) 24),(R Z4999 u120 120),(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z1936,(R Z5832 u120 120),Z1936,Z1936⟩,⟨Z2753,(R Z6448 u122 122),Z2753,Z2753⟩⟩,⟨⟨(R u90 Z499 90),Z4008,Z7296,(R u90 Z499 90)⟩,⟨(R u90 Z1264 90),(R Z5164 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2137 44),(R Z6004 u104 104),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3062 127),Z6587,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z708,Z4686,Z7567,Z708⟩,⟨(R u90 Z1436 90),Z5432,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2347,Z6122,Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R Z6730 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R Z6991 u122 122),(R u65 Z128 65)⟩,⟨Z965,Z4890,Z965,Z965⟩,⟨(R Z1786 u36 36),(R Z5747 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2539 113),Z6272,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3761,(R Z7187 u122 122),(R u24 Z356 24)⟩,⟨(R u22 Z1094 22),(R (R Z5026 u102 102) u120 120),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2002,(R Z5850 u120 120),Z2002,Z2002⟩,⟨(R (R Z2804 u86 86) u102 102),Z6488,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4110 u120 120),(R Z7350 u116 116),(R u79 Z557 79)⟩,⟨(R u90 Z1331 90),Z5215,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2154,Z6032,Z2154,Z2154⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6620 u116 116),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z744 79),Z4745,(R Z7651 u122 122),(R u79 Z744 79)⟩,⟨Z1496,Z5481,Z1496,Z1496⟩,⟨Z2363,Z6155,Z2363,Z2363⟩,⟨(R u63 Z3270 63),(R Z6826 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z6906,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),Z4783,Z7703,(R u15 Z765 15)⟩,⟨(R u90 Z1539 90),(R Z5605 u120 120),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2398 u102 102),Z6192,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u100 Z187 100),Z3637,Z7038,(R u100 Z187 100)⟩,⟨Z986,(R Z4918 u120 120),Z986,Z986⟩,⟨Z1874,(R Z5803 u102 102),Z1874,Z1874⟩,⟨(R u49 Z2610 49),(R Z6322 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3842,Z7238,(R u1 Z424 1)⟩,⟨(R u24 Z1187 24),Z5052,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2053 u36 36),(R Z5872 u120 120),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u49 Z2921 49),(R Z6531 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z617 u108 108),Z4366,(R Z7395 u116 116),(R Z617 u108 108)⟩,⟨Z1392,Z5266,Z1392,Z1392⟩,⟨(R u44 Z2243 44),Z6066,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3184,Z6668,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,Z6934,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4850 u102 102),(R Z7747 u122 122),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1645,Z5694,Z1645,Z1645⟩,⟨Z2496,Z6219,Z2496,Z2496⟩⟩,⟨⟨Z247,Z3689,Z7080,Z247⟩,⟨(R u22 Z1031 22),Z4955,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1923,Z5819,Z1923,Z1923⟩,⟨(R u49 Z2707 49),Z6415,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3882,Z7270,(R Z483 u26 26)⟩,⟨(R u24 Z1207 24),Z5136,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2115,Z5970,Z2115,Z2115⟩,⟨(R Z2990 u26 26),Z6563,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z690,(R Z4617 u102 102),(R Z7443 u122 122),Z690⟩,⟨(R u90 Z1422 90),Z5298,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2300,Z6096,Z2300,Z2300⟩,⟨(R Z3226 u122 122),(R (R Z6706 u116 116) u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z6978,(R u1 Z91 1)⟩,⟨Z925,Z4877,(R (R Z7832 u104 104) u122 122),Z925⟩,⟨(R Z1733 u36 36),Z5731,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2527 113),Z6244,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3730,(R Z7170 u116 116),(R u15 Z320 15)⟩,⟨(R u22 Z1082 22),Z5005,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1940,Z5837,Z1940,Z1940⟩,⟨Z2761,Z6456,Z2761,Z2761⟩⟩,⟨⟨(R u90 Z505 90),Z4034,Z7321,(R u90 Z505 90)⟩,⟨Z1273,Z5172,Z1273,Z1273⟩,⟨Z2141,Z6016,Z2141,Z2141⟩,⟨Z3073,(R Z6592 u116 116),Z3073,Z3073⟩⟩,⟨⟨Z716,(R Z4710 u120 120),(R (R Z7615 u104 104) u116 116),Z716⟩,⟨Z1445,Z5443,Z1445,Z1445⟩,⟨Z2351,Z6130,Z2351,Z2351⟩,⟨(R u127 Z3256 127),Z6749,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z158,Z3585,Z6999,Z158⟩,⟨Z970,Z4894,Z970,Z970⟩,⟨(R u100 Z1796 100),(R Z5751 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2543 49),(R Z6284 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3765,(R Z7195 u104 104),(R u24 Z369 24)⟩,⟨Z1129,Z5031,Z1129,Z1129⟩,⟨(R Z2025 u104 104),Z5855,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),Z6494,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z579,Z4146,(R Z7355 u104 104),Z579⟩,⟨(R (R u90 Z1338 90) u122 122),Z5220,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2169,Z6038,Z2169,Z2169⟩,⟨(R u63 Z3125 63),(R Z6626 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4750,(R Z7667 u104 104),(R u79 Z748 79)⟩,⟨(R u22 Z1502 22),Z5487,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2368,(R Z6160 u116 116),Z2368,Z2368⟩,⟨(R u127 Z3291 127),(R Z6836 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3300 127),Z6884,(R u1 Z6 1)⟩,⟨(R u79 Z753 79),(R Z4765 u120 120),(R Z7675 u116 116),(R u79 Z753 79)⟩,⟨(R u22 Z1514 22),(R Z5500 u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2378,(R Z6168 u122 122),Z2378,Z2378⟩⟩,⟨⟨(R Z167 u36 36),Z3595,(R Z7015 u122 122),(R Z167 u36 36)⟩,⟨(R u24 Z975 24),Z4900,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1808,(R Z5792 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2548 49),(R Z6292 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3793,(R Z7201 u122 122),(R Z400 u88 88)⟩,⟨Z1171,Z5038,Z1171,Z1171⟩,⟨Z2033,(R Z5861 u120 120),Z2033,Z2033⟩,⟨(R u127 Z2850 127),Z6504,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z586,Z4238,(R Z7374 u116 116),Z586⟩,⟨Z1356,Z5247,Z1356,Z1356⟩,⟨(R (R Z2186 u108 108) u122 122),Z6050,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3151 127),(R (R Z6642 u104 104) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,Z6913,(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4809,(R (R Z7715 u104 104) u116 116),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5643,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6199,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3645,Z7051,(R u1 Z206 1)⟩,⟨Z998,Z4925,Z998,Z998⟩,⟨Z1893,(R (R Z5808 u102 102) u120 120),Z1893,Z1893⟩,⟨(R u113 Z2636 113),(R Z6338 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R Z7245 u116 116),(R u65 Z441 65)⟩,⟨(R u24 Z1192 24),Z5062,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2089,Z5947,Z2089,Z2089⟩,⟨(R u113 Z2955 113),Z6540,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4498,Z7423,(R u79 Z646 79)⟩,⟨Z1401,(R (R Z5282 u102 102) u120 120),Z1401,Z1401⟩,⟨(R u44 Z2252 44),(R Z6076 u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3197,(R Z6692 u116 116),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R Z6943 u116 116),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4855,(R (R Z7767 u116 116) u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1656 u88 88),(R Z5705 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6224 u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨Z269,Z3696,Z7116,Z269⟩,⟨Z1069,(R Z4963 u120 120),Z1069,Z1069⟩,⟨Z1929,(R Z5825 u120 120),Z1929,Z1929⟩,⟨(R u113 Z2732 113),Z6436,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z489,Z3915,Z7281,Z489⟩,⟨Z1254,Z5146,Z1254,Z1254⟩,⟨Z2125,Z5986,Z2125,Z2125⟩,⟨(R u127 Z3045 127),Z6571,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z695,(R Z4637 u120 120),(R (R Z7471 u104 104) u116 116),Z695⟩,⟨Z1427,(R Z5304 u120 120),Z1427,Z1427⟩,⟨Z2326,Z6103,Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R Z6712 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3553,Z6983,(R u1 Z104 1)⟩,⟨Z948,Z4882,Z948,Z948⟩,⟨(R u100 Z1752 100),Z5737,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2532 113),Z6254,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3741,Z7177,(R u79 Z340 79)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z5010,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z1948,Z5842,Z1948,Z1948⟩,⟨(R u22 Z2772 22),Z6470,(R u22 Z2772 22),(R u22 Z2772 22)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4040 u120 120),Z7333,(R u79 Z543 79)⟩,⟨(R u90 Z1317 90),Z5183,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2147 44),Z6023,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3085 44),(R Z6599 u122 122),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z721,Z4734,Z7639,Z721⟩,⟨Z1471,Z5458,Z1471,Z1471⟩,⟨Z2356,Z6136,Z2356,Z2356⟩,⟨(R u127 Z3261 127),Z6762,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,(R Z6898 u116 116),(R u1 Z12 1)⟩,⟨Z758,Z4772,(R (R Z7686 u116 116) u122 122),Z758⟩,⟨(R u90 Z1527 90),(R Z5507 u120 120),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2386,Z6176,Z2386,Z2386⟩⟩,⟨⟨Z179,Z3615,(R (R Z7021 u104 104) u122 122),Z179⟩,⟨Z979,Z4904,Z979,Z979⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5796 u102 102),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2573 113),Z6308,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3799,Z7228,(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1179 u88 88),Z5043,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2040,Z5865,Z2040,Z2040⟩,⟨(R u24 Z2872 24),(R Z6522 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z605,Z4322,(R (R Z7382 u104 104) u122 122),Z605⟩,⟨Z1370,(R Z5259 u102 102),Z1370,Z1370⟩,⟨(R u44 Z2191 44),Z6056,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3162 127),Z6659,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,Z6917,(R u65 Z34 65)⟩,⟨(R u79 Z790 79),Z4834,(R Z7727 u116 116),(R u79 Z790 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5650 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6204,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3663,Z7058,(R u65 Z226 65)⟩,⟨(R Z1017 u88 88),Z4930,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1911,(R Z5812 u102 102),Z1911,Z1911⟩,⟨Z2669,(R Z6346 u122 122),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z450 65),Z3873,Z7251,(R u65 Z450 65)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z5091,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2105,Z5959,Z2105,Z2105⟩,⟨Z2968,Z6548,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z657 79),Z4540,(R Z7433 u122 122),(R u79 Z657 79)⟩,⟨Z1411,Z5288,Z1411,Z1411⟩,⟨(R u44 Z2261 44),Z6087,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3211,(R Z6699 u122 122),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R Z6968 u116 116),(R u65 Z66 65)⟩,⟨(R Z888 u26 26),(R Z4868 u102 102),Z7813,(R Z888 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5722 u102 102) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),Z6228,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3703,Z7126,(R Z295 u102 102)⟩,⟨(R Z1074 u86 86),(R Z4988 u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1933,(R Z5829 u120 120),Z1933,Z1933⟩,⟨(R u113 Z2744 113),Z6443,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z496,Z4000,(R Z7290 u116 116),Z496⟩,⟨(R Z1260 u26 26),(R Z5161 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2134,Z5994,Z2134,Z2134⟩,⟨(R u127 Z3056 127),Z6579,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z704,Z4678,(R Z7486 u116 116),Z704⟩,⟨(R u90 Z1433 90),(R Z5310 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2343,Z6110,Z2343,Z2343⟩,⟨(R u127 Z3249 127),Z6719,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,Z6988,(R u65 Z118 65)⟩,⟨Z952,(R Z4886 u120 120),Z952,Z952⟩,⟨Z1765,Z5743,Z1765,Z1765⟩,⟨(R u113 Z2536 113),Z6264,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3758,Z7184,(R u79 Z346 79)⟩,⟨(R u24 (R u22 Z1091 22) 24),(R Z5023 u102 102),(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z1980,Z5846,Z1980,Z1980⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6483 u116 116),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u79 Z551 79),Z4056,(R Z7342 u122 122),(R u79 Z551 79)⟩,⟨(R u90 Z1325 90),(R Z5190 u120 120),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u44 Z2151 44),(R Z6028 u122 122),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3091 44),Z6608,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z741 15),Z4740,(R Z7645 u104 104),(R u15 Z741 15)⟩,⟨Z1490,(R Z5477 u102 102),Z1490,Z1490⟩,⟨Z2360,Z6146,Z2360,Z2360⟩,⟨(R u63 Z3267 63),Z6782,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z6902,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z4780,Z7693,(R u15 Z762 15)⟩,⟨(R u90 Z1533 90),Z5596,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2395 u102 102),Z6188,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨Z184,Z3632,(R Z7034 u116 116),Z184⟩,⟨(R u24 Z983 24),Z4913,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z5800 u102 102),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨Z2594,Z6314,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z415 1),Z3823,(R Z7235 u116 116),(R u1 Z415 1)⟩,⟨(R u24 (R u22 Z1184 22) 24),(R Z5048 u120 120),(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2050,(R Z5869 u120 120),Z2050,Z2050⟩,⟨Z2880,Z6527,Z2880,Z2880⟩⟩,⟨⟨(R Z614 u108 108),Z4354,(R Z7392 u116 116),(R Z614 u108 108)⟩,⟨Z1388,Z5263,Z1388,Z1388⟩,⟨(R Z2237 u108 108),Z6062,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6664 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R Z6929 u116 116),(R u1 Z38 1)⟩,⟨(R u79 Z794 79),Z4845,(R Z7732 u122 122),(R u79 Z794 79)⟩,⟨(R u24 Z1617 24),Z5661,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u44 Z2471 44),Z6211,(R u44 Z2471 44),(R u44 Z2471 44)⟩⟩,⟨⟨(R u65 Z237 65),Z3675,Z7070,(R u65 Z237 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4935,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R Z1919 u102 102),(R Z5816 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2673 u36 36),Z6411,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z472,Z3879,(R Z7256 u122 122),Z472⟩,⟨(R u24 Z1200 24),Z5131,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2110,Z5964,Z2110,Z2110⟩,⟨Z2986,(R Z6559 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z676,Z4550,(R Z7437 u104 104),Z676⟩,⟨(R Z1415 u26 26),Z5294,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6093,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3223,(R Z6703 u116 116),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,Z6972,(R u65 Z70 65)⟩,⟨(R Z913 u86 86),(R (R Z4873 u102 102) u120 120),(R Z7828 u104 104),(R Z913 u86 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5728,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6234,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3726,(R (R Z7155 u104 104) u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z5000,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z1937,Z5833,Z1937,Z1937⟩,⟨Z2755,Z6450,Z2755,Z2755⟩⟩,⟨⟨Z500,Z4018,Z7297,Z500⟩,⟨(R u90 Z1265 90),Z5166,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2138 44),Z6007,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3063 127),Z6588,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z711,Z4694,(R Z7575 u116 116),Z711⟩,⟨Z1437,Z5436,Z1437,Z1437⟩,⟨Z2348,Z6124,Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z6731,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,Z6993,(R u65 Z129 65)⟩,⟨Z966,(R Z4891 u120 120),Z966,Z966⟩,⟨(R Z1787 u36 36),Z5748,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2540 113),Z6280,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3762,Z7190,(R u24 Z359 24)⟩,⟨(R u22 Z1095 22),(R Z5027 u102 102),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2016,(R Z5851 u120 120),Z2016,Z2016⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z6490 u122 122),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z562,(R Z4112 u120 120),Z7351,Z562⟩,⟨(R u90 Z1335 90),Z5216,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2155,Z6034,Z2155,Z2155⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6622,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z745 79),Z4747,(R Z7660 u104 104),(R u79 Z745 79)⟩,⟨Z1497,Z5483,Z1497,Z1497⟩,⟨Z2364,Z6156,Z2364,Z2364⟩,⟨(R u63 Z3271 63),Z6827,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,Z6907,(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z4800,Z7708,(R u15 Z766 15)⟩,⟨Z1542,Z5606,Z1542,Z1542⟩,⟨(R Z2400 u102 102),Z6194,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z188,Z3639,Z7041,Z188⟩,⟨(R u24 Z987 24),Z4919,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1879,(R (R Z5804 u102 102) u120 120),Z1879,Z1879⟩,⟨(R u113 Z2632 113),(R Z6324 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3843,Z7239,(R u1 Z426 1)⟩,⟨(R u24 Z1188 24),Z5053,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2055 u36 36),Z5874,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2927 49),(R Z6532 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z618,(R Z4458 u120 120),(R (R Z7396 u116 116) u122 122),Z618⟩,⟨Z1393,Z5267,Z1393,Z1393⟩,⟨(R u44 Z2245 44),Z6067,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3190,(R Z6670 u122 122),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,Z6935,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4851,(R Z7750 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1648,Z5701,Z1648,Z1648⟩,⟨(R (R Z2501 u104 104) u108 108),Z6220,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R u22 Z261 22),Z3690,(R Z7081 u122 122),(R u22 Z261 22)⟩,⟨(R u22 Z1032 22),(R Z4957 u102 102),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1925,(R Z5820 u120 120),Z1925,Z1925⟩,⟨(R u49 Z2718 49),Z6416,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3883,(R (R Z7275 u104 104) u116 116),(R Z484 u26 26)⟩,⟨Z1235,Z5137,Z1235,Z1235⟩,⟨Z2116,Z5972,Z2116,Z2116⟩,⟨(R Z2991 u26 26),Z6564,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z691,(R Z4620 u102 102),Z7451,Z691⟩,⟨(R u90 Z1423 90),Z5299,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2303,(R Z6098 u122 122),Z2303,Z2303⟩,⟨Z3227,(R (R Z6707 u116 116) u122 122),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R Z6979 u116 116),(R u1 Z92 1)⟩,⟨Z926,Z4878,(R Z7839 u122 122),Z926⟩,⟨(R Z1734 u36 36),Z5732,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2528 113),Z6246,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3732,(R (R Z7171 u116 116) u122 122),(R u79 Z328 79)⟩,⟨(R u22 Z1083 22),Z5006,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1941,Z5838,Z1941,Z1941⟩,⟨(R u22 Z2762 22),Z6458,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z507,Z4036,Z7322,Z507⟩,⟨Z1280,Z5174,Z1280,Z1280⟩,⟨Z2142,(R Z6018 u116 116),Z2142,Z2142⟩,⟨Z3075,Z6594,Z3075,Z3075⟩⟩,⟨⟨Z717,(R Z4712 u120 120),(R Z7616 u104 104),Z717⟩,⟨Z1447,Z5447,Z1447,Z1447⟩,⟨Z2352,Z6131,Z2352,Z2352⟩,⟨(R u127 Z3257 127),Z6752,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3586,(R Z7000 u122 122),(R Z163 u36 36)⟩,⟨(R u24 Z971 24),(R Z4895 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u100 Z1797 100),Z5752,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2544 49),Z6286,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3767,Z7196,(R u24 Z372 24)⟩,⟨(R u24 Z1130 24),Z5032,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2027 u104 104),(R Z5857 u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2826 63),Z6495,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4178 u120 120),(R Z7359 u116 116),(R u44 Z580 44)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5236,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2171,Z6040,Z2171,Z2171⟩,⟨(R u63 Z3126 63),(R Z6627 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4751,(R Z7669 u104 104),(R u79 Z749 79)⟩,⟨Z1503,(R Z5491 u120 120),Z1503,Z1503⟩,⟨Z2369,Z6163,Z2369,Z2369⟩,⟨(R u127 Z3293 127),Z6837,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34696 ok34696)
