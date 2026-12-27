import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s27738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 8560226092389193351210) (lf 57349)) (node (lf 8486285992611741450374) (lf 7822257242551085383708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434569) (lf 9298276037806919712880) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 7748434226463977652232) (lf 2007157) (lf 2007157))) (node (node (lf 11342520453) (lf 1080971124227833896) (lf 882808888305942588) (lf 11342520453)) (node (lf 11289920815357025861650) (lf 9150449844055423057960) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101255893) (lf 860290892853379092) (lf 15101255893) (lf 15101255893)) (node (lf 16846250203) (lf 8560181039900245147660) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 981897981551394894) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 7822284278442500816950) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 115461539381296) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 7748542319452104507412) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 1116992771199516696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729796874311) (lf 9298140903429819285568) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 1044950569250971730) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 7453250308979743342630) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 92369915805720) (lf 936856480001851440) (lf 1597575)) (node (lf 15637749927) (lf 981870486714122268) (lf 15637749927) (lf 15637749927)) (node (lf 102157552558725185994768402) (lf 105012487651336) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641205973) (lf 7674737322161552801800) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1155085) (lf 1008901984982138926) (lf 8560181070686570725444) (lf 1155085)) (node (lf 2007189) (lf 8265105207707556298792) (lf 2007189) (lf 2007189)) (node (lf 1126021967331868874) (lf 105014769303588) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975676) (lf 81367081975828) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 954848892909928580) (lf 1117010368419266646) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564859) (lf 8265105215404137693238) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 105015306715186) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 909818389160312868) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 131948912115736) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 1080980466318344264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 8559919828922833928200) (lf 7449960495) (lf 7449960495)) (node (lf 3490127) (lf 7453367402570055188518) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630814725) (lf 878294296783290396) (lf 945870276460675120) (lf 4630814725)) (node (lf 12684976269) (lf 8855419025868775440412) (lf 12684976269) (lf 12684976269)) (node (lf 8929206034056095482002) (lf 860268902083624972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 9003056017858387312648) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 1008913531129298998) (lf 7748542346939895201862) (lf 11745222791)) (node (lf 16711606441) (lf 9297978763947629002798) (lf 16711606441) (lf 16711606441)) (node (lf 6510256157) (lf 127550328922148) (lf 6510256157) (lf 6510256157)) (node (lf 2105567) (lf 7231889370199221420052) (lf 2105567) (lf 2105567))) (node (node (lf 1261021641035644936) (lf 756690501989793816) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 680003) (lf 1080966172667084858) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 107764958199876) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 97863783039012) (lf 3260709) (lf 3260709))) (node (node (lf 15100813469) (lf 1117024657037197336) (lf 15100813469) (lf 15100813469)) (node (lf 614413) (lf 8855392031758801862734) (lf 614413) (lf 614413)) (node (lf 62129722695761) (lf 747672307484622856) (lf 62129722695761) (lf 62129722695761)) (node (lf 3473761) (lf 8560235097389424853030) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208302727) (lf 1135014318951071772) (lf 9002902918560800620594) (lf 11208302727)) (node (lf 131403384938639) (lf 8264961092519480180776) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 945860934504169484) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018101) (lf 76973061996556) (lf 17249018101) (lf 17249018101))) (node (node (lf 1204243) (lf 1135012670153392192) (lf 8560235117180634153034) (lf 1204243)) (node (lf 9224227824150620029082) (lf 8265096203806836424750) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 105014769352746) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 7453331363877431509012) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 1080956277062172696) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 1080969471201968192) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 111063493083210) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424567) (lf 108858899480612) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 7084333436405832597532) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 9150666041026793046100) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 747672312182259720) (lf 1990771) (lf 1990771)) (node (lf 3457393) (lf 8560090984400371990570) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 90119) (lf 3416479) (lf 882803388063301680) (lf 90119)) (node (lf 26940786663461) (lf 864776895194464284) (lf 26940786663461) (lf 26940786663461)) (node (lf 7584096337) (lf 107764958093380) (lf 7584096337) (lf 7584096337)) (node (lf 13724918087124272316500) (lf 7305757404690416893960) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5033271307) (lf 878301994572759086) (lf 909830486070214716) (lf 5033271307)) (node (lf 12550824083) (lf 1008898681950765096) (lf 12550824083) (lf 12550824083)) (node (lf 15034138836) (lf 909832138022010900) (lf 15034138836) (lf 15034138836)) (node (lf 68727732084845) (lf 8560199054298754662412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182728842672787832836) (lf 1080977173353726030) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980123837) (lf 9298023804341949300790) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 12818677808) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 7748569341049868779540) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413179532) (lf 1135009369000722456) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 44535120437257) (lf 9150666030031676768320) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181262891) (lf 127556167499880) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 882796790993518630) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 107214597963800) (lf 1098986069003108400) (lf 1597587)) (node (lf 1400875) (lf 1134992876326420508) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 882810539452432392) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549861) (lf 7674755336560062316552) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155211) (lf 1116988376039227438) (lf 8560199085085080240196) (lf 1155211)) (node (lf 65424633258023) (lf 8265123222106065813544) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 105015977410596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 936830091722522644) (lf 1056887) (lf 1056887))) (node (node (lf 5838675991) (lf 1117012567442522202) (lf 5838675991) (lf 5838675991)) (node (lf 35738221944865) (lf 8265123229802647207990) (lf 35738221944865) (lf 35738221944865)) (node (lf 7852564517) (lf 1044940129527726140) (lf 7852564517) (lf 7852564517)) (node (lf 3473689) (lf 909820588183601188) (lf 3473689) (lf 3473689))) (node (node (lf 1237135) (lf 1008922871206674456) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 1080981565829988424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 6272559592575707807752) (lf 16175194343) (lf 16175194343)) (node (lf 3195219) (lf 882796793678037030) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10000375941) (lf 864780749122306076) (lf 1044950569250865200) (lf 10000375941)) (node (lf 12617859212) (lf 9298167905236374257692) (lf 12617859212) (lf 12617859212)) (node (lf 5704933397) (lf 860280996711710732) (lf 5704933397) (lf 5704933397)) (node (lf 9150697582724241866934) (lf 7305577262904345001996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14026924173) (lf 1008913531397734458) (lf 936857581392625734) (lf 14026924173)) (node (lf 136352328237224) (lf 8265006131814288850990) (lf 136352328237224) (lf 136352328237224)) (node (lf 1024085) (lf 134148203995172) (lf 1024085) (lf 1024085)) (node (lf 2056383) (lf 846758097833033748) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 864776894657298456) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 9298113878533520130106) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1098986069003329604) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 1044938474622779428) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 6715371533333206204444) (lf 303139) (lf 303139)) (node (lf 5436383245) (lf 8855446074954330406990) (lf 5436383245) (lf 5436383245)) (node (lf 62129454063665) (lf 846751500763168776) (lf 62129454063665) (lf 62129454063665)) (node (lf 3162467) (lf 9003056034351061729318) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 864783498371137576) (lf 7748569357542543196210) (lf 11208417415)) (node (lf 1071961176664227982) (lf 837761894499958824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098995421161226388) (lf 105012756578316) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105593) (lf 801717702841729036) (lf 2105593) (lf 2105593))) (node (node (lf 5570256915) (lf 116559171977288) (lf 9003056054142271029322) (lf 5570256915)) (node (lf 35738222026781) (lf 9150548926545760272430) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101206689) (lf 909832139498405930) (lf 15101206689) (lf 15101206689)) (node (lf 8657838145) (lf 7305793440084505690132) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537319477269) (lf 864786790262095896) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217785703672605851654) (lf 8265069192104676802624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1098989367538212938) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 1044946171204288548) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120685952419553314) (lf 8855220867485170778140) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405532717255) (lf 8855419057754612645974) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896947) (lf 7674611221371986198536) (lf 7986896947) (lf 7986896947)) (node (lf 3178869) (lf 7748515309948968140842) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 97863783039024) (lf 1106053)) (node (lf 57727649128487) (lf 8043645193033766928412) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101206735) (lf 666607515869544456) (lf 15101206735) (lf 15101206735)) (node (lf 136905641320661) (lf 7305793433487435923464) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403029131) (lf 95668450951214) (lf 936852083834486844) (lf 10403029131)) (node (lf 1548467) (lf 8265069178910537269288) (lf 1548467) (lf 1548467)) (node (lf 16644833492) (lf 945860935041040404) (lf 16644833492) (lf 16644833492)) (node (lf 8389566573) (lf 8560226075896518934540) (lf 8389566573) (lf 8389566573))) (node (node (lf 10182981046451145187332) (lf 981901280086278228) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2072765) (lf 1116992771199664182) (lf 2072765) (lf 2072765)) (node (lf 1990819) (lf 860290894866645042) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 8560235087493820203028) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 1008911876090232856) (lf 221207) (lf 221207)) (node (lf 12101424440460528091144) (lf 963883575726948424) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16846250155) (lf 134153237332076) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 1044926379994775590) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 117660831105048) (lf 1044943972181000240) (lf 1409359877)) (node (lf 10994736881380318601250) (lf 8043735265026314502172) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410819158163) (lf 945860934235734024) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 9002920909869565952008) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 864791194952532022) (lf 936856481880997956) (lf 1171471)) (node (lf 12282388631) (lf 9150593959243499175976) (lf 12282388631) (lf 12282388631)) (node (lf 6510305309) (lf 108858027065380) (lf 6510305309) (lf 6510305309)) (node (lf 1007727) (lf 1098959680723779604) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 1117015863829921888) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288176160) (lf 9298239977124063477814) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16443547845) (lf 909834889686761540) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 103358119936036) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 1080981565829988376) (lf 1318945) (lf 1318945)) (node (lf 5436432453) (lf 1135026961187029064) (lf 5436432453) (lf 5436432453)) (node (lf 16040943791) (lf 7231790284410349322248) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 7674755353052736733222) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 927831143905607708) (lf 1099005860212703280) (lf 1105927)) (node (lf 26941189349391) (lf 6715398561528040243240) (lf 26941189349391) (lf 26941189349391)) (node (lf 7852433477) (lf 882782499154460684) (lf 7852433477) (lf 7852433477)) (node (lf 13872528070710259515496) (lf 666609717912698892) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14027071629) (lf 981890282822516800) (lf 9002956972751445442630) (lf 14027071629)) (node (lf 94905178124558541550665754) (lf 954858784151896110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 882810541465698342) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 1044916484390125588) (lf 1958079) (lf 1958079))) (node (node (lf 85232590957988797898440714) (lf 981870486713761816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 97926681115941660810297348) (lf 9298167921729048674362) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1044943972181205062) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 936856480001851428) (lf 3359023) (lf 3359023))) (node (node (lf 1368227) (lf 7822176177757792567324) (lf 1368227) (lf 1368227)) (node (lf 892997) (lf 9298239990318203011150) (lf 892997) (lf 892997)) (node (lf 111225898279995991730552880) (lf 936823494652755976) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3178857) (lf 909820588183650346) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1122313) (lf 927833893154439208) (lf 9002956961756329164850) (lf 1122313)) (node (lf 62126769446953) (lf 9150422822457658785832) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248573974) (lf 1098955282677751820) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255266907) (lf 1044912086343614476) (lf 8255266907) (lf 8255266907))) (node (node (lf 12013707411) (lf 123156241842248) (lf 9002956978249003581520) (lf 12013707411)) (node (lf 1423172670715281436) (lf 9298167915131978907694) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942183) (lf 105015306240048) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 8560172037099036901396) (lf 17249050817) (lf 17249050817))) (node (node (lf 85835946946058649289785356) (lf 1080959575597105176) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393151111) (lf 8265096213702441074752) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388457) (lf 1044949469739221055) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375425) (lf 1044949469739221028) (lf 3375425) (lf 3375425))) (node (node (lf 96218610196615) (lf 819740898920677404) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297806) (lf 8855446081551400173658) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 846751500763267080) (lf 16846332147) (lf 16846332147)) (node (lf 3342709) (lf 7674737340853250474026) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1597573) (lf 13086818339) (lf 1044938474622779440) (lf 1597573)) (node (lf 57727112224777) (lf 9298023790048298139676) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 74773166325768) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 8560172030501967134728) (lf 16443662549) (lf 16443662549))) (node (node (lf 11476885643) (lf 963865988708352046) (lf 1098981670956924988) (lf 11476885643)) (node (lf 16443220147) (lf 8265096200508301541416) (lf 16443220147) (lf 16443220147)) (node (lf 138003407855819) (lf 105013293449236) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 945832894810177548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537312389) (lf 981902379597906006) (lf 10537312389) (lf 10537312389)) (node (lf 516155) (lf 8265096208204882935862) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 909832140035276850) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 1098959680724369428) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 113254932742168) (lf 1319067) (lf 1319067)) (node (lf 7181295691) (lf 1117005965339246664) (lf 7181295691) (lf 7181295691)) (node (lf 1957999) (lf 6124949611188743929864) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 8560090982201348735014) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 131954482479128) (lf 945866977925742640) (lf 2483134469)) (node (lf 11745452171) (lf 9298113862040845713436) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056162730178) (lf 105012488142856) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 9002947931467330224136) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171591) (lf 927848737836482614) (lf 1044942872938086468) (lf 1171591)) (node (lf 9076653868811560468630) (lf 9298275998224501112872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 745501) (lf 114355585286180) (lf 745501) (lf 745501)) (node (lf 115457138689183988937637950) (lf 7748380189865518874644) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 963870385950048390) (lf 1117024662070427760) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 8265006138411358617658) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 945863686705791044) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 114354578391076) (lf 3522847) (lf 3522847))) (node (node (lf 4362346521) (lf 1135026961187029016) (lf 4362346521) (lf 4362346521)) (node (lf 614469) (lf 1117024657037197384) (lf 614469) (lf 614469)) (node (lf 8855513644349823500462) (lf 7748299118475156291592) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539287) (lf 9002920926362240368678) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4765048839) (lf 1008913529384468508) (lf 8560172053591711318066) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 9150368779262130241576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916741) (lf 909832137485139980) (lf 14295916741) (lf 14295916741)) (node (lf 1693423836756607080) (lf 882782497342259212) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 114358739894408) (lf 1080969474624847936) (lf 7748569370736682729546) (lf 114358739894408)) (node (lf 102816351084699) (lf 1135002771931070510) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 945860936248999974) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 8560090972305744085012) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 1134992876326060056) (lf 14698127515) (lf 14698127515)) (node (lf 125357547602052) (lf 927847081589669952) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500738633) (lf 1004417079669555274) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244337) (lf 1098986069003108388) (lf 3244337) (lf 3244337))) (node (node (lf 1315106069458231330) (lf 8855193845887406506012) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1695823) (lf 8855419056655101018196) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 747672308155727880) (lf 140753663541480) (lf 140753663541480)) (node (lf 3309933) (lf 93465736511530) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9740061028098481635332) (lf 981877088682983464) (lf 7305793462074738245692) (lf 9740061028098481635332)) (node (lf 1466419) (lf 7822284270745919422504) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 860280997248581652) (lf 16577650887) (lf 16577650887)) (node (lf 16980599003) (lf 7453367388276404027404) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 136352529055816) (lf 1044950569519480914) (lf 12013756563)) (node (lf 12953559227) (lf 8264979114614571089974) (lf 12953559227) (lf 12953559227)) (node (lf 1925349) (lf 108864469516336) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 8560181044298291658772) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914654638229) (lf 100060390408216) (lf 103914654638229) (lf 103914654638229)) (node (lf 1035945575395639430) (lf 8855401031261475225664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 122609506025552) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506497) (lf 1098993765584617508) (lf 3506497) (lf 3506497))) (node (node (lf 100617059360903) (lf 8855256896282189807644) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465225) (lf 9298276025712291807322) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 936823494652854280) (lf 16846315731) (lf 16846315731)) (node (lf 3424633) (lf 8560199070791429079082) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 936842188229836842) (lf 90117)) (node (lf 8486322021408760414342) (lf 8264979100320919928860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192783) (lf 105012756471820) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867093) (lf 801715507710803976) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 92368171745412) (lf 1116985077504344104) (lf 7674737350748855124028) (lf 92368171745412)) (node (lf 12550856883) (lf 9298023796645367906344) (lf 12550856883) (lf 12550856883)) (node (lf 16711868629) (lf 882810540257738772) (lf 16711868629) (lf 16711868629)) (node (lf 16846119099) (lf 9002902897670079692812) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944596496403) (lf 1008919577168183374) (lf 15944596496403) (lf 15944596496403)) (node (lf 16980091067) (lf 8265006136212335362102) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 115455096930352) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 8560199058696801173524) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228692) (lf 864793387331960856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 44535120453641) (lf 8855446067257749012544) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742795) (lf 115461539594322) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 7674611237864660615206) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204363) (lf 107213658325016) (lf 945863679390810160) (lf 1204363)) (node (lf 128104447402121) (lf 1008892084880998428) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438002440724053245970) (lf 860285394489851912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114405) (lf 8560181037701221892104) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946263563) (lf 1008913530592428078) (lf 891820485607211076) (lf 1946263563)) (node (lf 134153036513428) (lf 8855401018067335692328) (lf 134153036513428) (lf 134153036513428)) (node (lf 999919527894007962) (lf 12818186276) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140754468946108) (lf 846758097832935444) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1237015) (lf 1135024766928781398) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 8855401025763917086774) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 1098983324385181746) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 936839987327189028) (lf 3375385) (lf 3375385))) (node (node (lf 1269903) (lf 138546787188760) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 1135023662652096584) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927727) (lf 630578721870413832) (lf 7449927727) (lf 7449927727)) (node (lf 3539279) (lf 7674728331454972461094) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9463472261) (lf 783715955829489692) (lf 1044949469739221040) (lf 9463472261)) (node (lf 12617859212) (lf 9298140883638609985564) (lf 12617859212) (lf 12617859212)) (node (lf 1744981) (lf 666609717040283660) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 1098953083654602760) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 1116999922186387510) (lf 8560199086184591867974) (lf 13892706439)) (node (lf 1581225) (lf 7822257252446690033710) (lf 1581225) (lf 1581225)) (node (lf 1024097) (lf 12818677796) (lf 1024097) (lf 1024097)) (node (lf 2105535) (lf 7453250299084138692628) (lf 2105535) (lf 2105535))) (node (node (lf 1261025489527685128) (lf 783712100156669976) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1614019) (lf 1135009369000837178) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 107759388057668) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 1098976173398310948) (lf 3309861) (lf 3309861))) (node (node (lf 1581217) (lf 1135039055815114776) (lf 1581217) (lf 1581217)) (node (lf 7315480589) (lf 8265105228598277226574) (lf 7315480589) (lf 7315480589)) (node (lf 62129722695729) (lf 765686706262540296) (lf 62129722695729) (lf 62129722695729)) (node (lf 3490145) (lf 945847188461338662) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355786375) (lf 783718705078321192) (lf 7748542335944778924082) (lf 13355786375)) (node (lf 855780147877691534) (lf 8855256902879259574312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416773) (lf 945832893937762316) (lf 16443416773) (lf 16443416773)) (node (lf 16712114409) (lf 1098955282677268492) (lf 16712114409) (lf 16712114409))) (node (node (lf 3422724115) (lf 1135014321366990912) (lf 945866979670638666) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 8855392014166615818286) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 860285396771553322) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 7674692292762348781588) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 1116985074618007576) (lf 14698373275) (lf 14698373275)) (node (lf 56630687883271) (lf 1116998268757803072) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751488355205487820872) (lf 111057922941002) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506487) (lf 1098987168514752548) (lf 3506487) (lf 3506487))) (node (node (lf 30239724216359) (lf 783712101901647900) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967755) (lf 9298239993616737894484) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255348851) (lf 765686706665242632) (lf 8255348851) (lf 8255348851)) (node (lf 3482023) (lf 9002812842170206535722) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3359103) (lf 936846584397054000) (lf 155655)) (node (lf 22542605918217) (lf 7600923335263932383260) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192777) (lf 127556167467103) (lf 62128917192777) (lf 62128917192777)) (node (lf 13724936101522781798484) (lf 7674692286165279014920) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2885902347) (lf 837765199141748782) (lf 9002920938456868274236) (lf 2885902347)) (node (lf 16308986035) (lf 1080956277062434856) (lf 16308986035) (lf 16308986035)) (node (lf 136354475983060) (lf 909808494965243924) (lf 136354475983060) (lf 136354475983060)) (node (lf 68727732019261) (lf 909804097791148044) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10182981046451145187346) (lf 1117005968225271886) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16980123837) (lf 963870381587365942) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 7248535600) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 8560226080294565445652) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 105557948629016) (lf 270359) (lf 270359)) (node (lf 57729259970569) (lf 9298239982621621616704) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 127550597431391) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 891803990382477350) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 13086818328) (lf 909835981346619440) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 8265069172313467502620) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605092925651) (lf 882780300131205128) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549845) (lf 7748542312855034740744) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537246853) (lf 1116999921649516590) (lf 909834884116725828) (lf 10537246853)) (node (lf 11437512784544503578646) (lf 9150566937645734903848) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510305365) (lf 107764957872164) (lf 6510305365) (lf 6510305365)) (node (lf 1056879) (lf 945837291111481364) (lf 1056879) (lf 1056879))) (node (node (lf 3691175943) (lf 1135026965952036954) (lf 3691175943) (lf 3691175943)) (node (lf 70922862567473) (lf 8855446061760190873654) (lf 70922862567473) (lf 70922862567473)) (node (lf 6778560549) (lf 105015977803836) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 936842186350477348) (lf 3490073) (lf 3490073))) (node (node (lf 1564823) (lf 1080980466318344216) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 1008926169741606984) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 666607514862911496) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 9002893904764476096550) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221601413) (lf 878307490923020316) (lf 115455969345584) (lf 13221601413)) (node (lf 1540236) (lf 9150666010240467468316) (lf 1540236) (lf 1540236)) (node (lf 64327135158341) (lf 105012756086796) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 14026924169) (lf 1116999922454822970) (lf 9002947965552190685254) (lf 14026924169)) (node (lf 1531963) (lf 8855301942174068244526) (lf 1531963) (lf 1531963)) (node (lf 696349) (lf 105014500917286) (lf 696349) (lf 696349)) (node (lf 2023663) (lf 882786895388868628) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 85766739034136) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 8265123232001670463546) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 909835989198389318) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 103361341259812) (lf 3227943) (lf 3227943))) (node (node (lf 319523) (lf 6862945485923151052828) (lf 319523) (lf 319523)) (node (lf 893009) (lf 9150593980134220103758) (lf 893009) (lf 893009)) (node (lf 111225898279995991999184976) (lf 882780298319003656) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3260771) (lf 1098969576329019430) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355901063) (lf 878307491728326696) (lf 8560226096787239862322) (lf 13355901063)) (node (lf 35737416622121) (lf 7822257249148155150376) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 76973062479884) (lf 1761367) (lf 1761367)) (node (lf 2040041) (lf 882782497342357516) (lf 2040041) (lf 2040041))) (node (node (lf 5570453523) (lf 116561319460936) (lf 1098989367538319434) (lf 5570453523)) (node (lf 68723839311931) (lf 9298140893534214635566) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564843680) (lf 945860936517435434) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249050873) (lf 7453367392674450538516) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 95662343831576) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821732469624815622) (lf 8855365002464456196160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 945870276460675135) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440955) (lf 111057922768932) (lf 3440955) (lf 3440955))) (node (node (lf 88859811084653856798556166) (lf 9150368772665060474908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 9298167937122211463254) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332403) (lf 8560054936911655288840) (lf 8255332403) (lf 8255332403)) (node (lf 3195253) (lf 8560172049193664806954) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1098976173398310960) (lf 1138821)) (node (lf 57727112241161) (lf 8265006121918684200988) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 860268901815189512) (lf 16174948559) (lf 16174948559)) (node (lf 16712114419) (lf 7453367386077380771848) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476770955) (lf 107214061240366) (lf 9002947960054632546364) (lf 11476770955)) (node (lf 1466517) (lf 8855364989270316662824) (lf 1466517) (lf 1466517)) (node (lf 1794139) (lf 945837291984273428) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 936825695555420172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537312403) (lf 1008922875703066708) (lf 10537312403) (lf 10537312403)) (node (lf 16980091037) (lf 7896134305132256542774) (lf 16980091037) (lf 16980091037)) (node (lf 1597603) (lf 882810542271004722) (lf 1597603) (lf 1597603)) (node (lf 3211529) (lf 9002956945263654748180) (lf 3211529) (lf 3211529))) (node (node (lf 188431) (lf 1080969471201902616) (lf 188431) (lf 188431)) (node (lf 12101532530700077006856) (lf 981897974504865864) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15772246187) (lf 134148204101727) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 91266713255974) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 119859854393368) (lf 108858899480624) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 8265096193911231774748) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 945830694914506760) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 7748569334452799012872) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154239499) (lf 878307492667850806) (lf 9002947964452679057476) (lf 3154239499)) (node (lf 16577388723) (lf 9298167911833444024360) (lf 16577388723) (lf 16577388723)) (node (lf 745557) (lf 111063492804644) (lf 745557) (lf 745557)) (node (lf 1007711) (lf 747678905225494548) (lf 1007711) (lf 1007711))) (node (node (lf 12282159239) (lf 1117015865977405536) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705503264) (lf 9298276005921082507318) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 134155989721284) (lf 909834883244310596) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490077) (lf 107756703318052) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 1117010363385823256) (lf 2214830105) (lf 2214830105)) (node (lf 663627) (lf 1080987063388209224) (lf 663627) (lf 663627)) (node (lf 16040911055) (lf 7305577260705321746440) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 7748542329347709157414) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617319431) (lf 954870333855924252) (lf 134148204101680) (lf 2617319431)) (node (lf 61026184060971) (lf 783718698971414568) (lf 61026184060971) (lf 61026184060971)) (node (lf 5704818709) (lf 1004410478438940684) (lf 5704818709) (lf 5704818709)) (node (lf 1693423836756623476) (lf 9002677717688710758412) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14027071625) (lf 981891934036115520) (lf 1044943972449714246) (lf 14027071625)) (node (lf 94905178124558541550600218) (lf 1008901980485648430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 882796792805621798) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 81371108605972) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 1008892084880637976) (lf 10537361555) (lf 10537361555)) (node (lf 125908377182341) (lf 9150666026733141884986) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 108864469827654) (lf 15503777959) (lf 15503777959)) (node (lf 3440943) (lf 945863679390810148) (lf 3440943) (lf 3440943))) (node (node (lf 1400995) (lf 7895963154052764991516) (lf 1400995) (lf 1400995)) (node (lf 565261) (lf 9298276019115222040654) (lf 565261) (lf 565261)) (node (lf 111225898279994892218925104) (lf 1044909887320260616) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3211625) (lf 936842186350526506) (lf 3211625) (lf 3211625)))) (node (node (node (lf 22541666164743) (lf 927848736896958504) (lf 1044932977333436466) (lf 22541666164743)) (node (lf 1369129474381430824) (lf 9297996775047603634216) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430134471) (lf 105013292859412) (lf 14430134471) (lf 14430134471)) (node (lf 8255135803) (lf 76973062094860) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 123158389325896) (lf 1044949470007853136) (lf 14161191059)) (node (lf 1423205656265465914) (lf 9150666020136072118318) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 942187) (lf 105015977410608) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 882786898073387028) (lf 17249018097) (lf 17249018097))) (node (node (lf 86322065875085) (lf 1116988373152940056) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575865442498) (lf 8855392024062220468288) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803241) (lf 1044949469739343952) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408193) (lf 114356457701412) (lf 3408193) (lf 3408193))) (node (node (lf 127005338443943) (lf 7822239228152575868956) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125265038) (lf 9150593986731289870426) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662547) (lf 882780298319101960) (lf 16443662547) (lf 16443662547)) (node (lf 3252619) (lf 891806191956049962) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 123158389325859) (lf 103361341259824) (lf 1138823)) (node (lf 57727649128457) (lf 927827290380369948) (lf 57727649128457) (lf 57727649128457)) (node (lf 63228026216531) (lf 860278797419986952) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028069) (lf 882780301003620360) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 963877534318641198) (lf 7453376426261984362564) (lf 13624369291)) (node (lf 16443138197) (lf 8855392010868080934952) (lf 16443138197) (lf 16443138197)) (node (lf 120410684874907) (lf 81371108990996) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719037) (lf 1044912086612508684) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 117108525670533) (lf 1008923975214694486) (lf 117108525670533) (lf 117108525670533)) (node (lf 516151) (lf 8855392018564662329398) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 936853737799548978) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 91262686642212) (lf 3178773) (lf 3178773))) (node (node (lf 1319063) (lf 117653516124184) (lf 1319063) (lf 1319063)) (node (lf 5302214667) (lf 1135020364117164104) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 630578717843881992) (lf 7584211023) (lf 7584211023)) (node (lf 3359055) (lf 9002812839971183280166) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 136352529055768) (lf 1044946171204288560) (lf 4630618117)) (node (lf 15772016811) (lf 8265105201110486532124) (lf 15772016811) (lf 15772016811)) (node (lf 8043744303020015894674) (lf 74774039224328) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 945830695786921992) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433743) (lf 963877534855512118) (lf 9003056050843736145988) (lf 1433743)) (node (lf 1581239) (lf 819750794525327406) (lf 1581239) (lf 1581239)) (node (lf 8389353501) (lf 115461539381284) (lf 8389353501) (lf 8389353501)) (node (lf 2105595) (lf 747678909252026388) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 1135039058432458864) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 8855301948771138011194) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 945863680263340100) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 127550328537124) (lf 3178789) (lf 3178789))) (node (node (lf 6509830169) (lf 1080987063388209176) (lf 6509830169) (lf 6509830169)) (node (lf 7315480645) (lf 1135039055815114824) (lf 7315480645) (lf 7315480645)) (node (lf 1974385) (lf 8559955857719852957704) (lf 1974385) (lf 1974385)) (node (lf 3318163) (lf 7748569350945473429542) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79187223900077411688054791) (lf 1080953531236483100) (lf 882803390747803698) (lf 79187223900077411688054791)) (node (lf 91277957943850287122137102) (lf 9297942731852075089960) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416787) (lf 1004413776973873164) (lf 16443416787) (lf 16443416787)) (node (lf 16712130805) (lf 909804095509135372) (lf 16712130805) (lf 16712130805))) (node (node (lf 114359947870348) (lf 1080971125838446656) (lf 8560226109981379395658) (lf 114359947870348)) (node (lf 138001260109995) (lf 7822347324439237607470) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 1044940128051331110) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 9002812830075578630164) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 783718697226534936) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 954868679756546112) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642313) (lf 945866977925742655) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 909835981346619428) (lf 3162419) (lf 3162419))) (node (node (lf 10773348921001831055364) (lf 9150341751067296202780) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465414) (lf 9298140914424935563348) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507124957392) (lf 6936723444023752441864) (lf 132507124957392) (lf 132507124957392)) (node (lf 3285391) (lf 7231925411090868355114) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152082650513412) (lf 1008898686447255592) (lf 7453367414664683094076) (lf 9740205152082650513412)) (node (lf 32439284424723) (lf 7896071247040891846696) (lf 32439284424723) (lf 32439284424723)) (node (lf 14430036119) (lf 105013292957716) (lf 14430036119) (lf 14430036119)) (node (lf 16980598971) (lf 7674728317161321299980) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 138549404860488) (lf 9003056058540317540434) (lf 14161240211)) (node (lf 12953559227) (lf 8855274924974350483510) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 111063492804656) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 891794097328144404) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914654638221) (lf 963870381587218456) (lf 103914654638221) (lf 103914654638221)) (node (lf 44535120453701) (lf 9150548936441364922432) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425576) (lf 1098992671106433104) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522881) (lf 127550597431332) (lf 3522881) (lf 3522881))) (node (node (lf 127005875364007) (lf 9150404801462079504412) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223439) (lf 9150666047623862812768) (lf 6510223439) (lf 6510223439)) (node (lf 16846315699) (lf 1044909887320358920) (lf 16846315699) (lf 16846315699)) (node (lf 3449251) (lf 909820590465564714) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 1044928579286925354) (lf 155653)) (node (lf 8486322024707295297670) (lf 8855274910680699322396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223433) (lf 105013293342740) (lf 6510223433) (lf 6510223433)) (node (lf 112434676557187077582389332) (lf 9002812823478508863496) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1138699) (lf 1134999476013858856) (lf 8560181066288524214332) (lf 1138699)) (node (lf 12282388627) (lf 927833887450136616) (lf 12282388627) (lf 12282388627)) (node (lf 16711950551) (lf 882786897200971796) (lf 16711950551) (lf 16711950551)) (node (lf 9298289549712696230074) (lf 7674755338759085572108) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944596496389) (lf 1008919579315667022) (lf 15944596496389) (lf 15944596496389)) (node (lf 139100906021021) (lf 8855301946572114755638) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 127556167467056) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 909808495837659156) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228684) (lf 1008908577555300376) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 57729259986953) (lf 9150593972437638709312) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 115455969452114) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 801731996492890150) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 95668450738200) (lf 1044942872669356080) (lf 1597579)) (node (lf 15637749897) (lf 1080949679992668188) (lf 15637749897) (lf 15637749897)) (node (lf 102158438020455122562727954) (lf 801715506838388744) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114389) (lf 891787500258377736) (lf 16712114389) (lf 16712114389))) (node (node (lf 1206980094170578948) (lf 1080959579020197934) (lf 9002902928456405270596) (lf 1206980094170578948)) (node (lf 1499191) (lf 9150548923247225389096) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868826) (lf 105015306240036) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105000128700) (lf 882786895388770324) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1677910035) (lf 1008926176385433690) (lf 1677910035) (lf 1677910035)) (node (lf 1564847) (lf 9150548930943806783542) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 882810542942093372) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 1044926379994693668) (lf 3408153) (lf 3408153))) (node (node (lf 1564827) (lf 1008919572671741976) (lf 1564827) (lf 1564827)) (node (lf 120410416439435) (lf 981902372551442504) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 9002641686692668473352) (lf 7449731119) (lf 7449731119)) (node (lf 3244369) (lf 7748515307749944885286) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 878297595318222876) (lf 114356457701424) (lf 10000343173)) (node (lf 1540266) (lf 8855446047466539712540) (lf 1540266) (lf 1540266)) (node (lf 5704933445) (lf 105012755988492) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 666609713080860684) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 1135014320695902262) (lf 909835983628353606) (lf 13892968591)) (node (lf 2040001) (lf 864786790799114286) (lf 2040001) (lf 2040001)) (node (lf 794653) (lf 7248535588) (lf 794653) (lf 794653)) (node (lf 2056439) (lf 7674611227969055965204) (lf 2056439) (lf 2056439))) (node (node (lf 1261025489527668744) (lf 819740897712504856) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1630403) (lf 8855392020763685584954) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 122608700719172) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 909830483788398628) (lf 3326245) (lf 3326245))) (node (node (lf 1843361) (lf 1135043453861691416) (lf 1843361) (lf 1843361)) (node (lf 663621) (lf 8855401038958056620110) (lf 663621) (lf 663621)) (node (lf 70926084186161) (lf 74770012209160) (lf 70926084186161) (lf 70926084186161)) (node (lf 3514795) (lf 9002956955159259398182) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 878297596123529256) (lf 8560199075189475590194) (lf 11208351879)) (node (lf 1071961176664260774) (lf 9297978760649094119464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295802005) (lf 1044940126306500620) (lf 14295802005) (lf 14295802005)) (node (lf 16712114409) (lf 8560036924712169029644) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570207763) (lf 113260637044808) (lf 9002956974950468698186) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 9150539919346505515054) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450596896) (lf 882810541734133802) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969249) (lf 8560136008302017871892) (lf 8657969249) (lf 8657969249))) (node (node (lf 8043618171440365453450) (lf 1134999473395925016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768226848834) (lf 1135012667535720512) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205487820840) (lf 122609103372362) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522871) (lf 936859778536783908) (lf 3522871) (lf 3522871))) (node (node (lf 30239724199943) (lf 7822203199355556839452) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300559) (lf 9298276022413756923988) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679251) (lf 7305676339897124077576) (lf 7852679251) (lf 7852679251)) (node (lf 3506545) (lf 7453367404769078444074) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 945853783786012720) (lf 155659)) (node (lf 57727112241189) (lf 7822284264148849655836) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716473473078771784) (lf 860264503768612872) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13724936103172250566740) (lf 8560136001704948105224) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5033517067) (lf 864786796906020910) (lf 7748569363040101335100) (lf 5033517067)) (node (lf 16308920467) (lf 1116985074618269736) (lf 16308920467) (lf 16308920467)) (node (lf 16644751572) (lf 936853735786283028) (lf 16644751572) (lf 16644751572)) (node (lf 70926889558125) (lf 9002920912068589207564) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182981044251920580612) (lf 1117005970372755534) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139101174472861) (lf 1008906378532159542) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 134153237332016) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 936830093601931284) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 954868679756480536) (lf 270351) (lf 270351)) (node (lf 57729796874249) (lf 9298276011418640646208) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 1099005865245966440) (lf 16040943787) (lf 16040943787)) (node (lf 3227975) (lf 936839987327270950) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 113262784528408) (lf 936857579513495600) (lf 1089541)) (node (lf 58827831894059) (lf 8855364982673246896156) (lf 58827831894059) (lf 58827831894059)) (node (lf 118211795902611) (lf 891817738707189768) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443547861) (lf 8560199052099731406856) (lf 16443547861) (lf 16443547861))) (node (node (lf 1155205) (lf 1135002774548742190) (lf 7748569367438147846212) (lf 1155205)) (node (lf 11437512784544503480342) (lf 9298140890235679752232) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 794715) (lf 107758515421220) (lf 794715) (lf 794715)) (node (lf 1056863) (lf 1044916484390027284) (lf 1056863) (lf 1056863))) (node (node (lf 5838921751) (lf 1080987066810892384) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601584) (lf 9298167919530025418806) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16443580645) (lf 891820491177246788) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 93465736462372) (lf 3522841) (lf 3522841))) (node (node (lf 1564815) (lf 1117009263874179096) (lf 1564815) (lf 1564815)) (node (lf 1053962173196812426) (lf 1080983764853276744) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 6567707497755597504520) (lf 16175194287) (lf 16175194287)) (node (lf 3293523) (lf 7674737338654227218470) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13221666949) (lf 89620667236380) (lf 1098993765584617520) (lf 13221666949)) (node (lf 1433647) (lf 9298239962830412316700) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 860285394758287372) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621122665) (lf 7674512144379207122956) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805682313) (lf 105564055601216) (lf 8560235114981610897478) (lf 10805682313)) (node (lf 33539064487979) (lf 9150449847353957941294) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389304349) (lf 860285396503117862) (lf 8389304349) (lf 8389304349)) (node (lf 2023615) (lf 891794094777827348) (lf 2023615) (lf 2023615))) (node (node (lf 6107127819) (lf 927827290380009496) (lf 6107127819) (lf 6107127819)) (node (lf 5704851525) (lf 8855446063959214129210) (lf 5704851525) (lf 5704851525)) (node (lf 16040911015) (lf 936857580520210502) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 891820483057057828) (lf 3424553) (lf 3424553))) (node (node (lf 352291) (lf 7084306414808068325404) (lf 352291) (lf 352291)) (node (lf 663565) (lf 9298167932724164952142) (lf 663565) (lf 663565)) (node (lf 111225344864161882050265136) (lf 891787497707962376) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3309923) (lf 801734195516145706) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13356032135) (lf 92369916067880) (lf 936846586276347954) (lf 13356032135)) (node (lf 62125695688745) (lf 8264979106917989695528) (lf 62125695688745) (lf 62125695688745)) (node (lf 12617996332616565440534) (lf 122604942622732) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615707) (lf 909804095509233676) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 117660831105096) (lf 8560235120479169036368) (lf 10134659219)) (node (lf 68723570860061) (lf 8855446057362144362542) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 105014769844266) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 7674728321559367811092) (lf 17249050865) (lf 17249050865))) (node (node (lf 1946329101) (lf 954858784151683096) (lf 1946329101) (lf 1946329101)) (node (lf 98531217821735768159698950) (lf 9150512907644345892928) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404841) (lf 945870283775557712) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277117) (lf 1098989367538040868) (lf 3277117) (lf 3277117))) (node (node (lf 88859811120682653817520134) (lf 9297942725255005323292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125297862) (lf 9150666042126304673878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 765686710691774472) (lf 7718199347) (lf 7718199347)) (node (lf 3277173) (lf 9002893906963499352106) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 891816085010481200) (lf 1204357)) (node (lf 26940786647049) (lf 8855301932278463594524) (lf 26940786647049) (lf 26940786647049)) (node (lf 16175079633) (lf 666607518017028104) (lf 16175079633) (lf 16175079633)) (node (lf 139104664576213) (lf 7674728314962298044424) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624254603) (lf 927848737299611694) (lf 945859283089244220) (lf 13624254603)) (node (lf 2007219) (lf 9150512894450206359592) (lf 2007219) (lf 2007219)) (node (lf 6107586635) (lf 1044940126843371540) (lf 6107586635) (lf 6107586635)) (node (lf 8389566525) (lf 9002947933666353479692) (lf 8389566525) (lf 8389566525))) (node (node (lf 117108525670547) (lf 1117009268907638868) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 8855364996966898057270) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 882803389875388466) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 1044916484659019796) (lf 3293449) (lf 3293449))) (node (node (lf 778263) (lf 1116998268757737496) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 1008919572671742024) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 5460866824533992112136) (lf 8389533805) (lf 8389533805)) (node (lf 3424585) (lf 7231925408891845099558) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630585349) (lf 123156241842200) (lf 1098987168514752560) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 8855392004271011168284) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410953375891) (lf 1044940126038065160) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147495) (lf 8560226073697495678984) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301985295) (lf 107214598111286) (lf 8560235113882099269700) (lf 5301985295)) (node (lf 12282290327) (lf 9150666016837537234984) (lf 12282290327) (lf 12282290327)) (node (lf 6107602973) (lf 111057050353700) (lf 6107602973) (lf 6107602973)) (node (lf 974959) (lf 7231871355800711905300) (lf 974959) (lf 974959))) (node (node (lf 14429642887) (lf 1135030262339436640) (lf 14429642887) (lf 14429642887)) (node (lf 17248559293) (lf 864793387868880954) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 1004413780731969604) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 108856349163556) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 1008926169741606936) (lf 4362346525) (lf 4362346525)) (node (lf 7315529803) (lf 1117015860944044104) (lf 7315529803) (lf 7315529803)) (node (lf 16040911023) (lf 7453151213295266594824) (lf 16040911023) (lf 16040911023)) (node (lf 3473751) (lf 8560199068592405823526) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4764803079) (lf 981891931620196380) (lf 7674728338052042227762) (lf 4764803079)) (node (lf 25841409253391) (lf 7822203205952626606120) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433429) (lf 891817738975625228) (lf 7852433429) (lf 7852433429)) (node (lf 1693419988264583272) (lf 747674506507878412) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 87970460827784) (lf 1008911880586788928) (lf 9003056051943247773766) (lf 87970460827784)) (node (lf 103916399583387) (lf 1080959575597318190) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 891817740720455718) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 1098959680723877908) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 1080949679992307736) (lf 10537361547) (lf 10537361547)) (node (lf 125358554259650) (lf 9298239979323086733370) (lf 125358554259650) (lf 125358554259650)) (node (lf 9076870068535266164902) (lf 108858899685446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178801) (lf 1044942872669356068) (lf 3178801) (lf 3178801))) (node (node (lf 1466531) (lf 8043537106642709839900) (lf 1466531) (lf 1466531)) (node (lf 7315431437) (lf 8265105231896812109908) (lf 7315431437) (lf 7315431437)) (node (lf 132507192074449) (lf 74774038741000) (lf 132507192074449) (lf 132507192074449)) (node (lf 3342697) (lf 945849385739485226) (lf 3342697) (lf 3342697)))) (node (node (node (lf 22541666164741) (lf 954870334661230632) (lf 9003056040948131495986) (lf 22541666164741)) (node (lf 1369155862660497448) (lf 864783492264230952) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16577650899) (lf 81370236092436) (lf 16577650899) (lf 16577650899)) (node (lf 16980599027) (lf 7453286323483111211020) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 131952334995528) (lf 9003056057440805912656) (lf 12013723795)) (node (lf 1423205656064114716) (lf 9298239972726016966702) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 106994141370981130044981282) (lf 107764957872176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 9002893894868871446548) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186389) (lf 1135002771930857496) (lf 103914386186389) (lf 103914386186389)) (node (lf 963883583311200390) (lf 9150539929242110165056) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465828) (lf 114362027966544) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440961) (lf 1098992666072973348) (lf 3440961) (lf 3440961))) (node (node (lf 100616656707719) (lf 7896026204447548293148) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 9298167939321234718810) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 891787497708060680) (lf 16577880275) (lf 16577880275)) (node (lf 3375481) (lf 7674755355251759988778) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 131954482479139) (lf 891820483057057840) (lf 1204359)) (node (lf 10920940892388331929608) (lf 954848888547246108) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 63227757748243) (lf 747672311309844488) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104933028053) (lf 9002893888271801679880) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624500363) (lf 981880387217866798) (lf 7674737355146901635140) (lf 13624500363)) (node (lf 1548437) (lf 9150539916047970631720) (lf 1548437) (lf 1548437)) (node (lf 138003407855771) (lf 1098983322371915796) (lf 138003407855771) (lf 138003407855771)) (node (lf 140754468946164) (lf 9003056020057410568204) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14295474325) (lf 1008923977362178134) (lf 14295474325) (lf 14295474325)) (node (lf 516143) (lf 9150539923744552026166) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 945860937054306354) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 846767993437601828) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 119852807815192) (lf 1319055) (lf 1319055)) (node (lf 7181393995) (lf 981901273039798344) (lf 7181393995) (lf 7181393995)) (node (lf 7584210991) (lf 7453115184498247565320) (lf 7584210991) (lf 7584210991)) (node (lf 3440975) (lf 8560136018197622521894) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2483200005) (lf 138551552344088) (lf 111057922768944) (lf 2483200005)) (node (lf 15772115115) (lf 8855401011470265925660) (lf 15772115115) (lf 15772115115)) (node (lf 8929188018558074372242) (lf 1098983321566609416) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 9002956938666584981512) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695887) (lf 981891933365026870) (lf 1098986069003436100) (lf 1695887)) (node (lf 1499305) (lf 7822239238048180518958) (lf 1499305) (lf 1499305)) (node (lf 794709) (lf 115455096930340) (lf 794709) (lf 794709)) (node (lf 2105591) (lf 9002758786880050085908) (lf 2105591) (lf 2105591))) (node (node (lf 18143619751945) (lf 1135039060579942512) (lf 18143619751945) (lf 18143619751945)) (node (lf 581699) (lf 9150449853951027707962) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1044942878508122180) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 7248150564) (lf 3195173) (lf 3195173))) (node (node (lf 6510092321) (lf 1117015860944044056) (lf 6510092321) (lf 6510092321)) (node (lf 5033730061) (lf 1135043453861691464) (lf 5033730061) (lf 5033730061)) (node (lf 62129856946281) (lf 666607518889443336) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375457) (lf 8560226090190170095654) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597689991) (lf 1080971123422527516) (lf 9002893911361545863218) (lf 9597689991)) (node (lf 96218744414351) (lf 7084369471799921393704) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916693) (lf 936853735249412108) (lf 14295916693) (lf 14295916693)) (node (lf 16712130793) (lf 936825693676011532) (lf 16712130793) (lf 16712130793))) (node (node (lf 114359947870344) (lf 1116998271643877440) (lf 936859780415881290) (lf 114359947870344)) (node (lf 138001260044443) (lf 8855364992568851546158) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 105014501408806) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 7231970434992514236436) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111123) (lf 864783491727163416) (lf 14698111123) (lf 14698111123)) (node (lf 1026937276495052932) (lf 981890277923422272) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 945866985240674378) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195187) (lf 936857579513495588) (lf 3195187) (lf 3195187))) (node (node (lf 10773348921001831055364) (lf 9297915703657241051164) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465358) (lf 8855446078252865290324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541456) (lf 7674593206973476683784) (lf 140753663541456) (lf 140753663541456)) (node (lf 3375473) (lf 7453286339975785627690) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79791760605869319544422404) (lf 1008913530189774888) (lf 7674728343549600366652) (lf 79791760605869319544422404)) (node (lf 11289668611578869858322) (lf 8265006128515753967656) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 118211661586583) (lf 860285395295158292) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 882782500026875916) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 138551552344136) (lf 1098993765584830546) (lf 14161436819)) (node (lf 1548475) (lf 9297996782744185028662) (lf 1548475) (lf 1548475)) (node (lf 1876163) (lf 114362027737136) (lf 1876163) (lf 1876163)) (node (lf 17248821441) (lf 9002902902068126203924) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386137229) (lf 1008906378532012056) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259987013) (lf 9298122889031309770816) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465768) (lf 1098992666073096272) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3547567) (lf 1099005860212703268) (lf 3547567) (lf 3547567))) (node (node (lf 6715398561535624495238) (lf 9297978754052024352796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965263) (lf 9298240000213807661152) (lf 7583965263) (lf 7583965263)) (node (lf 16309182643) (lf 74774038839304) (lf 16309182643) (lf 16309182643)) (node (lf 3473785) (lf 9002920928561263624234) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 1098971775352274986) (lf 286725)) (node (lf 1384489) (lf 9150422815860589019164) (lf 1384489) (lf 1384489)) (node (lf 7583965257) (lf 12818571312) (lf 7583965257) (lf 7583965257)) (node (lf 13724936103172250681428) (lf 7231970428395444469768) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 2885787659) (lf 1135014319756378152) (lf 7748542341442337062972) (lf 2885787659)) (node (lf 16308953267) (lf 954855485617012776) (lf 16308953267) (lf 16308953267)) (node (lf 16711950549) (lf 891794096455729172) (lf 16711950549) (lf 16711950549)) (node (lf 2072701) (lf 7748542315054057996300) (lf 2072701) (lf 2072701))) (node (node (lf 46731190542357) (lf 1080977171206242382) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581245) (lf 9150449851752004452406) (lf 1581245) (lf 1581245)) (node (lf 1892515) (lf 127550328922160) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 9002920916466635718676) (lf 3260675) (lf 3260675))) (node (node (lf 846763051944411276) (lf 1080966172666970136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729796874309) (lf 9298167925027583557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960523) (lf 1098993770618060882) (lf 7449960523) (lf 7449960523)) (node (lf 3342661) (lf 846767993437683750) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 107214061027352) (lf 107759387836464) (lf 1335443)) (node (lf 127554691580040) (lf 1116978477548503068) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020456222074355730) (lf 860290892048072712) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664461525) (lf 9002902895471056437256) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537246859) (lf 1080971124630487086) (lf 7674755369545411149892) (lf 10537246859)) (node (lf 30239992635415) (lf 9298122875837170237480) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331803290) (lf 97862910623780) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140754468896956) (lf 909808493555646484) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 3691192343) (lf 1080983770423492698) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 9298122883533751631926) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 945860937725395004) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 91266713174052) (lf 3424537) (lf 3424537))) (node (node (lf 1826971) (lf 1080977167783411736) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 1008923970718318664) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 666607514057605128) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 8560172046994641551398) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221568645) (lf 878301993364799516) (lf 1098992666072973360) (lf 13221568645)) (node (lf 1392780) (lf 9150593952646429409308) (lf 1392780) (lf 1392780)) (node (lf 7852433491) (lf 76972189581324) (lf 7852433491) (lf 7852433491)) (node (lf 16577650871) (lf 6936642381429482881036) (lf 16577650871) (lf 16577650871))) (node (node (lf 9597722761) (lf 981891933633462330) (lf 8560226107782356140102) (lf 9597722761)) (node (lf 2039977) (lf 7822284274044454305838) (lf 2039977) (lf 2039977)) (node (lf 8389402653) (lf 134153237332004) (lf 8389402653) (lf 8389402653)) (node (lf 2056431) (lf 765693307761541140) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 837755296490422296) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 9150539925943575281722) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1098986074036666436) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 936852081955274788) (lf 3162407) (lf 3162407))) (node (node (lf 15101075617) (lf 6420223628153316507676) (lf 15101075617) (lf 15101075617)) (node (lf 7315529797) (lf 8265123242996786741326) (lf 7315529797) (lf 7315529797)) (node (lf 62129722499121) (lf 801715503818375176) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539297) (lf 1044926380263669798) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355835527) (lf 878301994170105896) (lf 9002920932959310135346) (lf 13355835527)) (node (lf 1071961176664260750) (lf 7084387486198430908456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470204565) (lf 1044912086343999500) (lf 134704470204565) (lf 134704470204565)) (node (lf 2040053) (lf 7453250294686092181516) (lf 2040053) (lf 2040053))) (node (node (lf 3422773267) (lf 113262784528456) (lf 1044946171472969802) (lf 3422773267)) (node (lf 1548349) (lf 9298113871936450363438) (lf 1548349) (lf 1548349)) (node (lf 17248821457) (lf 882798991828877354) (lf 17248821457) (lf 17248821457)) (node (lf 8657969217) (lf 846758101054357524) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 819750793317302296) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 7822347334334842257472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807456308923179341512744) (lf 1098989372571549770) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 945866977925742628) (lf 3359035) (lf 3359035))) (node (node (lf 56628540203047) (lf 8264925057125391384604) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967751) (lf 8265123247394833252438) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679219) (lf 7453250292487068925960) (lf 7852679219) (lf 7852679219)) (node (lf 3539313) (lf 7674728333653995716650) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 1044932977064558640) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 7896071240443822080028) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353743) (lf 630578720997998600) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104933028083) (lf 846751503984590856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9597722763) (lf 878307492130979886) (lf 8560226102284798001212) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 1134999473396187176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644833494) (lf 936830092729516052) (lf 16644833494) (lf 16644833494)) (node (lf 70926889492541) (lf 7748569336651822268428) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10182981046450943836164) (lf 1135020368882270286) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548445) (lf 1080963973643829302) (lf 1548445) (lf 1548445)) (node (lf 1990851) (lf 134148203995184) (lf 1990851) (lf 1990851)) (node (lf 3490055) (lf 9002947938064399990804) (lf 3490055) (lf 3490055))) (node (node (lf 778273) (lf 981890277923356696) (lf 778273) (lf 778273)) (node (lf 12101532530700077023300) (lf 954876376337989704) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16846250187) (lf 1099005860212703327) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 945847186716229670) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 117658683621400) (lf 945864778902454320) (lf 872488965)) (node (lf 10994520702000933650442) (lf 9150512887853136592924) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361361107) (lf 909832137216704520) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513108) (lf 909801898767892488) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286285) (lf 1135014320159031342) (lf 8560226106682844512324) (lf 1286285)) (node (lf 12282388647) (lf 8855446054063609479208) (lf 12282388647) (lf 12282388647)) (node (lf 8389402715) (lf 108864469516324) (lf 8389402715) (lf 8389402715)) (node (lf 1007735) (lf 81371108507668) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 1080987068958376032) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601568) (lf 9150666024534118629430) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 891820484734795844) (lf 15638241477) (lf 15638241477)) (node (lf 3277083) (lf 97859890708516) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627507527822) (lf 1135023662652096536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 1117012562409111624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 6936642379230459625480) (lf 16040943823) (lf 16040943823)) (node (lf 3342675) (lf 8560181054193896308774) (lf 3342675) (lf 3342675)))) (node (node (node (lf 882786900221427845) (lf 107212853280796) (lf 127550597431344) (lf 882786900221427845)) (node (lf 26941189349415) (lf 9298275991627431346204) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 882810539720867852) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515496) (lf 8559955859918876213260) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14026907785) (lf 954868679756505152) (lf 945864780647383110) (lf 14026907785)) (node (lf 67623924949035) (lf 9298023799943902789678) (lf 67623924949035) (lf 67623924949035)) (node (lf 1024029) (lf 860290894061338662) (lf 1024029) (lf 1024029)) (node (lf 1958111) (lf 936830091722620948) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 954848888546885656) (lf 6107389979) (lf 6107389979)) (node (lf 4899512325) (lf 9150593969139103825978) (lf 4899512325) (lf 4899512325)) (node (lf 16577781959) (lf 945864779774967878) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 909834881834975268) (lf 3162411) (lf 3162411))) (node (node (lf 417827) (lf 756690504137375772) (lf 417827) (lf 417827)) (node (lf 7315529741) (lf 9150666037728258162766) (lf 7315529741) (lf 7315529741)) (node (lf 111225898279995991998988336) (lf 909801896485879816) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3342691) (lf 891806189405732906) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7305658333200028598407) (lf 107213658587176) (lf 9002947954557074407474) (lf 7305658333200028598407)) (node (lf 62126769446959) (lf 8855274917277769089064) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248672278) (lf 1098983321835044876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 936825693676109836) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 119859854393416) (lf 945870278205522000) (lf 10403094675)) (node (lf 68723839311901) (lf 9150593962542034059310) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 1098983323848310826) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 7748515297854340235284) (lf 17249050849) (lf 17249050849))) (node (node (lf 4093878293) (lf 1008901980485435416) (lf 4093878293) (lf 4093878293)) (node (lf 127008023109831) (lf 9298086860234290741312) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 945870277333106768) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 945870276460675108) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 7084369465202851627036) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 9298239994716249522262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 801715503818473480) (lf 16577896691) (lf 16577896691)) (node (lf 3309941) (lf 7453376411968333201450) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 936852081955274800) (lf 1335429)) (node (lf 57727649128485) (lf 9150449837458353291292) (lf 57727649128485) (lf 57727649128485)) (node (lf 131956429430990) (lf 105012487553032) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980549875) (lf 7748515291257270468616) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476787339) (lf 954858789453594670) (lf 1044938474891575356) (lf 11476787339)) (node (lf 12685041813) (lf 8043735271623384268840) (lf 12685041813) (lf 12685041813)) (node (lf 67626072694859) (lf 1044916484390510612) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419772) (lf 8560235083095773691916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14295408787) (lf 1135023667417153620) (lf 14295408787) (lf 14295408787)) (node (lf 532543) (lf 9298086854736732602422) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 891817741525762098) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 9003056024455457079316) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 1135012667535654936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6107553867) (lf 1080977167783411784) (lf 6107553867) (lf 6107553867)) (node (lf 13429788193594314408036) (lf 630578717038575624) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457353) (lf 7674647266661679644710) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 123158389325848) (lf 936859778536783920) (lf 1409392645)) (node (lf 12550791339) (lf 9150539909450900865052) (lf 12550791339) (lf 12550791339)) (node (lf 133605092909203) (lf 1044909887320743944) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 936823496532164616) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171595) (lf 927841589735833654) (lf 9002956971651933814852) (lf 1171595)) (node (lf 16577388711) (lf 9298239969427482083368) (lf 16577388711) (lf 16577388711)) (node (lf 1024091) (lf 114362027737124) (lf 1024091) (lf 1024091)) (node (lf 974943) (lf 7674593213570546450452) (lf 974943) (lf 974943))) (node (node (lf 14429905047) (lf 1135030264486920288) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151776) (lf 7822284280641524072506) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986815079) (lf 936856481008582724) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 111055640854564) (lf 3490079) (lf 3490079))) (node (node (lf 6509830173) (lf 1080983764853276696) (lf 6509830173) (lf 6509830173)) (node (lf 5436432397) (lf 1135030259721961544) (lf 5436432397) (lf 5436432397)) (node (lf 16040714415) (lf 7674512142180183867400) (lf 16040714415) (lf 16040714415)) (node (lf 3490135) (lf 909818391442309158) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617434119) (lf 1008895937198424092) (lf 7748515314347014651954) (lf 2617434119)) (node (lf 61026049810471) (lf 8264925063722461151272) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 891789698409218060) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693423836756623464) (lf 76969035464716) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 936836692953890952) (lf 1008913531800387648) (lf 1098987168515063878) (lf 936836692953890952)) (node (lf 138001394393259) (lf 1116988373153153070) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 936839988334166054) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 7674647256766074994708) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 1116978477548142616) (lf 12550643867) (lf 12550643867)) (node (lf 116561454579844) (lf 9298276008120105762874) (lf 116561454579844) (lf 116561454579844)) (node (lf 1908841) (lf 1098987168514957382) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 107759387836452) (lf 3211569) (lf 3211569))) (node (node (lf 1315073083908046852) (lf 8264898035527627112476) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 892941) (lf 8855401042256591503444) (lf 892941) (lf 892941)) (node (lf 141303419314385) (lf 1098953083654012936) (lf 141303419314385) (lf 141303419314385)) (node (lf 3244397) (lf 1044928579018031146) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40134926082057) (lf 963877533915988008) (lf 1098976173398786098) (lf 40134926082057)) (node (lf 1369155863667154984) (lf 7600923341861002149928) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14430134423) (lf 860278798225293332) (lf 14430134423) (lf 14430134423)) (node (lf 16980599019) (lf 9002812825677532119052) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 131954482479176) (lf 1098992666073202768) (lf 14161207443)) (node (lf 1423205656265465884) (lf 9298276001523035996206) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1892581) (lf 107758515421232) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 7674737328758622568468) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914386186381) (lf 864791188308672536) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035941177349128326) (lf 9298113881832055013440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9150666052579048063144) (lf 114356457824336) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473729) (lf 115455969345572) (lf 3473729) (lf 3473729))) (node (node (lf 127004935774343) (lf 8264961085922410414108) (lf 127004935774343) (lf 127004935774343)) (node (lf 1712209) (lf 9150666044325327929434) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 909801896485978120) (lf 16577880243) (lf 16577880243)) (node (lf 3408249) (lf 7748542331546732412970) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335431) (lf 107212852920344) (lf 909834881834975280) (lf 1335431)) (node (lf 11342766217) (lf 963856087936204828) (lf 11342766217) (lf 11342766217)) (node (lf 102158438020456222141603906) (lf 860280996443275272) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980582645) (lf 7453376393276635529224) (lf 16980582645) (lf 16980582645))) (node (node (lf 7453250302387237781643) (lf 981891932828155950) (lf 7748524331441874059332) (lf 7453250302387237781643)) (node (lf 2007229) (lf 9298113868637915480104) (lf 2007229) (lf 2007229)) (node (lf 138003407790235) (lf 105014500835364) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975676) (lf 1098955282677858316) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14295408773) (lf 1080981571400237142) (lf 14295408773) (lf 14295408773)) (node (lf 1581247) (lf 9298113876334496874550) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 1044940128856637490) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 882796790993436708) (lf 3293461) (lf 3293461))) (node (node (lf 1564833) (lf 123151745351704) (lf 1564833) (lf 1564833)) (node (lf 6107521035) (lf 1008922871206674504) (lf 6107521035) (lf 6107521035)) (node (lf 7449960527) (lf 7674476113383164837896) (lf 7449960527) (lf 7449960527)) (node (lf 3457359) (lf 7305793449980110340134) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 756694358065217564) (lf 1098989367538040880) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 8265123215508996046876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206032956583854226) (lf 1098953083654496264) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 1044909887589253128) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 1008906383028650038) (lf 7674755370644922777670) (lf 11745222795)) (node (lf 2039991) (lf 8264961095818015064110) (lf 2039991) (lf 2039991)) (node (lf 8389402709) (lf 127556167467044) (lf 8389402709) (lf 8389402709)) (node (lf 2105583) (lf 765693303735009300) (lf 2105583) (lf 2105583))) (node (node (lf 1261025489527685140) (lf 1135043458626453624) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 614467) (lf 1008908577555415098) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1044942872669577284) (lf 7986798631) (lf 7986798631)) (node (lf 3227941) (lf 134148203610148) (lf 3227941) (lf 3227941))) (node (node (lf 1319069) (lf 1135030259721961496) (lf 1319069) (lf 1319069)) (node (lf 893003) (lf 8265096221399022469198) (lf 893003) (lf 893003)) (node (lf 62129856913457) (lf 9002677715489687502856) (lf 62129856913457) (lf 62129856913457)) (node (lf 3440993) (lf 936839989206581286) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10134560903) (lf 1116999920441557020) (lf 891810590002561074) (lf 10134560903)) (node (lf 131403384971431) (lf 819747495990444072) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 936825694683004940) (lf 134704470319301) (lf 134704470319301)) (node (lf 2040055) (lf 1044912086343516172) (lf 2040055) (lf 2040055))) (node (node (lf 114359947853960) (lf 1116999922857476160) (lf 9002947967751213940810) (lf 114359947853960)) (node (lf 9224227824150620029098) (lf 9150512897748741242926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 1098983323579875366) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 7305757411287486660628) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 1008898681950502936) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 1008911876090298432) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 945866978798223434) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 1044943972181000228) (lf 3359031) (lf 3359031))) (node (node (lf 1315106069256880132) (lf 6715398554930970476572) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929432590) (lf 9298167936022699835476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663492304) (lf 8560036922513145774088) (lf 140753663492304) (lf 140753663492304)) (node (lf 3441009) (lf 7674647268860702900266) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11342520455) (lf 1080956280485314600) (lf 8560172059089269456956) (lf 11342520455)) (node (lf 11289920813158002606098) (lf 8855301938875533361192) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798001593970114710) (lf 801722103908155412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 7453376395475658784780) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 963883583041880142) (lf 1099005860212736104) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 864791188845625398) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 114355585286192) (lf 1876131) (lf 1876131)) (node (lf 9482761497348356702400) (lf 7674755343157132083220) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6936696433977169445004) (lf 1080963973643681816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 40136939708425) (lf 8265123235300205346880) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621449384) (lf 1044950575089516626) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178821) (lf 134148204101668) (lf 3178821) (lf 3178821))) (node (node (lf 8486322024707362447522) (lf 837755297430192156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750412361) (lf 9298276029010826690656) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 1098953083654111240) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506553) (lf 7748569353144496685098) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p27738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x204c35c47cf902e1ae23e6c80f0d711f2e40a86b88f93204435c473990161ae227ac7cb09e91cde3e484f48e6b1f3c27a472f8f9a13d20cbc737032d1c3e39c81968e1b1cd40cb41518e5e054202dc70f00b5003e386800e8e171c2c00747078e0e003a380c701001d0b4618c82d085a70c64169446f89ae11ba236c4d708d911c626b847087b713641ed43df89b20f7a212c34108490b7e19082de86b70d0c1ad512389ba448a8dfc1d1237d0d761a1835ca387074c8e151bb864246ea8bfc55322fd4576374915ca2fb0d1c8be51818bfa46028b5c34722d5077e29281dea2e70d1c8b9516989ba45a2894c325225147be0259118a23b14bc88e475d809a1d72132c32504c90fd627083f4a3db0d1c1ae44a189ba12821abc34306ad0d561a18354875f0d1c1d743a9868e0ea21d3c347074d0fbe27083ee87db13841f643f389c20fca15cc323057110e61a4843885cb0c84172420383a2080a0ffc1d103fd08160e8820488830d24220443b869210ea0fec1d103f90de61a2837888ff137c23f428f83aa0a3a11fc1d3047d0dde1a2837686e70d141b94375868a0dd21d5c34707550eb61a383ac887f0d2421f44a989ba12a2252c4dd0949128e26e84a2894f137425344eb89b613aa8e0c513238147ae025911e88cf0134233518981c609fc8c4810ea3d303740328200a3cf04fc8f2c7bf0e4f1fec39351e38176098a8f0c03f06a11d363fd874ca3bf1d8c3dbc7c50f6d1d863fd8760a3bb16b42ec51c58c120d443c287ee9d733ae48e251db8e3e1fba130c6d304c206ba8ecc0c1017e00aa1a8c33b06a13e9633c86a09d73476475c84571f494766227844b1d69475e19280bb2251475622b844f2169474e0b091d1816e06ba16fc67b05bd46e68dc8f5308923a92272c4d309c90d6e023835aa39f15242bd51cd8b52169c28a51cb8f7e1fe63fd87f8a39302bc0c348cb9196217a8e3c6ed0d3d471675e8fc5089a3eaa465c8df05d2232a8e1c3470b2614528e0c5050042080a170c32105c146fe0308202a37b15442a686d284ff073c13f443d869203cc21e51bb8cf60b828dcc453088a3aaa8dbc34908791c563dd8714a36b011404151b3868a151c1bb51b183a215240ff42e386420b8a8d7c3210cf60b8a8d6c1bf015e036a134c32504d146ae28e8568a35309948d3c5b50b6214528d1c1cd010e08d28d0d1a123460ee473e51a5871614741a851a3877e468674583d11cf11e163dd8784a33f039401e844f226e44c4086471f8f761c7a390c76f0e41467628085030d09466e27c84fb0d09444e2a99112a3331bc435151978dfa071c19b51958de20cda8c9c6dd065d46460e18336a31f1484019913aa31b14942c281cd010e077c119918b8e9e1cea8c4c0df0e35461e33a86eb0da545de0e29176a30b0234119475b847208ec1d640df90061d6a06cc0df033a036206bc0bd01ad460e8c185290a4a42f28c1cf570a423d628c0c0fd08810aae18d82aa8f031c4c3c0515d862e45728bfc2af222545f604a83a8a2f7137c88b802b02a606ba3a8c7710e6320343a8467790121cc233ac6770cea14528bcc1c322ef02ec06e51759e723e341058df8840307441005173812a0eaa889c1d1222545be82283bb206d3a4e74990b122de429a749d173077a0eec7495173a1ba0f547424e299c2a38dc1dd8e288aef14b43328576a2e319e4351516f87860eec73d516d8b3a09b42e843f189c203141f8516b812a0eb28b4c67d085e12928b3c3130d4945968b290b107a63a4a8b2c3d107ae39ea3e1c7c50f85458e18d915ca2c3070c06e515f86161a7a8aec1bd0665064e18d81e30b3a096c0c982aca2b70124890802a831318743504187830e06640c4515988ae038c08741dd8a3e07728abc0990a0e1414280823f02b600aa8aac20b22a7076c8a8c07b229f1cf4389c8050e2545362d685dca297072439d81dca2931bb434e51478f622034391514589fa13e41d651438e061dfa8a0c21703b544fe27e84f706ed44f634884550c15077e0e4803903bd44ee0e481de8faf1fcc3eb47098d26182a1acc7090fda182a012c02500260d6289cc44f01ca043a89bc52903bd44d61a085e501ca1092899c10f22631d0438ec7db0e3944be09486370286195c896c72b0f8a1ffa895c5ab0bb944a62d68268a24f0c6c0938639055a195c892c75f101a1fd2891c6790949177e1a391228bb7176c35f85dea247164c04e83aaa24303bc07681ae87e316dc1f84267864a099a353c4e10b6e0fd2352c6a50d761a9a3c8c4e107e11e263dd87908e071c0c3c444678686119a3a7c8030e9d000e00380030b0a08ca3d5c7090f551f4e29c83688e0b1c143e9478b8e0a1e2a3aec34308ca0d5a3a4c749100a1d72233c53108cd447e1a1852f06b1119e233835a84c70c94131511d88ca446e1a1835a9cb339642978e5e8e8f200c3a3511986860d6288bc131026a00aa097c133025e00aa19bc31f066d445633c81590949444e036820286630c5c198511180fe0204015510f83a20084282820483b707240ed510d8d861aec0ab82e0a217442c2e385c12031442e80d85c9212d442688490110b9241ca884c5c70b82403a883c40708120ff45ca510580ca01a40d7435d80960d72881d103220a00bc0198e44a20b440c6d380391b29440e0188037007a365a880c1bd065d) (q (ReplayFast.packedGroup 6 0x1d6c93980f70aba43e484b8f1521ce12540b78a3e93ef465494c82c302ce02bc91a8241232e070c19b86d5257602ec92182bb058a4ad40f0901b15f227dc17689bf254a2ffa57ccaf9169d27de4fb8953254e291a80dcf4b1c1e085480d52bb95664ade26789d6a54b157495252898e8a1cd237bd03106fe409235cc2790c020a8a0b3c6b902ce1bdc8ca928e929b074c05d80cf00c24a0490f85df01ee057425446b98576070c16286f7256a02ec94c92430586465495b92890d7202bc4ac46b98daa444c0578957128a0c6c31c89550b2a255c2ae84d3246a251c204866f0d72166c4a69281019e15f495c46b98b961f8435c52b9a09e38fc10a8f7aa56f1bdc94c82c3015e250237bc4c30ded4ad61839252a5631efc3e087f90fc2195c35a85ca8def4a6495880af0ded1d9627292ad0eca1f1a958c1c30daa4a2237bc1c30176490c0f082bb0ded490e13491798d7e4a225e9c28905c11bde16180bb03860c1c19b86bf04d24ad48bc807122264a0437b9243232a2f4c95883fb08122f425e9cb3318022f4c09383fd24554ad60e18307066e1bdc8ca83f72562131452752b388b611fa958c1bb09ca1efc3b092ad098a27f28adc09303a6456a957c6390ca14a968938b2c967f2ff44df8b2d254a2eda57ccb3f169a26149528af8a55b049c31c82aca5570524176866f24f94aa62b09126a54f157489352a58ab6449a951c55b1571464e2ae9192a54304dc23f44af895e256294fc1bb02854a7631b8652a537049c9425299860e092a07bc0fb01ee06ba537ca6f156e48cc4ec52978852123a94ac4c3098a12b45215293808e020a948c14905a54a3e26184c512b14a361fa8416a517130c26284bd14714a261838336a50f004c00d8082a50b1b84915c1bb245549ce9398bfea32b0c248ca52838d7617722bfc57f17f54a062db80c507e549fe16987690ee549f63b382d28aff0fec5e7457d8afa13dc2bf527b818207e4134527980a607b293bc6c7094948b62db922ca4eb130c939c4cf148d49c63b287cea4df1104234526da3b209a2935c349068e128a916c0c504d11c9639281708f3b48b43ce52698e1e1e8a933c15d035d499637e84eaa4c71aec35f9261894e497e0d18790902b014c29d8814a4bb08e4133525b8346129a91ac2fb246945660629158a4b3011402e802aa4af068c06e5255808e0d5a91bc7270eea0cca8b7d16f204148969128350a40b1bbc9025235a46e08dc19b8199033a48d2929c6fb232145ee055917aa463040409f4155829248c20a9c15302aa00aa918c2ed246149460938142a32b070c8ca51e589ca47940a2524f8d7a1b14351524d8dde19ec351524b9cd60ee47365249877a409a923c63f0da549161cb85a507b917de2fb86d2a4871bec19b52418ad248fe382873ca47b0f4c1e0901ea4771c0491cc73b227548de11b86bb0d7e0b8c0d19212a46b484c36382e2a4670524918c66f05a548be3ed8772a45b1ecc238522b89ca47940a1522980960d5a908c6e72421489e03881e1044d48963a28786a447020405680d8a33f0cbc8cf8142a44302d41ef521f815a02a4015521d825a11c290dc0b901b9486626c80b50e19485e2ce826f2421485605d9213846e099a908d1ff234a173a339c14f0ce60b4a907c23f048d483605d91aca417018410052098a920802903c129028548160e084eaa4070564253520188521282355c55306f1174e0b18683094d17362e986ab0b9947fe0da91faa3ef47dc8fec7790f8613928fdc6e7066147e605d8266a3ef1ba419851f58176458a8f9c52d0af547c63f085d0a3a70f1c73551c58cf2129a8d4c59b06c20f7a8d2c77b0fcd1c9633b87248fcb1f94272519f8e561de28c9c59b0ba11f963e187e4a30b02ec11b91638b5a099a8acc5b704cd45562408378a283169412d513d8a9246fa89bc0a1048d440629783548f071eac3c1481784263cea02ec05d00be06ba40ac70b0e5d204e0cb87ca902316ac1f9480f8a4e4712130c32504c1203619291a8832709b40c9480b80664552404c5212279201e2948708900b13748e94803806a46923fdc31723251fce0e4919e8fc716248c2475b868e1d6a3e9c33d0fa51f1601e913683bb07240ee47bb8dd2458a01fc03f22b1062637581888f43147c8a0427d839e09f20ebc1c903ad0cce18b8332846307341184235839a08d2119c1cd04650e8619f83a086cb0cf41b2436b867a0daa156c31b055907b60e581ec83d3072c0f441eb839607aa12dc31d04b5096618e825883b307240ec422f839a08ba140c1cf05011df618b9100865f0c5c197432d862e0cb2211c34108450d9e19e836686d30cf41b4436d867a0db220fc341083d109e1a0842688430d0421043dd89b20f72387c77d0e1d1dee3be877a8ecb1df43b2472d8efa1cb20cbc7c5032d016e3e2805a8e671f14399476f8f8a1e82395c7c50e55003e3b7800e8e8b1dbc3a247178ede1c5a385c7bb0e151c663dd87188f5b1eec3d647e18fc61f823cfc7e30f3d1e5e3f187968f671fec3d947958ff61e523edc809100d1da640487688e73203439c470d901a1c323d8c80d0f611e6e406879a8ecf20343b3475f901a1d7a0a8c7db02a11fb63ed87ec8edb1f6c3b647a58fe61e923ccc7f30f311d663f987588eaf20143ab473790061cda380c8030e011e9e40187a68d73) (ReplayFast.packedGroup 6 0x1c2c29d820d25ba077439d87430e3e1e1461e845710060d441c3837d073a303461880cf1ad930363d380e50bca44e425c8424873b1e9c38581cb18c2303462e8c5501ca1794031873708461094235839d06ea0f8462c4c3d987a0a546374c3d80821c2c10681dd0e861e14229833b10060d441c38295187a033c6bd53038e1608340ec87410fda35049819307852a351a982c24f19e94c0e96e8d390bca0a441498d251906113c40345678a7217041c08566a60317242b34c499892352c62c52ff8b86159297ec5390acd4be62f991b6a5e3118c88d4c1b81ca1e3e89c860b09761092385cc1b0f1e1c2a974c509047d46c62928d4083070c3c0c14ca581c6039465292dd197530a6267860a8f0300d41a8878100f51e3e1918325044246c21acc3590f1d1c2e3858c2925d2147c28e8caaa5d334f42958cbe98531c2c6148c1aa35711fc2474d898faa1d140ec4d2d81d61c02078c321064603c41474cd1a25a04fa61cc46b091930a66688c391a5a34f46558d410a7246ac6148385043200cc97c81da9aa748fc2b24c399aa633449788d8907a2330c97491ab18714ba6020837d04324ba42288350a57b4af41d552fba44a076a97cc73d0e0a159c2e18cf4a5ef1e141a852f5847e0912979cd4b0489354e6a98d891a794bbe049823ea57b0f641b44d8987a236226a9d2ef25da354c61491ab843e4af26a9ccd106460c9402083d1187236446a992bd00c20df4103820509ee140c0ee87430e7a1e1438283512356110c325862f0d921b0c18886a2a5df4bbc10c92eca5df33449778d2d25e30f446a952ef9b0e4bb665583d119854bae019915103b94ba60198c349b0f00cc0ee838500aa45426a5c321064a33be2c9809d047d32562e18566986b1e1c616c74503b9307e3db87ca8fe700cc0ee470b9836334438585170a5e14c4192832309ee07fc103820500c20c8427c801b047e13ec00e828f183e014400883570fe630b46a98cd9075a0efc6a547f3997e363468f845908ca35fc3f98c94985b0c84192823f186a32846778ced08ca00cc6168c7903ba4b044044c358a720cf40e68d87198e330c61684650b0a1cdc61a8c729b0f07341c28539067a00cc9748d231b2211642c28d8703b617b494452e9839a14e419e8c2d03ba1cec38187370fa616242c283d90756358261ac7e9101130b62f385e508b2347260fcc3d187230b461a8c17183e308c2c2833d0a7207242f387370e760762973c5850e6d4b9628083aa8e17306c1aa870b22314b7e3d5878ea483147c92081dca263136405a819698cb038c898470b99a20c8419183250022004c00a802d009a011c02581fd040a081c28085030a920a3c3858c64a5a7076c962c7430e3e4b4a385c32106460a3c192823f19b20eb41e0870a99b71cec3a187010e3e028c0874c6586420c9411f8c6518aa30346228cdb070a01541d581dd07b2337e39d87030fa533763d68742985f17b439b470b9912352c6748c2f1966346419e81cd010e0154071870b2549336e6328c4118aa313462c8c0d188a312419e81cf01c6015404681dd0e171c2c3a1445f8d92069422f84a499b31b240d28cd588b21292668c323064a31de2a9806d0409306e66e8cd118361d7463b4ccf88e60de2666c61f0921327e1f085de86cb14e41b24c1b999a110c6678cdf08ae113c6688cd9193e1cec38192df19b64b1427d835724aa005460d8cd5236d4b166668ccf258a337a971c47325c3018c1bc4ccf999a110c2298cd1199714c41aa4c9f993e00f489d85170a56334495f8cca999b327c0e48ccf19be1f146678ccd19bd333e9708c9f007a4b8c66587430e3e043c0b78cce9997306c64f8ccb2549333e14f8ccea5c74b1c6688cdd87a2337296bc5f30c5d33363a087ed199a202466e4ccd8bce4b5c66652e181ca038c66c92dd19994b7e2218457220233423f9c5e7007a44ec39d80df01c609fc3a087ed089e1fcc30586090dae449a96ec321064617f607e85fd051d4b6e29792bea5b314bc1ae52d786420c8c2f085e5051e03f466c511d809a447296ac41301b9477e8ef894ca5a705b40875131821a44c40ee4cd588d611cc66a92d1870a14e402a836aa59f00f4086913103b546ae1be853923554b3623992cb8a8e0de2964c5ed01d6108a963c53108c60d6a962c44308ae0d5466852c3a2761824960c7ed0e814afe02391189997085466552bd86460c9403081fc9023104c40852bb863219bc39c52a78ebe1dc221bc50306ee10da2fdc1d303a2099221bc43708fd17de2fd85f6a4bb00ac8ec925ca54b00f40eb52658a6247ba921c6f9038a1054275523584ce09a411d81f30a2948ce35e86cb0bb1470631b812908e1453e8a781daa35f058c34184a4a2f302dc05c802aa037052433782d095f30c0c8d741c7838e49924fbc6450571253631d812d0559059e0e180bb02ce45e4133475b825218dc237416783860b1494c9195017608a4161924303c24ad40b3875b015e090491a9197066e1b5415d894d17f62ff45228b4d137627dc595494d929a16545ff494d8b2a25324fbc2ed24664ab43b5c7610ed525364df92a515651d6e3ad8167256a4a648ca80af0482465c52284cf17f91d6e0b381c3058a02ec94c92430586074c8ca831f015e09048cb83370d761b0415d91c122264aec4fb8061237e253490f915b0a92))) (q (q (ReplayFast.packedGroup 6 0x13dc1eb8e591b420c5400785e9084a124c1d6839f1d1117a60e4853f8f5e13b63a287c4862b039402a8e8106f211ac21187af0e421d14086807303b5003e0e485e501ca0d04380800f0fd21ebc18a439d8bca03940e487c50e761d043d387ed062b108c304846b0c96123214bcf151e2e3ab472785e503be1d043f68cbe84fb18a434f42358c8e4a82117c4f909ee0f841bb81e780360eaa0f2c0eb05020a5c89d40e783d609d43ac874a811708240ed403fa5da03c40458235007e0a8c117852b0082110c0f38c8101ce038c39d87430f4e1c7c087844308b6079469341e7808214ac89d87430e3e08bc0f3844301c630f2117c52b008231f4688913b0e861c7c0b78443021e039422d8d1c83cb12e40b4403fa5da08d4045844301e200fc626822f188100fe9768235011603c4120852b00820cec221870b03960c5414f803f18fa301463c8c99193a16142f3913b03ca1cec3a087370fda14fc29e860b0c121a24346873904af1fd432b403f853e110c12b8c130a56010401f913a84af0f44690423581164bb40788c83046a095c6a0827d007a03c4689913b0e821fb4178c5e71011095e294827c846b320c01e8235236244ea11acd251a26320c071803d08863152045c08b046a095c64142a78a52179c0ed827f052f037c39d41e9852e1cec0ed84ef09da09fc3a481e8852f1d1c06f829684af095c22a827d853e351a12bcc4f04ae0c9414f8d47062235043488ae684af090467293050e1508d604592ed01e208d462080f1189a114c117c29f045e31ba12ac70d0ee108d611a845303cd08d611a824107a233b211ac52b00821c2c11a82551a3e095c611820b03b61d0c97b870b053e095468f82571846082c63e8d230a560104192837f1a2e33c41278a55058e1e3c24684731a39095e678870b064a0824127822514a90956295804106761c2c10681db0e861e141a88803070e308c0678d1a846b079c117829f0a560104385832522761cfc3ac8d911a1a0c44104824f15ce165413a422f8a561c2c0e587c5007f179c3a187410e3e1fb4614803e83cf0f4464c41e58a5630320b4c0eb02d1065e2958041227505a62f684248117022c69283d11a55054689887ca81cf1c2c0ed820919e5022e97680f101ce313c6268c41008214ac89d873b0e861d0439f871f0fae31a406f874f1806022c1dd8c4882130eec63440858e16072c190832503ce079439a87010b02021411f40e7a5da03c40a88c83007a344c604870b054608bc6a0852522761cec3a187410e7e1cf43a780df0e3e1f5c382808b19ca30d427c850919ea18bc104864b0cca34f429d92fe81171db4071870b062a0b342c28169050209f411882350d1e1a2c2f482a7049e095c12a808b0f9604240cb81b301cd08be64186870c52187c6a0803d1812149489d873b0e821cfc3a780df0eda1f5c0b48ce5186a16042808cf50b2e170c2dd85751a7905a6071870b062a0b342c28231046a0a0417982f504fa165c12b8255011617a42f586e702d20a9c409415182a208bc1148244845f338c6a58d19077634820a8c0410a5644ec39d80df0e9e0e742298c31059a0544118822f09e6003414041518fb21c2a073c2cd0eda0bc40dc86dd06661de43b881970e72039c045866d02a10426190831f02120bbc4c1439d8a5601041ce913b01c631521cec70b06420c941ce8c79059a2b0c3ecc24f18f51eb63bd88008c0b03cc0904299892a109214bc1e909e209fa078c29901e20a5466340f1853232ac0788ca11a961eb2078c29919860a6496e8cbb0bca31746228cab052e03c4639832106460a3c070801d0c0a20223d6ccb30776330a302c44b0bca0cec38581cb0fd21fb43a787a70846109423584930c0a45ac6598ceb0fc5181638581cb0b02140427a83790a8232ba14bccc30a1230d465092dd1976112c2f2870b0b0a18140068ca518e60a5c65486930c161fa43a78ceb046518162848c351942161427d850325ba32ec22585e50fb231cc14b8ca90d261eb430247d98a124b7465d844b0bca1f643f78cbf8d22182a3ecc5e51ab9181619d870b03961f643f7872f0b2e181429d85bb0c9615d465f4d5d889a1eb63d6842509260eec8b58cb299d7093c6514c898e8e07aa62ec2991956148c6614299853214ac8d84c558e861c7c61ec16f021d30c663c839d9a9632241dd8c9885330a64149839d18aa010496e870b18ba35fc6b3845703b61cec3a087470fda1e3c6188053187a0a446c18d27100e0eec2788d5d03d6352c1278cea9acf0a546c883bb1ace0a449794d7f98ba010496e82951a7235fc6c6878f8f1e076a69cc22506460c7c648c66b0591317696e8c91052a32742f2844b008232640ed87410fda201c1488c8098ab1c2c1048c7b0e16082462a82951a193156385820900824b7489d8c3d8f1e340214cc293189e0a64641478f8bca113c07287098e761d0c3a087a70e3e1fb43c74299807a4b7469c870b19ea08240ed87410fda0a6467282411a4a3504983844f0bca1c2214cc70b19ea082401e92dd1a72076c3a087ed0e861c7c39d87a701ca08a414c844f0bca1e3a14ccd470532091261ac321064a4bba609c3d11b210e76149930325ba0e746488c41088a3036020833b0e1608346068c13186a200a606c0410e1608340ee87430f0a0d441c380cf19190e7698180410676) (ReplayFast.packedGroup 6 0xe0470c4d1d9a3e33d468e8d189a3f33b47084d1d99ea0e3484e4d1b857e0b1c0ff4d1999e642ba67ac38919e9345e1be83871eb9344e689837d06f643d2689d0d5070e432a0f5c53b03d534468518691214933d61c5837f218d33ce1c68383214133b66768e3506fa3882676c38706f6388a675c38b06fe3eba672d14f00f1338e385820b0412308266dc4e1017a06ba663c1b9027d20c622d92a0905f20bc418851499870f441df907a997f16bc28a4cbb8d7e1b1c34e4cb389ba499a3d5c03d0f5532be2f3827e99570df48f0429981ca0a62654c03d2266076a3eacc2d0fa932963d887f4994307243e2918b0fc52be611b8af8993314c41ae4c95a3be11b2641c44f0c11320655783ff152531f60b786950f5531e696081da8e231d1c3884c7380824bea62ec1cd049e1f8a38bc7170f25315628f82172601313e02592f0989b073428c92e697f312b45fc4c49849e039a405c053101530f601c87a0987314ec029821303d530d61a0844b10050f7693483dc98630cfc40380eb0e0d30a6022821f184701840414807892a05a23d5c5e5100e44e2383c7ab0e0d304e8e586569823179c3054c0d89be13843474c0588b20d6a220c50908812bae1378aea98072ddc5f1826f15cd26e620489a6936b1fe432b4951a45e1a5a403d1db0c150b461688807136a131c4dc4807896212ec4df46ab8d5611a23e6d1ef01a91da619991f10eed1d261ba8373002213dc88c443b81e610ea355c34923011a3e03183748c6b11c41c286568bd71a0c0b182e28b470bbc176898289db48f492544af8bd619bc140436380da1aaa18ac30123750b464a884af12a503a610d8c948147003c18a80a301d2011c0268da701ca1794221802d00260f046e783ad09261a3c21240e9805a0c5407481c90f8a1d243a141df80b207aa074c0e9062a14a405185e5001e110c023804d005a004c89d873b0f4e109424983ad092a36d2074c315001e110c2f28529005a013402380e522761d043f6860b0d2236f2051c315001e011c02680e9014603941e08db48147003c18a80e90bca110c023804d005a00440518da71b6a07242948089247214042c083410f4e1cdc380842308d60d8c60140a3862a003c02380a305a2077c27681df0a52011c05182d10b021794221802d06821ebc39a84230b460d8c66d87c48b470044280846b06f203a402383c11c3d077e02380e903bd0b460e48dd4814703a402380a30392077a051c5210b0217941a082d101461cda168c0e9008e1cec3e281df8782373a051c02d01d214042f28443008e00441a087a7084611ac1bc80a30e020d8c6028e1e814702246e780a303bd03a60238c0d182609e4016804d008e110c2c985810bca0d040e48529184644ec07280e90e761d0460a8c111b7a36a43a787370fda201c8c691a30c1618242d1866f0dae18d43e6876905a1304e023804d1826308c07580e51b59308e2218529002200b402385e50b2644ec0e4858106821cec39b87a70a02108c235837907ae37b4712808706c61c02609c047181b0f5c6ea4315808e00b40268dbf01ca375c0078443062a390a0efd13303bd301622785e501ca05b424a9139084a1c6e3d3871a98070de46d94a87a5be107a007c00f06a9204e33c84a08fe7140410045678b260eb21cec5190ace48fc0ed400f8096011c026802d002600441a5853106a614bc007844907391f6616384908d17170c13a824d0ad3091c12582fd047d0e761ce84471e2d0e761ce84471b7d0e7627c851709ee0e742b4868b088e3ac478382190756076c1ec873b0e060da477e83e1079e3c3a3c7c4910c7a1222345cf191d5e3c142f28219073e0eb41d5873b0e86124c1ec87030f4e1c541b48efb06f20f842358f0d084e0e34005807a8ad30f0c2238f18873f08643f9439d888e394a007c4f90a2e13dc016801300220d04007839d073e15a47288e451ca607242f2868b0e761c0c3d3878f1c96160c39b85391c920de42358495083d1e3e1d683ab09260f6420f836908d60de4724468b843207722b4c4f90a2e13dc1a083d71e323abc2f281c9043215a477d914b0a721c0c39b836907320f641d58f048ad308642f2837908d607741e0873b1e0a1e9c1d68493083d0e7e27c8dbd1b4e36fc6ca85e503be1cec3a087a70fda201c6d782911b5a05a424983ad078636d21cec4f90a2e00b4009801101ca0e7c2f28569073a37546cb868b0f4e1fa46ea874b8bca2022345c42509260eb41e18dce8ad313e428b84f70ad2145c34543698a720e1402a83688d1717943a487ef0d151d2638f868c8d171824325868b0d1f1ebc390868d82da44e2345c5e501ca30e42114689855e080a336c53b24f115a62b4821b0432395a2b4c5e501ca19b41c2856908461094235849306f20eb424a8e7e8cdb17940728a87058e123423584230ad31ebc3d387450fd2077430586911cc10e7e072851709ee00b4008839f1cc6369410c853f1cee17b40ed873b0e7a1e9c382842308d60de42468e830c9614e41c285688a7f0a44125439f8a2e0f5c7bf8e430432039401692d2852f16545d0400f8a2e0a5c00790ff1efa3a74072802d062b4b140ef400f89f2145c27b802d0026004418a8f7b1c7e3a6c0e4853f0bca039401680130022108c212846b09260de41d690d321ce0154044800e862b179407284f90a2e)) (q (ReplayFast.packedGroup 6 0x2c8e02f813895f71b5c58a8afb1646136418c8c1ea763132c58d4b17964e095c58b46a98d5211fa3b2c0830086036a388c1bb26d61efc3fc86e1024e1d94388929aa75f0a2c2ff4c13a6d618dc60953ad83aa0ae26eecddd042a3c8a9d5c01f06ed42ce05a83ff07bd344e68990b2a72f06d417787fb0f5a4e5a60fd3630c6e19bc60f53a98a0614242dc4635825218dc0dc86e305de1fec8cf87750f661fe431a53a78ef205246ca53a5a5761dc29d1c1a901b94e860d480daa73f142c2dc539d82ae0bfc14182e0a397472c32a539b8a8615d265fc5b3197d4e6614582e0a72f1b5c3018652a25b44b4663425784ae4d8a9cac6c70d9610ac30c85fea727156c8c0442f885e12829c8c04902414e3e1a4834508fd1c463889180a71b010c041538b9ebe0dfc7aa42578c6e1ec412b46a98856124232cc1d303a2478a32ac6590d5219529c2c6370cad430e9c28ace9c3f387c861838b21354e2620283fb17354e1e05a83df825a0f7a9c2cacd0c062b1a9c1c3fb080a266269ec4b7099e2dfc5098d3d091d4e061fd840516b149a631c926923010f7e1b0863b07bd4dce247937309214dfe6758fa69bbf085c1048ddea6fb04a49bdc6db24554de6038922aa6ef0394654524ba4963964113537588b211fa689cd1321760e0485253718d96492c102806908fd4db69b69370a6e710a411a53719ee208247de51e9a41647a29b7c7570e794db610b82111e453c9610d820f042a3c92922cced248a089a9b5c6e109c94da609b82b8a6cf085c6cb47118e22477a9b2c05525a21c5e38b807aa263156c89852718b961f7c32c51e586f63d5258ec9fb09962c728a3c31b0c7649c44a6479d85060a8a1efc79d07bd432e0ad91e505c13636093933a8f73345c7b847b5837e336a3cfd14702851cb620181bb219511c609383610c7611c43da87b90f3e1cb46c6818d02853fc67f8837d1fcd42ce68990b29a2f345c7a8536382524d5a9b0c28306294d7e7aa82151c3138d671a821b042e37429aec12705554d6e13c82aaa6b3129c250815d236d38d67b882151c694d5e1b0863708e14d560dd8764a6a71b94272472583661c9409f51158dbe44529a8c36119294d3e20491b0a24f156c893534d882e33b29a5c38b070a3d329a4cdd11ea20e2c7b8531ba63638da9a3d12102714d165c2913116054d0e5af934188022da2865c6e52196139299fc62d0a654cf636e919ea6771ba4915533981f206ba99bd12d02854cd6372840b24554cce97983eea66309d43ab873d03b14a5e94b84909bcb37943f18e1ea65f117423f532d8a820db2995ce43194236f2994c143225a194a993c7d10e8e077a992c041007239f2991c24f1f7d4c8622c8356a24f1b7c893531f8082076a644cc890e754c7671f90b906fe434a98dd0b106fe43220efc54103bd37a67f38ff106fe37a298cd1a10782439c98bc3d121514b160da82ef0ff509f606a92c501b1051636386bf04f905060a2818b02814c561bb80c104c54c4e981806d0b6e3482988c46b091d4c3e0ad9110a61b1b8c8cf530b80d2080a984c9b106c2269a8cfc1b9233d4c1e02f847ea60b2eec5d984c714493d3e7a78f6b07723d5a981c06d040137066e082111ba54c065b092ff96d60ffc5c14c8199022a2a933c06924cd48be37181b9245d4bee0dc89b49ebb37447ae8f50a5ef04a40938b229c4f389c720837d1c394bce035847b06f14bc688b848e8e2300c438852df8b8642c2969d2df25a54b9e77884511e2d4b7e2e485c71e294b4e78685c31e154b160e28416a58306e41ff918ca54f018402f82b8a5431b840dd84e4a5070fec8f35279824e48aa934d2bb0fe9499e15a8202a473499c2e39238a4cf3dec2e48f72a4bb0eec6e7524b87ce49160368376a47b1d844a652398b863dc27aec37f1eb948d602a8780a45f4ab4953832ea42f116411a51f18fea20043af877b055a062c197518b8dc2462a4dac32f136a1dd28f3c1b92319479607a81aea3bf479c27251db837a0fdc8c651b1837a46328d4c1a901a9468e1c2838b2145463637491fd0ef9462e60984e4a29f453c27251818c72195a7a7c3d1077e3d3a8a7c7bf0c7226d28a5c29302fd44ce03191b2a2631b7c31c91158b96195c3efc7f90fbd432e3e087e10b95406e335857c9f5b097c2dc4ead817606fc06e4c398332068c06a471180a630e4388807a9d0706fc0bf4e6387c645ca72cc06306ed39262f380e3050139160df80d4995f038c6574c31839e30c20f2c5ed03c9388e2fd925c9c43469c91a4e11837647926ebc6c72505346667a8d18992b04b464a4c7d889231f2074c51901d1319601e8c649b531b9c90b4cf3871233ca6d3c03903b5369601e81da8533112414c4cab8a3a32aa6cac31d2261364605a92449b1b10048d448318c8e20c2336c2130cd9200e176901a86770cec40147e3839a1f8a3e2c1c90f89064e31c81928efb1ba43be4811817a20426c1c4dd222935fe800824f1f79359e0cc81a301b5357629c853b1f5921461c083871e99213642883ff10991eae22787aa9a97021c2c28232814b02240524d478a86151436942ab8c720aaa2f5c2370bd534f62148d2b82b21292693c50509fa15d2692c06b06e910de00e8131086d34862a583769a3f019c0d74d1d837e02e40d74ced9a3a33b467a83851a3133b668e8ced1c2a) (ReplayFast.packedGroup 6 0x1e5e98693cf0f2e2e0c597c4c714291e5e91c92d3195206cc0a184c70e524f7c3cb840707212c7658e8b2ea5e3075407c91108b7316e435f81f5019e033427551a9a76a28544f791a9226116e60fa80810152033c9a186d1018e1b3c06681af26664bc4283850d0b714cce2d785b30da207d406386cf019a06bc06786c7266645ac24784770949432e12290cb03a644429e0c6e3065d4d0e1a29342a77f08940fa50cb8da21b1c3678245219627029d8ca1316720bb45c34bf9a4ea2fe29cfc45b094949c62ad86df24e14e6e17589fea71f42442e1908ea6d709bc5785351966227e42638b2a963b4f044ca8b1d098e2e329a1c347273e4bee05e83eea3e31b843718b82936b1b8c4da51a98b2a28628a9c0b900dd454601982a69b2b1b1c12082e1138103a629c80e8992b01545bdc03322a52d6637192fa966700cc8a881d6964f16545934a41898a12b45204b2fa78226542638c00963b09bc2638af695bf06f456f4afb970648bc5954ae9a51e25ba56fc1b703762522517c595170d27062c6823e92ff4f345094977837e02bc06a49738a960dca4a2c19b235104ce05c813300dd1aa64b989c0896313dc9e84419a3624efa0fac4b10da21aa40e281f525ea495c06e8cdb01724f4c51741f58d52071425886d10d9e16641fb8411273e4f4c9b584192686089c27c850d0b1a162c0f08247048a028405780c923de0b9c07b921f00d207d40d7814705860c4417e8945090225fc4bb8afb132a2c749eb8b2f04de2ba49a88ade965f2dec9a88b6c963b133c5994afb95f634f442681b315fe48bc9568b59158a36543b14aff95fe2c5e1378aba95f71b7c2ad9127162e26c62ca90e7077242e24bbc97316161b7c2ad89670c7244c48c0859523e2265a4b3c97704de259a4bfc97f13622bec5978bcf016a2bca57dd22f16622bec58749b196d62b2c05a93c492ff26844d89309192a25fa4a2d38f128a26544b99397020e1c940938b1ca72f2dd41378ae4928b25149cb8d3d224e27f426489f2928b1b7c5859397128a252431c91f127254e5e26584cf18054e3e9c7899509962f829c7d38f272e285491789f8a72f4ec4093922f0e4a041c5b9538f932626ac4e1897f272e25529c4c59522614dc65c58a1505da2cea9b5c4b10d5210449e99343044e140427c858d057a091c122937123de0a7c14e8469091926569ea8a1692e7265413789729a7b4f745044b0b931609bc4b548d1836a06e44aa826f12851aa6365848f09221aa405488d10b5e02f45858d3d25ea0fbc23f8429075934f658588d10b661aa405480ad015e124424784b10da2034469e847708b610b4214845d19b6059417e9245848a443e16c82a29a7b08d4365847f26e2089c9cd8d2709fe445a585c8d10d5202a40568491091e12c41a2837108e628bc9cd91eb0a5a13fc015811708d128be11382bd2771234635480ad015e124424784b10d964e7c9e99343082e089c28084f90a1a163497a81e123de091492282e7161628bc23f8cbb085a487c8bc81f522c24f24982910711a12c2e0368d208d53124424784b10d8e1b2c06c8c3927c20fdc123824b0b1a0b9c9a180bd07ce0f8c35480d50362066c0e181bf145e11fc65d84a708b214cc2ab8b0b278234f49e686e3065e1dd43fc9181057a2cb425d8b289a7b34f45c3496f937625bc4c84b0ba362443c15e8b0aa21f130c5c64b0b8dc24dac3df87f92302130c58446a981b21b2c05e83e701aa066c23f86a9069232fa4b7c26f12dd23468d88b0d133e48bc5da484d8252049c58545a98622185c8e344b185864e3c057910f0baa15c42d492f5248612c2424c90d07f223e2258c5ab0d96123c2488a2f274611fc65d81d30852091417384b1109246c442684c72711212642b84cf126912c646a8849096223429d1d24b091d4bd60cd93a2a4971b2c23f86a9069247322d4d38f221e15c42ea85ab0b4e02a42d483451a420dcc033801f01ba14540e28491272a0a2c14892f4a21f02a405685db082a123c925822703a2443c0e8848f056a08d41a493e2a21f443c88b93e2a497176c2d485ab24954f964c881b314254e3e9f080d90baa1054365848f27ca03540cd938f27c217542d485ab24964f8e248848f0d961aa451793e308fd4f96248848f0b5216ac36581a900ce1aa4517847f06924f8e22c853323994f860e98246a68716e49e99342a7af4f5c5b153df96be4efe9df8bb2a7bb28949edc26f13c54f665d0826f15a14d0e2a68226a6034c04204934295af2b5c1378bb8a7af09bc56b53d593d609bc52553cda79a29129a2cb8316be156c9a253d38da21b1c36786bf1a8e4e6c9e8c4f90b714f3e5c38a1909622e029e6c26f13cd4f2e48283f911e54e5e31c9396a73f14149cf53b98da21b1c36786bf27712fb62c583aa965f2ee45e78bed07be2cba9e4cb65278f133c50453c596d62de458283df16c14f0e05e8416a7832fec5c2826f15dd4efe1378ad2a77b1b1c35f86a2a777024404781ae80cf019c1bb446f883211ba9dcd1bd04094cbe288843ea4af066492b52b3a65e123a517d2b3091d27ee5178a4f144e27ec523812707fe4dea592c129024e2c929c0d38116d20fe45af53b78b5216ac06c8e590d96473421b86a922f2066c06d53b594160fe450453a183364e829d9d1e90571334631b812919a2195a60fc55b2631)))) (q (q (q (ReplayFast.packedGroup 6 0x2a12884ca7d13ae0ba4536492d880a101c49650cb85920a449b44d8d8b5e45ac97d4b9787f62e5a69ec667092130c60468c308b5307542d44c1f807a36c2609c52503b52fe6291918297b70dfc8164b99a04e40cc1bf8dfc96db0ed41e3901e95e72bcc589902506f640c2579d021205a0df48214adf95e62b7a5b4c40707f228b25abc49116a74dd42474adf95be4f9232ac6e30caa0cca5a8d10717652cee0dc81b512952c8697f840b26812c7637383328b9f1b9c2e74b1387020e1c80e4b11a3fa4572585cb0b080e10245af4b0b96c210145c14b07837a1ba48fb42d38d5e0b4a57fc2390152091a579cadf037206d44a94a0395e60bac1778a0295e72d441748a48959b1244216848e940f08dc181824485cb0284121427b8d8e056c13d82e493f708dc17e8244932b0c449de498782ba129a4c2c98505d60bbc5034985949e0ba45ab4983a3420f041eb83d3215519563d6865483db074c121405980b207b2478c8f1142525f6677824692cf0bf4125490b82524cdc94e48d78c7226d42ab812711ad2126371884891e3133c5c348e5899e12e42658bda91bf17242e390fe91bb0d7c11a48d7a45e489c98648d185fa0b8a466c6c7240523160de84e48b5309ec01541458d8e16a40a291cc91871b8460941458622051245bc05926590c2e185919891670664275437186e201ba0a8c151108f02bc12a417f861e044c0bf41f5a7960fec20288e682a3054492181f48b730df497e41f5857a07d2289c5710bb507d616181f4886f033c12341f583ea054428985b9108e20d44a98837086e176c2d589a509b226440da8599019e25f431c89910dc6092c45882e705fa26fc9e093a5130910de03f85ab01021b2c2ea8571239a123c21b921f276d211e0fa81510a2608942ed85b9019e211c458c3110495211e2d5938315be1b8427287bd0ece092c12382e704520bf48d88983129205544cb45b9937a13144ab4513858616e40fa807f02a216ac69080710a264f8442384fd116e176c1fb88b3116122de03f85ab1a42175446e484783ea05442dc851327c2237c2ed80710b56144c42383f701a6092c1738599048e0c4417e8a2f02464a144b388498dae2e1a423c51300e2211c2ed80d3109122ce45982e7049522ce8f3930d0246049c094924b16412126123824b05ce0bf451781232619211e0dc86e327c216ac04080710aae17542b888d1225e092c9db812705ce213459092c11625144e03f85ab1a4201c406785db0aae15c442488b1091e144c9258123108d22c69c088b32536235a423c6e303724c340a182e70e564ef43ff9181108e0bbc4624849819e176c2b885ab018e0334054807f1a42020403890cb05ce212424788c311ca23c494188cc909316ac24788c3109222c49c0929b11a921269868127117e4b0445b45b983ea05442d58071109216e2468c07104960b9c8cf45b991a24f8404085b901a6176c2b893b7091d16e646885ab00e2242c2ed83f7130e0b9c18882fd048e27ec51781230366050c39187270b721dd48d887fb17fd261e468824a92174f8446fc07f0b5634842ea857111bb4e849d148d180fe16ac690808100e202a406680cf018e176c2b8884921960b9c4688b1116c62ed45cc812707f61ba49bc48d18b56123c461890b11ba4b0449848c3a22e492a424c8df126621246c688c28d530f4c74445b9960e2b3459e8b6d0636052490c431982ae452c170427b8da21b3c07a933882a30b0c2dc815104ab0c3c125415195fe16e413d8b03038a07d40388599048e092c173831105fa0af4517812304aa05444c9895512e2261c4d388d1274e4f020a8d30d15962cec50a8b8b16d62c1418e81b302921b5c0a842558d5226546008b53179e2e2457981b302921fec18c84d9016a0952517c6d10d9e270451791d082bf057c9874b03838a02f420880da95ff09ec0e285b903ea01c436886cf0b32091c125822905ce0c4417e89c119de28bc05b81af01b6048c20893d309624afc15e8aff0d52307c5854aff95fe4c3458191a91a792c0e0d981430e461d9c98c855b166a05545b24aff932a06cc0a187230e4e1d9c3ba8ae9171a055459e4ae98dce0cba517c099138109ee0fa85b904960c44173827b260a2c740388ae9145e049c15e9350945f47c49868b83080a48aa4b3d285261a284c5648b8716722c0c5b481b3063a05240a8c66f0c7213640a8427b8b72091c12582fd138202dc51780db03622c7404c8cef06220b9c11481f500e2081c3638599044a0af414e829f052248e496992a5094e1cec06f82d12666050c4b3930d0e46101c8848b3516ca1d9c69e8aff04f612bc9484a2f963a16e4123824b05fa270404c80b706220b9c0fa80710da21b3c2cc83f701a606bc091896712df04dc24749678dbe28bc4b78b0b12ce2b7c2ad914e945f4a149868a2f26892c762dc824704960c4417e89c1013233bc36384a70f2d16e616185b88f2f2fe493945b983ea033c06686bf09d607d405480cf268616e497881a1019a031c86582e7277e02bc365821f05720c4414e829f05fa123c2489395163a1e5c27f8027257e05942148468a667049409393328f2f110c9a192f1034201c410386d10d9e1b2c88880e101ee057423f835f0a9639642348cbf0696145c9998ae9024e1e5a999d35115fe48e496984070ab600f487a82a720d5) (ReplayFast.packedGroup 6 0x240c22184d1172a0d545e4834d0dda473460486d297534604892935c8cfb19f4340851487d72ea49fb93f327ee2ea41f583cd27e14fde1e283cb079a31ac8f58d42a7eb14a422386951b914fce1e28d3ea7e347bc6334b9189b2135c5c884d709a613645e1840724862f129f7cd5106f634fa9f6c0bd07e5112e293844a981713442a3854f18161b4a9f3c40717e14f8e04d83ac87d31b2c1f4847e9a170e2461b4c2d817a46b231fc5450c7e14525d4c3cb185a0fac9f18ba927ce342c3d78745073e33129f3c44308aa446c0268c9a9a170fac9f193eb1b0a116488d804b18670f346354c2d878a350a1d0c4d909aa02342c483a0975344648f792bf06aa303c051840c87d74f8c27b87830a5e0fac1e58d8b198a0e041c68d5518764b8c02380631b0a4954221846527d6326c04187af007a081c616440d88b230ca1f5c78327ce14bc1f58ba907ee176c2e0840c97530fac29783f71a16176c2e4840d89ae134c5d48bb3090248a21f5c3eb198a0f3c62343eb87d60f2c63543eb881a0f3c685406787d6019a9f3c7830a5e0f2c6c5440d89b2134c2e4840d18791e0e1e293e68897112c1a8878327d7135426b85e5083d1c6e38d9138a7d3033466d53e78796350a9f2c44f0bd24f4a9f1c3cb1b25023e04780950f210d9626c84d706c94f5e3c193d2a7ab110c1ab53d389aa135c07284208f4b01541b3440d881a1e9439f427f8bda09fa045c52b01154f463c993cf8e8a0e7a9e6c6930a42165a2b3c09d0acd44a620980bb22524f2e03693cca7171be42d584eb033a0fca882d10504094d2e9e5934b27154f362a98376a797374c6e5837d1b994b0e28084f90af53bce29492c28bf33bcc1dc8f04817f177c05f83aa8beb17e42fa86d2a78b18fc36985f908fd02fe05f8266a77f17c42f786d2a28308848e74b11816a45020dec6e7037a102c58847e58fca45b29dec6eb0d39494e35a85d0861b0c34929447d88fa01ac1bc53b78a9e1b4a9dacd470ae94b9e1bf902892e70d8c13485b712e54a76222845121f547662fd802b23b2018413451d5a53a47549734ef79dee3c2a9d8c5030ae94a7694e90baa757141c9d553a78a06019a0bfd049204a11347684119833a068c0578e8302fe04648bc53a5809a0d5a9d1c3bf1bed4e5e36386bb0bb14e568859016a707187c9bcc3110d4919d60de8b108adf15bc2b58674a6eb15b42b88674822314ac22680e5259d042e088800502154d462a38578a68b088480d49c7938e276413789cc93970bac4e55343860e465a77bceed06fa3bda749c3451d254d0679d8f3907023cd2534ca69139e0ba453a4a67939a2a0c1768a66a6730bac5264a0394064ec299bc6e50db62e2a989cbf117fa12ec522488f914e223a7d6c45723ed1eae29487aa8b1b16347d653038dde13aa424c6e1109147c636f91f0a44316949104da78a4a369a731c553260502962c58e62805f00bc05243dd89b20f72983c063260d15362a6931287cf0f9c6904e938a9614521dbce93076e0f1c1e783b51cf14cd60e284eaa667033c2ed532d882a176a98cc015003a020a987c3c51d170ecc80f4e7d819e092a1e4c21d0e9a1dd21dbce7d076e0f248554e7d9cfa0ec474553059516102454452ffa72e2f827c6d36d1f193ae604c82d901f2059200fc017003e020a56ac0631a412b1699a933b14fd294e5298ac515aa09ac5b04ac584da09c45624ea59d4a3ae2755c407155d3a9675283871d564a72920c37b070e42125e4c407080a0fe45e44b6996d24902978cac3158e0ba44f2529da1f6113478b4eab8896115c755820d1e213a9675c8ac91d4a08348ea90ba9bb73aac6ed8eb09d57112c22b8eaa9d4b3a9475a820d1de13e1e7c39018a5230f341e99020a50b4a1476a84511d954a1622a845320514a0e135827115c53e3679c9043041a3e327c3cf31041a3e1a939c26b15b90c261849252a497175406c524194360ff45125235838a104406b4dc181760352531c54d03fd229e453826b04e22bb240bcdc1102d223e4478a7c92b725844ae826f12b5294652e8a5104de298a2e7c5cf1639489e08f804ea44b116488d4fad8a9a3eb290cc077132546866fe82191e7937866f08fc71ef6082c71f4de1a34237541068de0a34308648d051fb8b9e47ea0dbc1bd036e2732901c38b06fe43522e7d1a50b9d3c9622884451c79399672f820b1cc9203e228880e9b3336641068da09cab397c1098e549bbf074c1224dc19e4a377c6e051fd94aa29e41378a9aa3ef065c29580412449474610a8b32a3533da41098f20a3433c9c1098f7aa3330abc1514f9d8896203a7bccdf7194236aa7a9c52920a53d2628f90fe9e3b3dcc1dd8f649e370834920460588ba1812700c5e50bce38026edc44d1ef1205e40b8dfb1bb6371240bcf1d102e3c6a78ec21904163e426facf35246a3cca6edc219041a37626e4c5e50c152f6e5ed8e0d1b9208346ed4bdb97b63d241098f1c97b7082c10c8f9c95933d4c752844f1eb125a6564902112d237ca564cac912d20dec6fa4ac997b637e24b4c3830712407246dc26d12d1229e5c1826d1591223e557826f14ad21ae43588a711b609b444748a784e209ac453486b91022194137886a999b18ac666514f846a123237bc6f71bf637d41be8df28def1bdc1c2838b2039294e5298a7504de2a2a8a5ca8b07fa)) (q (ReplayFast.packedGroup 6 0x2c0c616888f00c64e344588adc94a34db47528d3090ff398c899868f090a01c41628a53111e21fc7c6895b158a049c15f8a508b5716ac56a4add938e131c892487f911e294c1ff8b2108162b741358c8090c721fc431826f10d1449652d8ab704de2a0a886c127253d061e187818696ab28d45ee84c717c528169b8910d140a0bbc5aa510d85d24ce2132d22d17da09923cfc63b02521e7c90e42658bbe099283ec60f0c3614522e3c5c70b924b7a2e3d0af0b8e42e27e3c1c501b53c7e91685de9b0f442c9c741eb849e16140f58009046535066a08211042e3c9a6a0cf7b04123f1a698d283158e09b45b94d0b9a163c7c1088f549a17085c1048fa6997f32fc10b82091f6932fe7b482111e411c062848700991302f405b83aa98f316b40a849ad8496024c122498d935a2632639c52b18e5313e094879f238130ce05d8268801f003c1ab4c17817a16ac20987908fcb157c372840b0fc9302e32393688e0308ec406441d80aa0d043818701083a4b42543ca8725a1302606981ae8fe70eb45f587f297e70f849e54beb8ace45641d44be98a0613ec2ba422f845e0f8488c801100264b941bb4be7a7a20da25eac1ef04d12f2e17491fe978f09bc2e74bbf8026010c9074ba78432361a26fc4df248d2e962fb828e938b05640c24957938a133c4ab45eb85fa17aa5cac6df0eea1ddc3fc87e124a6195a5c8c271037926e618d81270e1d26964dc89bb07fa26924dcc3fb13712dfe3858c17041e328a594c2e923fe052493f49ad96520b144d64b4b8426195a594c3071652465c4d44b298c96138c2484a3b8cfe4e62515c51d07161e024dbc0bb23c6099c0d785b52615263e0f192a8828305040dc923684ff03ac13f49358a3e076248dc0eb054d15ce2b985da922741fc83e838120f1240e9a381ae90af141c27f85748fef03ec99781528fb7148c28e852721fd1eb627b83788f07140427c85748df71b8c094912d27091ade8e685d88d670a7412246ad8d5a0914359829d007d1ace89b86ad9a820c941908cef077e34c234bc34b078a4592313c66323e518562d29386810f073404387008b8314a463c8dc889a31b3c36085d888bf039422785e508490fae64481da8557398c06293ca832b0c942da86d2830b06fc0578184831f04648d641838a8e0dca026c04d280612040c18b9082c305849fc404d809a0aac26b84d309b2060c5e183eb0c021adc0c781950d5a0fdc5ca845f08e6134424189a51796170426c84d509a62f1c48289032266151c33e9257094913461f584d10cc61242268c183009a117c26984d9172a342c72c8503177e135c5e18479055613545e383eb09a218bc33c912489a3199c1f5445f89a2118c1f5404d89a6060c26c8b9507d6180435b818f032a1ab44d2804d17961244231940526510136269818309b22e5422f8a2b0556135c5e183eb0906198c5df93ef020e4b1c88d804d190e0e0c60a44d199960faa22fc78305560fac62783eb0f06119c26c84d3030613545e383f382b20fa60df818085570fac296853109ee060c26c84d3172a4fbc72c8d0a83070fac5f4878303060aac1fb926307d614c48f683cb18650aae26a84d307d22eac1f483f30306135426984d105562fd437886ed16fe117c5f842ab87e61854400877b0fea1d7c1f481830d7613540c7819509a6189c5bf82ab2781189e0c184d509a61bec9f344d187e618541f4818307d6180435984d5032a1ab426993e70dda1bec5fa84d116fd18561f586010d6e1ab432944d18d761fd43fb875f0fb61a5c155c2e705de0bac51f8b4b221a4e7413c82ab16510fa60c184d509ae1be45d281830df213542688bad09a2060c37786f907e6192c1f483eb0c2a1204317461587d6180435b84d5031e065435685310a5a342c0389329136d13460c186fd0dde0fcc32583e907d6180435b84d5031e065435684810ca618bc40085310a5a1dec268898f16ba170699480711a1513460c786ad08be0ccc2e48d8a88bf0fac30086b7031e1ab42e085c70f590fce1f9818307d61354269866117e50fce0c186f509aa1be49fd43e987d64ffc30c83ea8307502426a84d307ee060c8958baa8307060c1fb83e924be11cc92d43e9817a0e8c0c1940907d6134c1fb93fd07d217c433c83f3126a46b4267885687e70d1c22f83ea87d313441f5818307d20fdc9fe83a3068e0fcc22fc5150a621e0a1f9d4092802134c1f9891287d317cc25281a1034a0fa49df43f3830613441fb8429094a06840d283e90da611e41f94183a81250041f584d509a2135c26983f717ce247448d8bd503062fac30a86790c4e32fc93083a30a2a28ec1f9854f18162e9c369838708be302251dc4d309ae5024a008bd507d6060c5f584d517ce19e40d1939e83075004a0484d309ae2f5426a8be7099e28ec0ac811d037e060aa05c67d0a2a0e8c253540987ee4cd25f4c4630f052e965f484071749501e0b1868305c150161c483831a5d342ea028d0b1a7d1eb619986518f5a1942a02c387071a30aaa01d3ff07d550061f5844327ff332c3c153fba7f62eba9fec5b306de0fca9f7d3ef070e0e0469753fb880e2fda895c40722562fc214bc29717454fe60ae802a81af06fc06b53f787da0fbc36581a908fd4fce0d184a8a7e319e4254525b87da0fbc363925aa4bf128425186c724bd449626c84d3120a) (ReplayFast.packedGroup 6 0x6ec8ef4309829e095c4ca928282af123c0a7d243000e095c24088ed23e6246448f8d270ab60714981814f06860d1c20880cf11fe0e5c35490a8829f095c24088ed1a4e071498191f312320d0c1a3841111fe0e5c3db8e2d06fe42a20a5c00704ae0d141a4883d123a08d446088370296483c497892310b2053c39587ff0cae156c479414f906e06cc1a28349046a23040938257068604fc080862b08d1052e0a581b30372216418687f282970d1c60b8905024e47cc49284d524d60c243af92ad03c2475c45180b50e1a052c0a7885902ae2322184c77109ea2324184892310b10c2618487f305d24f0227ac67b083718ac8a4435986b2100c47b435987fe102c48440b1868a0d1c93e4007800e24ac40f825723e612e441940079256095c8f98343069204a4315800710aa06cc0588723136102c612b91f31256001c42a81b30252135c3af87b101620d644809165113e0c7438681470292231c9b0831526b622f21acc12923e64d5c47743178fd23722058c257000e02c431591f3068a0d1c4779363120232ec1fa4007800e4a2412b87d3025218dc26b868708860ce418b86e30372050c9948c4f225e1c8c393872b0a3614e43d887750eb60ccc20d8dc90fd21fac3f687470e0a0d642cf856106fa161c27a881b248620722c3c021068600641a386710f92161c2d08e1303be020c10f8fa08b3f14e418b832706724bf4103864f10321cdc33887c90b3e239a1acc6e3062e18dc26b83390ab616fc3e58671103213d2003c63709ae095c3438443067224f439187270e561ec43ba87ff0eb6470420d80550fa60c5c37181b90666194c32b821b0a3614e41c283590c161fa43f787eb0e2a1c1403d92fd000e166c39b86710f9526c69188468927b095c315812906860d243e98cc7020211a23e9c257232a1fca1acc51b06b21f4a495c25712470d0c1a4862b2371243e0df80af1b8123f62ce859b104e459441648e38a1e13f42858505068a0d2431b8639105e08d4414485d81762f52327c34522ca204443542579256095c327885910ba44b4492485d9256193c24988e2907b0d141a486370c724872327c2570c9e490c6938c0d10be213c42e855b10ba0d0c1a389b08f6f0d0c1a283471c3d193e12b8343069220f449f8861023a11a4300848111fa248c32792431279193e31b8345068e1b7c2ad864f0ffe1edc9b191d5121d095e4958343068a133c49b883d127e06cc9a187f30dc6490c49e848111fa349c491855b225e095c68c8411121d1be637c84150bb94a2627193109257130c944912d095a24aa944c4c3098a218244dc3450692222411a889a88070d141a383f708064bec4735283868a0d1c93fc41724fb02f41fa526b862e0c7446988a2a4c70d8491052618dce09bc2e8525f8b36167448291651145069e0d386d2a4b714ac98f523b89ae135421351cd839200e4044923a8b0707242928583251244ea471c937096e2492425c99523f10c1643b836110e50616293878080b3150402c4157860a055c0c247f38fe602bc8e6884b11c5494e1a3834927e1491e31586a4a3ab104497d48d391a630340b391d511c5234e0b38c0d1097212c8f984b911a51e3e244878f08fd399615b82029cab395410c8e64a46f0d141a481270252487646082351239483e90789330dca24e2907c6df0dc224ba8f9c3470692204a8e6d1cd23ab133c42551cda25a12dc46951b9823a11a28dac237048545962db8345068e03141fa5163869a44dc89e84b3120144f61b084b3123144de1a183450692427c2248ee8a25b0564935512b899212cc495512590a6303605787f386860d1c4c146a78c3e1a922d5c0c50d4d15ae27b85030ad61ada236c1290e4e1ecc663844908d90aae1558266805b1fcc0169129005a1fcc89282ab0b564f2c3c885ab181a177435d916304764a1c031938d1ace0eb423984a4a24b00b48eb87f2981b0d8c916868e8fe71fcc0169133245a44f415f857c9813131c5044bbf898e273a3f9c02d064a3034031834501064e349439319003e02ec0b3804712e634849e585530a9a444c5818bbf026e0afc909824b04aa22c414f86ff0a661b4c33e816518121fcc3c84d21a45a348413450cb8da6126421f4ea5853e092a73cd1b9042e4752357c7710d5e49f221fc5f5087d39d614182b8985b11cc2344bbf8a9e191c9704a858826176a016c063271a4a64031938d005a398c542868f1606123a542c2c90c8e432c125476588062a121f3c52f13050ef61ea83bd1ac100b60168765019e19a412380630106011494983e7007e0ef4356402d80c600b45df8c2d177e1d940678e5b0c96316403180832526011473c8e4b0cce19a474683e708ae3bcc2f38e750522090a616cc2d00c64a4c752866907cd3a9635683d51ac10f9e9438ea50eca033c03183e7181a1b4c640824a9d4b153c31e92e09903164416b823e985b10dc3b24bbf8eca018c1f083770a022c8694383aa805b00b40414add80c64a4a528c4c3097a2a7a43fc795069a0e423b2c7650de616ac2ee476580c621fc05e876514a24d4427c8083271a259c5df476583861d92528c87f017a018c8da8c0d01064e34943804701b6067c33386690cbe294424183790a02152c3c886d3075a2b1624c846894a3199c43f8063271a2c0c041804714a646d4731848908e6294443f8063271a))) (q (q (ReplayFast.packedGroup 6 0x50c0c68029225a001c242821d00e602c419385bb0042006489e8667058e21ac04180bb061106360038487043a01cc0588271058e21d2014c029000e121c00c8121043a01cc0588271031a0b1c420418d828613341fd8007090a06348f99162831b001c10e8073016209c416388868287087403980b104e2001c163886e8163087418d8073000e02c44798485090e23b441588eb025206e458e87750e4e04fc0808107109e0c3c8e440b180e6101c0038339090a02c410e80730a1e13f42858505028623f4416882f03c62c740c683df057e20a20f1c14300e623f410e86e70eee1f842e8855f03c6208a0a1c073043a06e458e87750e4e001c19c8485060a050c9288129057e22ea182c073043a06e458e8775067202c403b8007090e121410e82c7060a21dc2368874867301cc10e831b000e20dc0dc9237163a1dd4393814300ee0c36163887c8163087418d807307f602c4186925f132a24dc2ca85cf037220da18dc07306720874138831a8673001c19c84e3061a0c6c8d88349068a45941a1434585ce01cc1378345068e225497d80b1017a26544578e7d05de25dc422434987b20d0e1a484e300e616ec27e83430a0a0d140f18579269a21ba1a4c007004200641638082863701cc0de840303e90c361868073080623ca186c4ab00e701cc0f1c2c7000d01ce010801901061684039830d03c60c6c0108505040613f42bc8816863700842828203068a20448eb83490fe609ac4498889112a0c6c45186e907fe49e42ac4349858a001a10ec339000d078e1b5830d00e600842d0850504060d641cc80210a0a080c1a2881123ae0c6c0f188c1069222e20f1c39b03c608721cdc8a3112a0d261ff81f4843b08741a488a2843b0d0c1a281f522ba1dd43a68b1304390d2600383450692241458887530e4e1d844a6891d0c7a11fc41b81230372050a18dc02100321054041831a8733001c1a288b51022475c4738893016a16940f1825b0ea61cc43b08771129a1eec476848511e50d660108505040600644698359116a224c0f180831bb10d660038021068600641a2808306b10dae27e85050af223dc010834300320d142c343598cd61bda19cc2c50fe50c6e0038343068a0c6a186c0730042168428282031102219c8eb8865068a001c0108343003221bc041830d082a0c6e3358cec861b21bc4118127068a204443980b50b4a136418d800710fa4a7c0dd83ff21664dec391933b10ee221c38687f309060c340a3887524a60d62039c0210b4214141018007068a199c33585bf11ee21bc41588b523ae01d4039889303c60ce47d7821b1f150ce647b91d711260d1440888e70b4222d40f1881906860ce41cc8fa70a360daa1ccc5a1116a078c003864b0692149c1b5859f1f810dae0f180070c9614e42b1821b0fa22c443818753247a0daa19cc0070c960ce41a1834706923ee47e28fc91f560e641cd85390a3a158c3e8841d0e6d16fe03880070cd600842d0850504060d0c1a28cf319da16fc40891d7082a193c33a887310fa219c43286150ce221da33ac077104e078c4144671890612f443a464fa6fe33ac1c28f9e8b7f20e403b88808b430afc003459f8bca3e722c3c0830ded1566411826b104d13d60678982896b16143974309800e121c014801912ee0484184913689570d141a383f70802102c97d8904892f1b1c35043fb868a0d1c8ea435986b212ac260885486b3216425a8924861311441a28349088a4342181c05523a1053e181924c800f001c184814f06b2214c89684b712210d66264814f8612053c4308007122e44b48954309800e053c26784cb122d095e6619089077242020a7d1f3029e12e40a78007096644920a7c2570612249c0038911029e0d0c1a38d2711de0d342ad83bf21510c2649380071222053c1a18d2711de0d342ad90b884af095c0038415240a2154265891084af001c248414f800e245412b893f029e24a489684cd10bd095e8f98929029f001c2598914800f001c1ac8933061222ac469814f107606ec12b918d140e0c9c00382571246232a1cbc99518650d66003825723e624a41a18345068e1bbc92193350822120469388f9121a24841cb836121361edc06783d31cfd0c26003825723e624a41a2814f232a1fcc37488c50f7a1e6c184826f127220446c8890c8613053c12b91950fe607d6374867482af1f1c3bd915c829f001c1a2834707ee4bec1fd890c82971bb44ca85d8800f053c0a5800704ae47cc3438443068a0d1c1a48157046a0c240fa83f7092e13d460b83590b0e4a843df87f90ec21b841a18345069218e48c0935d0ca615641c2838b0bce182c84f87e90f4e4b2227ac257029e052c1a2834902ae08d40fa849723e60fdc94d8586892f095c8f9814f0b3e052a0fac25706120d140ab834706924fdc3768235029e052c370800723e607d424b85570b3e4a843df87bd0ff21e6c8c088bd117236448a6889a892f176c1844359905613d49504309868a0d240ab8235029e052c0038257068e349c18493f706b247cc24b92a10b3f12b441944978dc2134c8f98343068a0d1c1a487bf0f7a1c9c27a8ced00e2167c419882911c620e4416831b0ab6166c87690db092e1ce22cfd1f3221a161e25688bc89eb1ef43cd87bf0ff21b8441588b511ce049c31c935523024a6c27a8b4b00621c449b2922089eb) (ReplayFast.packedGroup 6 0x31f2439c47b06e921be15e8c7690d7070c06d486790320812432d3232089218e1908289104a00aa386c9950e1921860cf81ad01b5217e3d388068bbb1af436585dc85ab091c16a824a90b3120c23f86bd0d8a1b2c36685dd104d21562948da490a71a442e04851a35e33ba427c27104da2b3a24ec49d034d1ede33e84a685bb0b7411f476582b21eda340c5db23d64b6c06c440b8762409a0abc15725410ffe1ff840b15124fb43b2440b881610049f68a9087ff2a2c55783ff27da2a4a1d1c3a30d024fcc1fa48459076085410b8e40908701a403281ae90830e2c10c8c728d1b00dc346454d8a4e4782155c54d0556398a228c8411e2611447774841888a111c77a483d813206ba41dcf3f20a208646ff483987560ea42c784a4906f03443a645f184be27022a7c6cb0a9e0fec1bb45ef8c5e20dc2f785f10baa175c3694837a76218ba035c52503b10096012806a8a9700942a54181804a060210ec025043920ce01290ca887f009421f482f804a240a416c025174920ae01289b6832b00940ca4829804a4f12413c0252769209601293ba8beb00942fa4823804a4efa40fc025220920760128d1c903700946a345f7804a17da3a6c0250e9903de01280f680bb009402e4261804a098240cc02523791c36012870c901b009489046d3804a1b4a0d7c025035d088e0308223241115e628184fb0af115062a087368d9f1cf438292fc8d83179462646b78fa61452311c2c1091d11062a48578875f11041d744e18a52304226ec0330b81136e2ad855f13b513463118a28876700f478d4025876613742708025074d0ece26884db09c2105c1d944d18d9e1b042ec84d109c2137435b83a7101a47ac40c8d6489a3138426e86b7074e0efc1dc84d1101a47ac6a246b78d82009440686b7103235941dc8d4490330f441df8d3487670ecc1e583bf1ab10ece6b283b31af11ade27c850d0a1247ac35b480d901a31b41e08d64901b0f5c1df8c5a804b13e426e84e122fa0ea4012880d1a8a0f5c629480d87a20f4c636480386ae0d54008913e8fef06e446b4623a73628222d1c5a3128e0bac4a446138c46184c28a41458dda05120c7c30f031d05160a285dc8fe7039422684228fdf116488045cf8cd6205a1eec5950b9d0e561ca812707b91cb62ce802880d701ac68f46f18de218ac8af41818e5a06020a9c15303011fae18892468fcb039421247d38a0e15242a3806f0055024611292570baa175c0cc83090ada15c4110804902e603bc04881a303420a746ef8245005601bc1b987cb08f2069a3e5c67d05ba05923e3c9e113de282c30a8a0e8a97152c9db4007800e41f22b5c0070ad51eee003926c8e03001c38047b7800e1fda3d8c007281519f6003867c8c7f001c31f46b7800e1ada0b0c00702c11e6e00391d88ee7001c8bd4153800e054a08cc00702311dae00393748adf001c2b745a9800e16a20a2c0070289057e003815e8ed3001c711475b800e45e23a9c0071c411d36003915a8e5f001c8d3472d800e4962391c007243d1c46003880c8e1b001c8c3412f800e04ba374c007222d1ae600391108057001c0154515800e1452354c1d1102e081c00f467b807a19de2f38ef28ceb15745ca41a7834a069a338c4ff0a0e15ea1a4c3cb069119862ce926087bf0f7c431465b83761f92329c6790d39022e020808a8c9f024c6ca463d99c62dfa310c4631995103e207938a8c231ba499b404d809a323a2e8c04d19fd16fe0268d368b7701346b945a1809a335a2cfc04d1971161e0268c5e8ac701346bb4559809a35ba288c04d1af9143e0268d4c8a172f245a843199b1a4fb217fc2ff06311416371939289fb086497544ab89ae451a236c59b0e5910764288d168807130c47043fb817a1e421a1d2a106861efa1efc02704d609b446c439b8dde45c21cccc0b091d0dae1e29080804f196401342cda0160b347e94349877e0f5c74243138abe0c060dc802885bf157401441ed9caa36646cb402783da210c01384c5248622820f6c30f1bbd009e16f834903da210c1898301112e2294288802709fe005c1cc88a10dde0dac2408fa5020244649374399869207b44218313095a271444e436b86d6223424384811152209444888990ab61bea180c4bd0966228444e86ef1f4907b61a4830111160b7c1b5888d114a1b9c0ea81b502920ba418882a302020cbc3bc873302e202840f64349915a0d242678842869322b416f81d5061e0a8c08e84c9112d0b7e0e982df10860c3c057824285bf0b7c26788ac85bf0c441cd884303aa074c16f888b029222941cc836b111a1b9c12180a1104a0dac44681b5069205c433b8773065d0e6e1898dde87330dac44681d503a60b9c16f888b05d2210c05781ec8693041c1a4436b860e377a1acd35d0ed6200a1a4c62b112d0c060ea81d306020b7a1a3c31323910d1678f91e2831f001c0c743438c72049c39387610ff204fc9ae865302021ae219cc5b717d90c6e2a48223237d0c362398362861302f496a4305a70a32948e0421d8cb6198436941e38a56147479d418da61e45ba0a1ce011c0a17b471e40b1a1e217b483740739cda407c1ea903c80531b9c3b440218042381c1c2907e80430dfc1be8e0c8033001c30886211c41001e003831b0032087403980b104e20c3200cc00707f6087403980b104e2006416388728033)) (q (ReplayFast.packedGroup 6 0xb1c17e8247092208a42ef88350aae15b42b887b713061e5c1689119109200448d98b530c62195c5ac87f5170e284c9558b38906b1244919822727962492253c249044a176c54282470bbe01fc10f91d70196034c04088a3114a48cc9cb93e100e20b9c04882c705860954247886d013206bc25381230f2e0b4498688f085ff20d445f88d50fee24c2124c2490b9e19ac379809123ba0bfc06c841327c221662b581ff0cd6208640b85d90906251c54445d995662a6426689d685ff4a1c2e7866b0de60bfc2ec42498b9e19ac37981bf061e377c08c928704911dae1358af08d47279c13589d68bab057c11f45738dba25443fd456f96be2b4c4108a88885f074440b887a812315bc048842f0a270c446ef876b0d4510be0a580908807270400d93b88123144c2b78871177202b405484031bbe138c16382450922123c3748573085e27ec11e815b05b21c8c04882a30c3218b428a856d03ee089a048c45d012248cc42c442f8ade21c45dc8513058e100c1228ddf015202b4271848f0dd215cc0d284130bbe124406880c9015e23bc11085d70baa02448eb8b430b2210ba2b9c4130bbe02bc4e245138ade21c45dc80af080615cc2ed92570a2615b411091d7048a24744e2485990b211fa3dcc7b90545271627189c525292d0e2b8856d1bbe4bbc28a8a3b012217da48ec91d19dd216663b82268b4f0ba45a14403a56a169c2b78871177202b405480af01420b9c2718491091e0a7414f82fd11de15c411091eb007e21641fb80c901a246c461684030dd2454c456c8ad00552166271848f09224bd46168859252e4a52477c48f015a02a405785db150a48cc451822701a207449e586e908fe4a5c4774bb9844a4cca438c56f10e2089406c8413048e177c61c85710ada4f8412a87b7252921c62d388712466036420989450ade138c2488227048e4f2c2ef892490e3169c2b784e3043e01fc04091d7091e4f842ed8a85272e48cc45182470196034c2ef88a510da026412a84a7252921b604086b90dd203dc23f45a7858e15be2d3886d1bbe15ba436c3110b4d15be8ca82c90622187c0a5856f238d08fe04c823e885f4a5421784a119660a3c22d82a290d303dc391482184d606322d3c5a70b9f4ad416445a7a56a169c608801f03a2104c2e78ddf05ce21b44388821258221a22d3d2b50cd6169c08c8c1107ee1bcc8ee8bb8989f1ba4239806e887f03dc21f4bb98986305c26289ed1772277260bc4c3098a286208cc977061e04622d3c66b18224a1c06786f30bb2477417fc5a70ad109262ec939723ba09242d382ff047d304633585da885f10bc94a4c0da36644cc90d4bf981a6032c0d744df89be1b4a5eac1e10e16018492b884291fb23f415c4bbf82de32a2351c6ed0d452ee613581f48753026c1d440ab90860802053c0a7015600aa5d2c2ef23612dfe093933c96a306d4199432d8dc60cb25a5c3831e992c4e247864716ad2aa602293190241206638588189067349441949f78a0245aa419ce6313ee0dca2c1c33f0b051a1636988330bea2b143424aa18432082c7da4a0f951e2efc5444a0b82c2128a4f7c4ad098a27524e2d297094526de26192b693630c8c097802b035e03e415c499d82c24f8a4bdc4c7143925666a981dc92930174440494794c2295c5508a9107f2185249fc4c5097a274234fcaa90972275a003cddf000e1a7a49ec03319c924e609782c8926f46a46e748e79846239a317c4f70a0618ba499d0c921620df4879492f9f460eec7d848e7a50e04bc47346858b1e1a12495ca7503ea2a22494c5312231249e5598b07150521ce0128873035d24965a9898292473cc480c82191be124861bf8df6923f168c4ac491d9476470a48cc5251ea5245e4d1894b0976267248ace6907ae4042484c0cd1211244e8e789f692231b7c32b490d8dc21b5c5fe4909818e203435c490581c6380c82f837f20b5149e293852b17f23dfa34cc52d0d32209a481c549103d2406148829d01fd23fe08b802a91fb0a143ad4773814e1dca3dcc5fd08d1107620e87b923ca3d7a011c01b004523e60cf81ad01a923de94a931291e7210c0fe48ef959a23b6475882502c923ae06880c9035d190e00d864291cf0a4415c48e394ea46c454448e19606177c4c148d9849a009c19286d304d219042a8820291af27742628ab291a72064101488d88a61142321c0111119137e26f86430a29232e2fa88c981ee46da463c5f50c91152e2a583768c8b19147788dbb06fe3be2322c64507160df46d946459b620e1477446418c8a190428a48c582c2129a460c63912f522f62c786d291771bd427548b9959a03fa45acafb17f522be70d8ba7214504e685e83b921d5008e0118138915b03dc23448ab8cbe19a436948a996c22c3c5dc922f134122961ba8e5908f6455c0d7409f8d721d6c04f48a38d861b442ec48a1985a123a44fc9132482423c1be9082913b1ba4692489b9fe2400244cd31d2346386c1be8e24912f2b348d5487d912e383443e8e0a912f225c8428383211d225e44b887d87020e347044021804221f483c4897870a420a44acc391d05224e2ef83b691231544732488d803a1e6a445cdd51ee60e347bd4889a69222246e5838d1ea922261c383891ba5221e03193cb1a4117de41185f70545220609c81ae90fb42141c58e0890ef087c90548758062) (ReplayFast.packedGroup 6 0x105c2d5922d0b6e2fac030831b11221a144558ac50b9d1a1633488ab0d0a2b1473c876a8f97131451446a391621a8c94386f38ad2091c2c989828d473a940b382c9012215f4039802d26324a1c299824704aa092c11d888d103200443518b030756260a351c6ff082e16dc3e5467f880e0fe454946778ac21bcc5c442438de629fa0a5c55b14e101ce94386a30cfe01cc29f89150c96092c121829f250a19dc1e8814a8d47024433f807311461a8c9439299048e22c416485df08220c8c20b848f26e61bfc1f18647117a0eb2121c29d052630a443d8242917f0b242fd919091471a8c943867f00e60f849728e58913b4a5c891488da502224a43dc265105519fe33f92491ce521de4b38cee8cff0eec43b46779e7a19dc829467b8cfe19ec13889c690ef0f0c735487185b221b6974828e8c7f08ec31f486ba502177a260c29d049512fe26084bf1451216669891fc90934a1c98c879b14a519de9928676906f121c92a4835a09e0e048194235a09e3b4c79e82351f2520c620b83f51057159ca038cee8cff19fc50a48218eb621aa3e5c0bb0cb20c9461988d9056a07ec3e58bf890334c6494386590f361b2c47347f58fea2a0a408d1b114c22acc5bf895e8feb09bc52d447194f629fc4ae8a7708e22972175ca6b14f20bac54f47d394f22a7c17789d08f770bbc59a43df8cb20f7a3b5cb5504e22ddc5b884c714191d4e5008a3905d62832338c6712049136e26d8a4b0ac22762388caa3156e2abc9be89608e0349ec3b446f38abe156c540467f938e09ac4f4467b938e09b44f046719f120834799463f83f614522fdc3070591177606488368033196400c439983720e622d6d3ab113915ee2fd87ba8ae313e4380456f8cb21d4a2b6c6590e2115ae36f890c874716bc1d145138dde4cd2253c1e1103110be19f91cc88271b7c95843b3864a20aa1ccc59d178d09f6048827c85c31b7c8c942d588b64b5a11ac53b0765088e2b584c914910666945856b1465052e81490091e6619ec7654145a71a4c640b2805c817f05440c64091a4861dac0488145017e104c0a5848f0922302c9e58235106211748cc40bf812202fc05680a9028a377c0978223029615c492b85db1bae177417092c307320ae429682a3048a4bbc2f8927b0ed2045c2484145817e09048fa80af029615c4048814505f60b540cc85da85ab05140e182fb012202fc12091f5015202b4057814b0ae219c4097839909ee06640a58571012217749d94145817e09048fa80af029615c404881450bb60bf40ccc0d10646123c09b8c0b1cc615b416a4145817e02a4056814b0ae20244338812f073214b40a282fd053a034405680a9025e47ac05783230332123c248801d185a0b569b988ec828b02442b8814b017e02b40548671025e47ac961824123ea088c05785dd0572398c0a2881122e60b549b9929485ab15bc4b482d51eba38a410a82fe85ab4e041fc842f1521088e05f80cf029615c404885dd254e4e3205fc0bf01b2104c12385df012225140a5822324660ae49e5867e817f02440a584a7017e123c1238323026e302c43b8bf90a020b5205fc5ad0ae2475c6118047094e104c28980bf1305129e11185da8733244c2bd4223844603640488247029615c41cc924b0bae092c24783230c8e302c3699209003632021ccc571044603648eb91cf0a5e44a4048924b24f615b424892270ed10b5616a823e8447052c04884a704460e62253c2550ae2129c04892872632461420991330c7e0244191896f17f1129e0a593a1012217742b882b90a92482c28992db0de615c425346f38ae21bcc408414b82961dae15f80908df3112444690b68de700b4351d2911ce6474c73746819cea33bc122414b8a7e15c404882af23ae052c1418291048a4b0c977414b81220abc29f80af0ae24ccc0a5881705fd19fe58989828c7f4dcc0b245d98bbe091a2e7ca510bb115c615e80908adb123c56682348a8b46c460b442d8a8a151c248848f0dd211fc21687d281f303e40d74513847647d2253cb21076d10564e78a8f05de29d2184c0530a76312217fc9b711ad0b4694393190106123c02e9307252e0592124c56d05fd024604882d10a260922168c2d10493052c048c091038a105412480a90ae21a04996866b094e0c2437c8bed18f206322b8c2d1265a02422b6ca6705de0ba4539442b883a3e3410b82091a160dec7d742ff93ba272c4e641ff9f1a32fc1d88d0a8173273c4f18a0909a209ac7c34091a56a09240ff85cf0172024405785710ada08848eb82451bbe47ac335848f09220bfc11e863f0a2a19fc30c842b275d0bfe5018cef04ad02e617381ff0b9e0884253824923d619ac05680a901420244247849105fe0a74148829f007e066405c8c4f08d1066605480ad091e1ba42488723117206640d188ac8b9f32440ff456b8996133c5ef41ff8ad6377c0ff82490bb64ccc91988a3150a02b40548245044e4f2c16388ef091e1244374847f11d6116c22e910e8ad709240ff82c726660bf4477442f8d461daa0ffc42f1bbe09249998a85015e02442e786f30ad647740ff88208d47133c351442f81220924999842f048247d454280af0b9e1bcc42c479782b61c8a32bcbb7099e288a124c249082a03642ed84a7844a0b4633585ce8493092c95a830f27c2129c06c8413128a30e417382490122))))) (q (q (q (ReplayFast.packedGroup 6 0x2892416cdd123ee3852032ce6303fa298c03283f48d0b1a145024821936e249a36dc56b0db61b94600481d81ea20b234fc9ef0d3d1aae35582a28aab1afc2aa48199c56082c7d948118a760faa407cb9503111e7635d88b28f371f6c294851f21751dae9518ab68e234a743884753899613244ee4711a16a111c85d46f98992132c2598a428b4f169c5b246f39e4a385c2238e1c8cef19dc58e46a38aba1732347c55d22d91a062ae84128cef46942e6403b8076397226fc6c50d961b3426f46718b1e45ca32bce27240642941c290ba812f025c41e438987122d2c6e5438986f60e246e641e786e60dd428081e68c872e641df901f124240aa1b7c36f0911030e09a80c28c1b37e479c9043108240821a1c1bb06850dc604e887a8187030c1b84607886234aa2d1c01106f1160e34385968ae3168c48f899705d2262200fc985003d10fe00e816488570ee481e43ff894e02aa1d4c43f035d0bee6398dc482cb006c0b2884285a303d4147423f901a4e420ffc60d09de181a0c4c1b91639047e08f88fe82f72c7419991f117f5007e00f8b3d05da2e320b9c5ed0b0505165b1855d16c103c6078875316ee0bb459b40f18ea60bbc1748b4881730bf43ce40619bb62b2200fc985142d001e0488007064a007c18f8061015e19ec0678323019a0b2445d805f898a223a00fc007194601849c6806319f2033c67e870b0da20c8c18f80cd01220b24325801f25b622ec682820d07fd007e65180a10d5a03c401f837b008233c41508d0d0bce203a003c00700c203349c6805d02e62aa4232805f0cd6018405c938d0086001c066805f058a018c02e81731552192c1508443019e308c00f841d0856344c243852903b21d043f689b70c1902e60038061019a4e3402e81731552017c243805f0cd601849c68043000e033402f82c500ba05cc0318aa9053a033c611928715e606341308265075a127c0b181890172131432b405f800e01849c6805f053a033402e81731552018c0a28337232e1af4959400783fe0184066823f000e4e3402e82c502f508d62028eaa82f7018406780cd11764e3403192db0122010c6118071015e49940bd83a91f1a0afc9c1823505ce491412442359022273453e84c7150505ee04880610086190c0bd41ff80c2033c066823f11760b14030938d00c6001c96d80cf0086308c0ff9341258e48a42218459046a3b3c82390451f1a4104141c03d10a508d6030938d00c60f2c41a41ff800e4b6c11f809105a2192c03080cf0086308c7c683cb0469001e03080cd000e033c45d823e803f018404880cf0086308c52991e30cee0d1412081ff151629a46c34007847e19ac11f82c500c24e3403180cf047e0a0c17d841d0cce344c2948043184610ac325809100e2001c244844307523bdc6d287410fda183434387110b2a24ca003c061271a018c067823f05060bec20e86671a2614a432f86690086308c21580af019a017402f80c70122120c23f843f07523bdc6d2873f0eb2001c2e7867b020e2162003c6c700c202bc06780431846007c12691e30ae219dc2da82750482361c003824887532f242029281111d0bee33482c502f7018405780cf0122010c611801f1092294c36391e30ae20d142da824102f6001c5074283847e01849c68063019e010c611866b05050b46982892a85072bcc0488667033a4c141e28670847f01840678145047e071c030938d00be018c24783a916ad08fe0a28061019e071c0a28061015e08fc19380910afa03349c6805d00be018c0678043091e12441d482d108fe0b2c17d816308b60c64141889f1a262f2477b86810f8a1072340c7410eda1a541794283a32a0a0a1d4c6bd0c8e22fa141c061015e4e3403180cf0086308c0b18319075207fc507423f828a018406781c700c2010c067938d00c6051405780cd00ba0aec45f86bd0d7e0b449f6818d02c60ea20a2c061047e01849c68091019e03342be868105060b24057805f00c6010c611801f028a13ac2b886bd0dde294c4738e75113e10ac124468180c21a0411fd1ef09f2051603080af019a4e3402e805f019e010c6119319250e007c164814509d61af435f88e71cea1e6c11f82448d0301849c6805f0086308c1648283019e0334943801f031a099427586bd11ce1a02141c061015e05162478061271a018c066804318464a1c164937318160a0c0a246858812280a33bc23723c512a60b084a882f73e346a083b5197d05de0bd8177035d173e4ad85cf12e209ac4c940f9805603d607a80f88c871afc424445188a2115437c45cf84e2236a121c677048516ce10b8c728b170fbc1d3415d82ba128a21fc49d087d11c62a48c3287df162c45e43ed86ae33541d642618b16163c45541a98d1e4b842d983fa833b408479c90471f5a3b3a0cac19524ce0982041c3ef07da4a040ce81a9145d01860308047250e4afc61184f901060c6e91685688107020c03092bf09f2011c9438091082e20dc12592990ad22064164408380c2011c041805f257e13e400f93190eb6308c943925508b22b7496d809100e221846b388211f8e20742b48643068a48b4365899509462d5c98382bf04960b9c47b91071f1a20442388a0e84ab0f5c1df8e6c80e7132c33d4061a50e1bcc45886a3058a0afc039802d048e095412589fb111a0a7c14e88e1064a00b498c92870122) (q (ReplayFast.packedGroup 6 0x7441fb82070fb2123c22186e907460a443fd82448747154400e805103a202b4054848f0dd211ac1ec80af03c2024415182e704820c4417e816509264a5c1d1847f0c62137c28b8419112e12d4483854503b21a6c39d8741116a1e9c3f6893d15f6156c2d39051123229da44bca17099e28f220cc091083212d40ec873b0e821c0c3d387ed116a225c5158a7709e20db486685e521a929de20f90fb10123c42515d073259243e245ac7410fda1cec3d38143083e38ec6dc88091c79225e0ec873f0eb21cec3d38091070a24f43c485c304ee46c445a4789949e433c89a8efa896b024451584b51ef6225c7be44b5867a0e1429c836d1b8e37546e181430f12073c25a4a2b81223d847b18897920e1514348869a8aa3074405680a9091e1ba439182050aa2225a4cdc7fb00d21c8a4bccc730f0249747bd8f611baa015451548af915e170c8508e19192a3d52457d0b9115e3d5a40fd0731ef638fc8a890fe83e71b1c12091f8816f092c05b82270522207c5f9822703e622c41238dc1038a02ec72282c7128a30e40e887d9117208e402783530f6e23624b3c5c304e9207e05b8dc1038a0b1c04888b10dfe091c05d8291128a30e440f822690534dbc13a481f84be0b1c0e887d9091e22e441482390ade0d4c02744038bea240205bc22710920af461c824705fa33bc201927d14ba071406a881f016e14042b44419a7be106460488ac86130c24520896691ff0244285483d818620f23efc7df170d2326391888d812223fc20b484d88ee2322096c84d133604b44bc429796b60a5c4468a1c917b495c45e44978d7e125a46bc8d71bb929ce05b8568945b3d141da8f4a90d3361c9ca45919e3a3d42157c659055e07e443485fe84bb228c12e43e38dee01cc42c409b87c6026a1fac3f50137026c51681a685bb02640d3859105b929be2cd938894cf136c4e78a270aba289252ec091082d149e293918294b70744036802a86d70f2c1b54a51a2a626c2527cf7f1c862e9c86b4a43a19238dc7b98ba721e528fe7a3908f1c162e9c8414a3d976e2c1c5b24a3381360eaa516c49f0759285e5118b071411285626f847e9423159c12349b1a75a26c20dbc05f036d283e5128409144520c60a8883094032e64348891293fb3cac791824f1e71272e1b18183044d15562aa85149127224c12349c7951222145da49c581f60eba461c091118603621d7c09b09360eba48cc6910bca43e202fc05f0cf5146648c8f3d0a323cea471ca25099e2eea11ac23526090cb67718e0b21263d1c84690910062214a0dbc8e3036e2ac453e8aaf065a26262ad8b94930b2dac5658b050c2a2de2461d3c301a906de0db91b114f62a0412188c2828b090c0a248858ac215745d948798482251241fcde31b8a3de46ff47fb835e03d4438414b8486136c3b581b50ff61dc43b38a6f02aa052a354c6a9107e21e425d888492e7249c4b7ca8f099e273a4b3c4b917e1257691c8c730b8d256e8138c731e7908f611e824492a70f1481348c18c6e2302451c8a326bd254670d83bf1c25078e0f18f330a3e40924a3c839094524ee81f8495209924de26984d709b22f0a2aac6bd0aa9236646c9295149212dc51f422383324a2c1114907a4ea293c2628bfe861329045224211a51e254a03ec715001601f2107c20f061107ae10881ea87130e247ae450b9792142a46cc4c511b121c604c88708db7138c36d48f5857a001a476c0911275216e048885a9177024448348a5812223d2216c5070859218e03188a48d3715ac59f469981a223b204fc081013d0c262e183088bfb1a6c34c45ef83aa218a2e9c52d0bdd089611284fb0879046e2e985fc822b046c08a802a8d031b8434042cd859a405a26fc6bd09bd08e611c88ba90331b7c2e540a3808e24dc40c8aa10145236626788d89263270c4aa82ef13251eee5f782ef147910ee3dd843b143124ae25c8aac80cb444c2d58064924f136c267876a8fb736ac76883851d991eee25c84cf17011da639782850af510ee25b8a10844b10ec0ac87ba82f307c43b44175844a001a02ec17902ea01723cdca2f07e9146e3cd87db1eb2146c7aa492593d227e451e861514590ea623b8475075110c62188900924340946398f3a923f0b1c0a8491d85de4f6c41a4915858e001a016c02d15aa48b40a84913a06a4b9c6ff4335866a1bfa486c52903b21d043f68dc909c2415c1dc906291ff030c2474079806601e2477c43f0401239e60588328adb212411340c5a2b215b2060c973018203141ba456d8ada4f2c27b931491c30c8431e824891b7282425c8b5c91b312e45fa48d7841e08246e8408399de020a416c0c9251906160c2882c91ab3c7c6774185a3a23d440c28f74917b207c11348bb83e200aa355c7b90ba61aaa459c8b3173a12e450e48b38966132c51048ad96ca2eec1378ad89147086c10b8dca85f70bec6f9488d95a236a45d0487b838a3702437d1590ace16aa340c68109c9218657e8b0905d227f212ecf33204a08646f940f983c21c2c0e9825d03e208e407c450b8a1610245cb484990de398a41ec0d1115920de79890191be240541cf805519bd1f7e9b58bfc8f7710f421d85030f6d15b68ac93cb0ada4e9c13142c1840a0b0410045cd9c6a3ce482182191bf1169e2ad85cd0fbe2442268c4d10b4e1eec16582ed09a120d65b08bbb05de) (ReplayFast.packedGroup 6 0x151c1f3857483070364048841704fa21ec53940b783060a4405b8079044247ac04882c710ae488c97a9257058e22e40c6c7230eb60bec03740b784820c3c0c1922300f24bd492b8091058e1e0c8f5885705860af41738221038a037466d875b1912303448080b7091a10d40c688b30a4e0a2a05bc18d23c6149c1038091051622b405b8d111e9e0c0c4a8428b840e02441c481d90e761d3c3a3828b07f2101c58a8bcf16d61fdc4d3428b840e4c6c6f4892f049e1f8c0ef90be830701e416182c7057a0b9c11082fd061e02b4054824103061f64102c091082e47ac42b848f019220f20c1c0c904c6060c048841107ee47ac1029285052e0a2c5bb828d16e90a2e1fb809105162d245f28be3147226245e5428b8516133c51b4205891a139c048841101a203241fb91eb02a20ea4102845118064bfc145828d96ce2dcc5378b008517133c4f987f7129d09ce25b88e51461060e0488783082245cc064826301a20fdc8f5852710ae081c2408469030603dc391805104e6190c2d34273840e09cc7a780b723a22542139c2071e9e076439f875905161f1c13984cf16122dbc30a8b7c85170a2c2678091124a09bc4f589df0fee250a145c091051609bc5e88b310c2a2fba145c97515821fdc57b427981222684204899e82e31eb488c411b8b1e12648b5407982e201e414886a481fb07148bb88bc80f305c403c80fd0235063e6398b7b12a1046e14882c3058e0af42b680d90152089c0f0925703aa063c9118091048a09e40e286ff051a046c342823d05b6129c14585150a6623fc1f692fa8237495c1d1815127da177c46c811b128d0a3643e8a3f22160a341ec93ed02a220da146c091260226942bf922f15f613144fc4279a5ea03641139223117a2f542f7850125dd03f606c822703e207848bb8ead01760a4413c81d505860b1c15e820701221c8c14480fd051a15bc299832d1406007c2b886850c220d0c2618860865b0364048922908860cb488584df080a2ff45a68b2b148a2fec1ac89ba8a73289c5d784bb17790c665128bad09762eea17dc2c711421f62178d0e707823a6a0ced2850a3604fa0c8cb1b17c21fdc4d54171854601e40c882f1044e064442482a303c20c4417382c3058e0af410383190a3633b426f819d05f605c218cc2a306220c3c20c82a3044e495c187831101b202a40c888490a724fb493b83188a73251c46c441988b2088a1d1cf391bf2410c5d3902c85e3089c424807903c2074497a8311061e495c91182c3058e0af410381c5117a03745ea8cdb09ee14043ad8c8905e2240217dd23925a6171c7d688de833b33b40488a43033a165445642f185ce024499a86bb118a489428d8ced09be0bc45b481710122133c45642f199da0674459844312b9064615180d9048202a411381d106220c3c911917703e207cc8fc915900562fb44c388d882e34a1409f415d900612043a44079858601e20a1c8b51bf504fe37b892105f637d46398ba7203902de2218c731e9d01e616382bd016e0344064822703c2074410380af074610449e5815d049a07c439180e101ee03d415182e7048207cc8fc86cb014a17fc39785170a6648a4221848100f220fc09d813f0f023cf209fc1d916f61d0402a87ed206a40cc81786911b9104ee3ed8807115222d40188ca90976170449d40798142154403c81430d361e244b387550eae1d3c39e8de503b20cf429c8c4d1b8501e60fb8853093a07643a187410e7e1c543f6875904ea09cc20c85c500f206e419787750ef21c9c399813f032204ec094812702e227d209fc13f077e43a4178906490a73dec80290ff1e2a328487341f7870a07dc13a87570e7a076424e8f608aa3137c2a8869b0b861e266f58dd31c5a36ec6508e408d373754717932b1bd9154620c8b7b0aa2170c34d4419800201540fb90d3219a3d7c42990d483ef170c5278f61218a3bec6508ff282bb089c1d180b7058e0af406880c902ba05960e8829101ea266c122415d89ce089c20893cb015e034406481e1040e0a8c173824106220bf40ae8051003a210c0fb81650926106428c84b50dee1f6c91491ef0886116427c8a330f1222d640381d90e761e9c4548169226a404a454d02f070a4122403cf3b070a3cd225ac5190b4e48a48f7844308b213e451984b50f134e8c6fe44b596f612d43c0c3bf1e6d169e94282fb0f022dec79944198926139c2088207012205442d384190f12120491488990cae11443488c028f13051c05083f7091a110c23491ef0a2e13e4519885f03b21cec3d387890286201c44b81690fca36b244bc3bf1c55201e71d81691c051e260ec873b0f4e24f43c4880710ce05a41df906490cf0efc87048078122170c1c2892525ee1c94403913502d24182403c3bf21811e263c490e720e6201c87c4789870a1e2242fc551093a0efc6e7449d893a1a6e1df8f68893b0e141df8f5a8833127423a84188b4f139c2088091115a08142218481083211a48f7851709f228cc26f85950aa207645bd873b1c5e380c42f8e3a8aa312d46ea44df812222a225aceaf1ed63cb47bb8f41006230c220cc8c70939081627380d101920fdc0489229052e12341d4845082bb0744391820510ce03dc8ce867102b90e8e05b80ad01a2089c04884170746456412080f905450e8e1138849012202dc20b80a9015a0b1c15e80d10192))) (q (q (ReplayFast.packedGroup 6 0xa848b340ed81da23aa0c1c6c30d921a820b2c3410d81052e46b9174828709c4199413b8b360ff41ee413980fe001a09ac00701b104ce00380dc82130ef40848c58824b42c41df90a682470f1c1dd90be8243198c2e9411f816e28a208bc4870591040e8078def04323cba061c6e1068502e672b8d9b043239c2055c8431121013e02780af061e2252027c0ab009e092a055c04f0156040c06480d101720aec19b80a91bbe0a8c299824501ea0594391887110da009411e8a3b0aa902e605480ad009e02ac0818ddf003e24e447580ad1bbe02a449c82c901a2032404882a3048a466405c82b325de28bc4d88a510a020b7408b80c309ce105a08bc37304fa2232081c01f02ce0b2412580ad1bbe0a8c2999199050e1da2055c04f054602ac29f82a31bbe007c06480d123de091407a84f925de0b6439180b911d604d445f82c90dfa123a055c2a3003e02ec4fd8aff02ce091412582c9015a03449149199050a0ac415988d518661a6452886c724020302027c0ab009e040c17e824719de260a07ec55f180102ae0278103003e17ec148824705fa33bc1148945060e0c44173809101561bfc20b811706ae03f488c411785fa33bc0088013138215a4640927d0a021b4c323837881fb13dc27c83530ad2006c1008c0b057205c414540ab98724f8404881c5246a060c28084f90156302c40b87b712de052c21d80fd05e1013e081801f0bf60c1c18882fd0522024432c887b15fe091c61c89450dfe08ec08b804f0a66190415c85f10c7e100c3804117820621ec248801f0bf6091c11d8183245a0adc1838091062221ec37f85b70da607ec4a28c390cb2045c33e88d8822f0c4417e8353233610c43804103803e17ec183831105fa0a4417380ad0192034405481170a66047c1fb801f0122040c09083e31cc60414605827d091504865299285052d041673188e68207034406482a5003e0244221846901ee048494b8429082220cc081881704ba0ad447583af020a1bdc8fb8f4e820b294c1e88898820702440ce8a530cf6173c32288990cae4d2c0818927020a0a9c1e89058823f090432c81f323c647e415b82af0e5d045e12080a9015a007c2fd830706220bf414882e7022e047c91441218d321aa4097411f87ee007c048811f1cc6302c40b88e704fa06da08fc01f23de13fc49c88eb09f213dc06482a50122047c090816102660adc091827d0dfe0fd2091d1ef09fe0584028849309f202441d58123024a04ec47181390aba299c2678bbc827704e453385610abe133c6004139a09e0efc81d4125812247bc28b844308b212d43ed89730285048e8f784f90756024427f851714a619ec2e7812300ee04941218561099e09ac57b4125a5720efc71641238122173c33d816100a2051c050892708b2110c42f81d90e76037c091812502061c92091c81f077e219c13f906482430344152869911de0384605881712de0244493881f01fa10ea08fc0910d9612c413e8b56822f090405480d1019202b400f85fb060e0c44148865903e6478c8fc893903f20adc15788eb0e461cbc0b080e101f648a428b91f9014a456412680910886105c06284810122045c41f811f02420c644b7855d0a71048609d8219100d047e828903b1da23cec6508fd6822f024408b896f279209c447141178876045c429869b043607da08bc09101fa09c408b8789042a127208bc561180212dc5fb40fd812203f44b08ab513b22adc31a8aa281fb165449589dc803f0b1c00f40b7899e12dc510401f80f2130400f80fd044201e414980b7022e495c12280910f0604840578049023d048624b91bb18664bba08fc24506e2495c30284a311b1045e12280910f060a3207ec01f00f20a4c05b824501fa124492b8227048a02a46ef8049040e02442218117023e296c11c80510c9e4fb428583a308ca33b40c240fd857a03f4280828c803f007c03c80b70242088406480d1101a377c4644121803e01e414980b7044e0324068880d1bbe012405480af0e46091452d812100d207c4221882b0192081c048882d10621b2c28c8b57027d007e03c80c901a220341618293057a02dc6ef8049012202bc3918121031a155c11091eb0f06149c13e80af009202a412285df0886014408082070c0a12044e59153024606844a3801f031e3d3a00fc27d13961a9429385df015e0fdc1038257003e4bbc1658f4f03b21d043b68205027228044868912840b0244492898512621eec17786fb180104e610285950d2a04e2102c2f505e612e4575401f812227ec6198a05003e15c42cc843b198e1bec394872b0fc21ffc40c8505164d063613e80af009202a412285df0192034440681210886377c3918051040e089c52d80910eba181428d86a5027e063412b883512f222ba0c6c0210cae22649a58693121902de14e807980f219ac0c680b70495063603c80b7012247ac12287830442081497a828d015a377c15e82a3051e0a240c6428f8f721242146d257015a377c0e29177266a037497786bb17a61d6a102c07904420a3405680a9040a1242146c07901221e0c13e917301a2032405b91eb048a2fa46ef82bd054603d4391828f13f61fec09a86ab09190a2e365927c816f0c4405b427d838a02f420880dc816f01e41638221016e02443c182fd048e23540c1922d0ad2004c13e911f09d909f6048815124fa) (ReplayFast.packedGroup 6 0xb6c04882f116ca061450484c527bd0bc616d809127be211c60442e5861e0b6c172831116c90bae30e93bc85cb4f1c16dc8470122294c17882db05ca2b5c17587f7057a2c5c58742f1a6f20244178862b27b10bc6048818509964f72175c091123a22b2172c091058e294a16dc96b04de268216cc43309110b46188839a856b368405c82151cbd0abe5978b8a854f074c8d78cef1415082e05d856e80f32ba43be8bb2802f00cc01e8db6801b00341538ef4801b005c157800d02ea47ac0488c9d1daa036452e8c39128a1ed4461922d038601e402f4017855e082c006852f2232005c00891eb06aa05d46df8091193a15242ba84830cba4b2c77e83831e1e297461c89450f6a0ad438688d8856b45a43d8420b801a05d46df8eb1041614bc1aa91190022024415a80551dfa151c1bc84830ae9082e00681751b7e14bc04882070416110475e42b5801a05d46df8b331d610abe006852f2232004c0088eb123d6394c1aa81751b7e02441578f19056a081c6d3873b0e06120424392cb0aea1e0c1e18efd0a6a3c1c02a92bc856b003429783550122121c2be42af9e320034297911900220d541578efd0a8e4552157ceb1001a14bc88c8015002600448f58e5306aa05d46df8091193a0e0c787848109ce13a424388270afa15d43c182070a92369c1e18ebd0e763c1c3a383ad093e0eac02c83e5054a2202006c00d1b7e0abc72980cf1e1e0f2c78c42b3840e001a006ced51e2e3c642e1821b00e2024464e82b3070a003477e42b3803e2a2a006cf19071a00347878bf3077e3c1a157c3d71e310a9e1e88f18851f010428f821703ba48fc2dc421384323252006ceb11d7a0034109828f1dea08bc78383bf1e31084e5d38efc801b00cc787838d1d7a084c29d800d1da9089611284cf0513130c51142258f962eda108c6e91429073e0e78d2c83070f4421541138eba4bb4108875d0d5a0a8438581e103560c840d686c3033e0c7c024829d1bbe0a9c15782c7122a121433584870566060c8b3811309d60bac15a8289044a142404a917300560f8403742b58d5a1c2c379828f0e21060e3ae86ad053a0abc48a866b05660b1c150831f03062382159c70b184e0a3c69442af86420c94048831f06460b2438581e1055e089c3c192ef0d650abe10886c3033e033c27542118eba1ab410883d11a11084614e86c305421b243508091064a0c7c10887df015e133c4bf42118eba1ab41e883c5063e0c9404886c305421b2435084c3098a12f4601811d042227b450c839914990a9e10380070c790a5e28f8d8918a90a362329254846702ec09940c181824a02104c2030a060b420cec5e5190505f603b81b90dce157c1e4814281e71044248409f854618a42b74045808a3ca203dc4570a9901160488ce9008a3e0403d8fe50412379c019809f02fa06747fc83851fde03cc2a9806d061a3ff400f868904063fdc7ee82a51235082602282391f0105f60228f8102fa3fbc036855306ee4564424417d80f63f940228f81012201540be819d844206720bec4fd1ff1027e10a8fd080f705f40228f81012201ec6f3809f07164d147fc409f80f6379c04f8fd1042a0344064852b008a3e040e88ce916f631cc028805508863fbc1048ec3101a029c11f4209889a08ca04fcff5078e3fea03dc0451f0207440488ce902ea031c0678ff91fa2001c7fa83870b9216cc4d091ad0152289448481071d85011603d8175008a3fe47f2853b1fa2022c39e8705013e3fd4067807b008a3f940bece6707aa3fea04fc38718a901ee6f3809f01e605f40198053041601ec389873d01163f42079c09104123fe429686650aea151c7f7837f02f9027e0488ce9003e027c7fe8de703c20a341c580f31fc90a366f3805309f908261c5817d8c423f9202ec6650af9011602292c71ff901167e8804500b903ce7c08fd1041214a43008ce91bce00cc0ed801f0e761cf43a38705048e3f447fd91eb1ff214ec33685c30aca0914152864b0bf5027e80d8ff880bb0b9473380cf1fea0f2c7fd40459ff61a447948529008a1d7476187c50e821cfc3f687d70c1613cc1468596808b011c674844308aa111c7618ff706b603cc022800709fe01740be8765013d0a362e192db1ff104362f280e50e3a1fb46e4810d0c121b5c182428988ba10f2143c2190b8108ce1868ff680133d0c1448f9b050e41d4106907700d60024837828720ea0a2483b90131f361cec3a7874703d60ed47f182a720cd00363ea8c548013404c1448f9b1e86082483b852500121cec0458da520ba1d7476d4009851a419c14b8f4320ee14941448f9b04121d3c3a387a703be41841178c9f07c241747f180410b0a352c1198e77001200348be83eb0926079c278846b084e11cc8384297a0ee0a5c1eb8e76854f0dc417e88d4852f0a247cd824f1fc60a34833824106e10a3e295838b10150116022860485130a2470280070512087c702428d877e41da144cd2300e2007c144428b849a2122144cf43050e41d48098ba720c20e7c39f8759042e398c126896720ed0a1e1438e7707ae41da143d07723d60f4482e42858a3e08641cf83850d9d08e610f80068233377c08c4205a3964a82100c201077e0f4480f42019732256a0fbc52f239d06de1aa835709ee168a0cec52f0881063e2fc83d1077e3baa0c2c185068d063642681ae830b)) (q (ReplayFast.packedGroup 6 0x2cc0b382c314aa0244571855d0dbe070c003919515ce117422b8ae1232e09f415d82f915b62af456184d90b3649a222ec167232a2b9c048859515c5115e0dd8a5501222b8c2ae846d15b602f409983f70d0102ce325898d01222b1c5b986df16b6156c22b82bd1602460489387fd03c21f849168c33072e2d9c2cc84010166206222bc491131a2d6c53c8077012215f4003887b1bf648a445183d11c7d0f265ba816715c9096e137825b0ea20cfa01fc03f0791082601f8208888300fc3da4097807e025a00fc03f003d048601f8120847f00fc11f404f807e013a21fc03f10990ea601f83a8887b00fc40e43ff807e0ffa21ac03f087d03d601f80f4860b00fc1824261807e09820bbc03f02ed0fbe01f83ee886700fc2c54431807e2fe2217c03f129110ae01f85f6884f00fc2fe4417807e240a201c03f11d50ff601f854a87db00fc46943eb807e23ca1f4c03f10850f9e01f8862804b00fc0124181807e060210ec03f04390f8e01f882e87b300fc9f443cf807e20921dec03f10450e9e01f8cda867b00fc65940f7807e03da19cc03f10090cb601f880c864b00fc36941af807e06ba191c03f1195063601f818c864300fc376867910350c7e8db803f275217d2109c7db1d423b347688dab011e084a17ec1b924a1090e42787f4828b05141218a7485db0d1c00340ed807e03b2171c0bd02650b4e28f8810850708dc122420d85fa036a105c1490eea1dc43b0876705a60ab20f3c03f1155077e30d860f0415036e05d865901b505e60bc857a835b456452e414d807e377c1a380c7019a05320d5c3f724e20b920d3c03f014a0f840d58a5d0ce221cc23c84e7034d06ae1f081e6834b33bc3cd419f840e001c40b419d87a20ee486e41718e9e1d1c0f541139d92044c76e8ee702e236bc73e83c71dc505c612281131dba3a8c7738523078e0854771817106fe32520b8cedf0776327c770411382263b9429791ef0495053635c80f50545044e773814d1dce044c72383cf1dc608bc76f8ea31cfa2e9c6d7411382e208bc0678edf022636ba0b8cee707963b8a0a6c3bf1dc1045e0ba80d882272e9c751410da64e0cb2084c33923f1036e11b826704c607c436391b50f2e0b8a059cb770b2a2dca050c67f2295023e292851f209d023634881fe810b1d043f6819c80fb162404640598a5201f201fc03f0142016404292be80b30b1c02c408580b2028403f803f008e0214059817109f2336404780cf03561b345ab8411074e036c63483c11ac1036e01f80850142023c02c845908ca118c067820708860f5c6378c41188a0a0c63040b3807e02140d2808f0142033c23283e908c61b0c364869d19b2120446c40a180b200fc38581e1035a067c113852f0f99023e01f81ad033e021405080db0226016410386d119b202cc47f8791011e45148f740b3810a00fc22c8463088632dc6ba8d7b191a0a0c6b640a18d86067c2754059800e0c9418f8059010a06b4191809112ee19ec2628117111d021601f8085000e48a447c4085810a00fc38581e124aa089a042d101007d016602c8d0d007e14c40d6819f258e1f3202ccca3014231ec01e870b0a520164682820d03ba1d043f680b31a024b7467885e7010a11543044085814231ec22a864b014231ec3858ca300b23414106803d03ba1cec06f80b31a024b746788caf1c92179c071803f08b21d043f687450a7614a40e58323064a0c7c2708ca9259e1a1c17682c90fee233c8618735010a08b467040b38e16328c02c8d05041a028463d803d03ba1d0c38f873b0f4e179422785c10fca021e25d913880b3328c0508c7b0a5200f438585570212215439d87410e8e1e9c3f6808719e24b7468085e501ca113c2e0819d08464b3c36b810d17520162043cca3014231ec08488550e821fb43a1871f0e761e9c06f87470e1634e461080530aae14a401e8c0701c6179c65780871a02113c2e081cf0fca4b2489c819d259e1b5c0a6810d03660ef405981de810f1c2c69c8c2100a6328c0508c7b0212215439d803f0a5e14a401e8321064a116496c911b1896004421792cd19f633e4677833d010e3382084c03f25b618f2050c75d007f0424050803e82131ab4190832512fa042201fc113007d0f5623992f8867f1b9c5a8408d867e023440a43c9812215f402743c586660bda1e1c76b151d0ef64dc880123010ebe82885e7201d0e6605e81c502650e2619e85408707005c75480311ba1064e3ee87310ebe064a12dc59d04b50dce60284f725c50d661eb82b59cbe0ad41e58e90856b0ad41ac435b800a44ea15ac0ef045e3a041ad92551b420154310800f06ae0d5474e8e970026005427c84fb075646dc1ec846b06e60ad442a43738e761d0438187ed06da13c4404435b88c63a743e2835b08b23a5a1adc7410fda1d2a1acc75d1c9d01f601e8855259e01f43a140ed81da4e42077c3bf01de0f5c74440ef86b24c5a076c0ef01d90d661ac875d1e050d667b4922924ca43a422c90e10d220d4c25c87aa86a717a422f4347822624221a1c23323d1073e1a081ce865b14742dc41438372050a055c6cd01550c6608985dc861b044c3a642db864e0b6a0bdd15d02f50c160df87728607074c2ea42fb83a618fa178c1630d062342172c2db05e20b9412580af11b50bc617882e505b6092c0578a0907360bce2678b6485e3) (ReplayFast.packedGroup 6 0x12426c84d700aa4b441b68d3f0a6a0d4629683158cc60a6e0488574834f012414d8d1480170a0c0248c991909001622280050efe1e1c38187450629001602484d909aa135c1b293d3051e108420f8005001613bc278835106da0dfc3c98745034e305414d8c24834f069c02480070536081c92d8ca686cb1ebc3d487450f160c56133831502ea0a0c06785ba862b0d9c12e8c1d06ca30dc1be831486cb01242968663239e30ec60c82070082304a1a7c44d27a50a0e1a783d305050d3e0248621069e0a0a1a9c44927a50d3e1eb8d42862b0d9418b8c36851f17b4075923a8507012463583d105050a1631080488507188462841a586fa0a0c655404989b213540d2831500920a141d08c43051e440492a8c4718ce303c1cf873b0e061e9c1b48c5706ae0d5400884f706f2117c2398c62851f0c541428049051e0c5414283a11886069426a8396850b01241ba8285009247ac26b922908b20d4c1dc840d1b02361465e83bf073e357c1a7873a881b06949f587af0e8a1034662839f1b1510360d285e500920a1426a84d727ca0efc6608cb5150e08bc65843b986a60124142922908b20e848f581a509aa135c64d8c97192617941df8a87191608bc6434353850a0e841a980cf18290d4e02482852452033c02481a509aa0d4c20643a18eba012218bc4d909ae1e9211fc3bf1a65069e1e88c9a80f70f446c54049874201ec142831500e2069c6288d43190a0324024823f062e0ee469d4317834a1a4429093eb0f4e0c5a11fc07b034e0a1418a8c51190a03240688071088625dc11f41a787a2326c142831518d6012406480d100e2069c6c283b992ee18120d3c1a5062a31ac01a844b06fe069a03dc3a100e202440d2807b1a86115400f8cf7077234fc33582f88773135c26985c304362abc54d8481154501ee14281a508ae0344064807b07a2069e1428d550772069c6b1407b86fe09748a1807a87430a141d08457019e10d222bc31507a231aa21ac3d118750e86142831518a20c3e0678c2a81270254049830e86a70d4c60c439786a6311a1bac44324510a162b1828507a216fa142c1a5062a161c0258375009a0d5c26a859f06a60a121bac465001e0dd42ac4315862a0f5c2b1437588c24e921b3c4d909ae22da1a7c703045e4b446a7431587ae06941e98d43062a11543ae8c9a862b0f4c6a183151aaa08bc1e08d62862b0d3c6c583d31a86069426c875d1936331401b816d062a361422c925517ce30ea1a7c3d31a86447464d803702da447464d81a50fde361418ac71b27d50c4e23983e106ea24dc4e284e900490c3e67383a11a650bc669f838518550a3e22c8c62850b11642ac4283a2860d92133c37d06c906960d28d9284bb136426b805506fe0d9a11ec21503b506960d283d718e106961e88d49034a0efc6b442038b860a3a0d2c51123d6363c1178d571992343c2e18285019e30fa0bec00702330c3c08c40c581de43ca059c5ab0349009e42c824d004d027e0138ad1004e02cc193809f0122216411e896d15c60314572855d080e203a062c02701660c9c04f809110b208f44b68ae303121dd43938ad100ee0bf415f8abc804f027c0598327004e03140be81f990960e5c4ca8a07062202ec0038977038a21ec377839b047e10ac21a872301ea0a8c0ccc6290c3e0bec164417d86221a9c24840f184e205f2062c0b3047a02ec04f800712ee009c0cc8327018a001c05d897705ce0a0c07840c5800e45dc1fb80bb12ee02440fc8267018a166450e8a35129e09c418941f990f648a413e85df0482095a062c3270176001c8bb82f110f6099c13186c70b6a16c405280c5000e21ec91480ad012223140fc82c90c96121430993590bc215e412e8f4f23ee0d3c7798844818b02ec13385b504c6001c062887b038a25dc21a82030e460afc07b914e85e308dc17888e4847b027c0598a550176001c4bb89d1062a2a6411e83c9899e2a7a11ec007017625dc43d9229047a09f4188884b0bbe095a18ac0bb000e25dc26289d0847b274419387d305d2281c53540f38b361004908409f81e602cc193809f05ce036c05d884701e2083612580a902b606ae0a6801e82b718a430b856e813f03cc05d80b301220af4106884702b6212c1cb8311132a08a40f0824b058e02b40d581c50dde08fc07c842b013d06ae1938adf03222ba40d5934f135106ae0d589f3098a2c620d5c1270fee2d1c1058a3682b702cc42382bd01220b1c0c8815b135e133c4a7415b83722ba43ba87f902b606ac28289f3099e2c7a0d5ca1d099e2e8a0adca37099e2f92079c2c701e62b940488ae315a2156c4b680b3047a203c0a8832702b606ac24890f30b2a144c60141ab81222b8c568855b12da02cc407815b064e297427381ab0b2a03bc60183150c62493c1738b58862b0c9433c8432835725b40488ae315a2156c05986e715b6166c193880f0372172c0d587e70c021dec19782e70d4a1a5457340f395ca02445718ad10ab625b4059823d101e056c079922306ae43cc1e885c6847b2b44048840715c5056e0ba85570166024457186e712da06e41938027058e0af400f8ae5157a18042968295053e4abc400877b03120cbc423824b13ca4bc405480ad05de300c30b8315047a06840d1815b0d6d0be60488175003e15f2059c0b307920b144238a0d2706133c5bb40b3931a)))) (q (q (q (ReplayFast.packedGroup 6 0x3a540438e4c80b302f40318047019e0bc2022c01724aa0dcc1e58321019e0c2a00bc3cb002e48a4007835509ee0d5c008837908e60c8200bc3cb0c42005c0228f75045e0efc7b6404588b20c5c00b805923de13dc97984f90a2e0b6c23283cb0c421a44022822f00ce45ac8b983831d52022c0bb8c7d1e72495c13e801f22c238d489185451565011618b808d002e0b6c31083bf1b9e3da479b8241003e0114155820f1e41023622c8317002e01648f7851708ca0efc6e78ea710ea3d12045c3831d5231f47a3405987963dbc11783bf1ecd005e18b82db08ca116422183cb0c42005c11780590482007c155808b077e03bc7158ff72072083c7d9408b80b20c5c16d91ef0c420f2c221845908ca005c120801f0556067c1178517011600346d2873b0e9e1d1c1df90e9207e3ff40f58fb88117016418b82db0c420f2c221845908ca005c19d8241003e0aac0cf822f0d2201ec1df84dd1b6901ee01e80e50bca10443e28ef30e76192c3d3812080b3188423282a30c420f2c221845908ca0b6c18b91ef002e08bc28b805900f6022c08993f5034a1fc46da8745231d022e01e8c7d010e081c8bf8bda80f708bc8f78517001a03941df90e91c62422c10c8bbe80b3110c02c83bf21c9016644b8867073e1d0439f876d0fae0864019869103b61d043f6860b03fe13cc31985e300b20efc84340598c9a086434893cd077e16f42e1855b1ab63c0403d805902de1dc409e83c4802f005c78490f11ad638cc8768691073e08643a187410e7e1c7c3f6876d0fae202404684e109e618cc2f1864d20d20a440c6816f279a0bdc08585bd0b86022c0c44017802e47bc27c8517069e003487a8e3901ca08640ed8ca90e7605bc3d39093052202c414c87e521be124c8b5434f802e1a441a78db7050e3c2a1a7c5cd010d0cee0ae8a5c862f11641e5831706430efc1eb8e87045e3a3a18bc62105b6119422183cb06b20efc1eb832106760c5c72d822f1cb90c5e18b808686773a541178e8c864339341178e4a862f07b410c93cb1b3e0f846ce4315837e054a189d2bf09ee4b82185d1ef09ee4bcc27f84f90096188403192e11cb2120406382f187b20c140b0899d07f632ec46c42db8a5e151c88f829b0022120c965428f888611642328283071a43e487f80871e290a1631090f7050a110c22c846521de021c786428586aa0d5c00784f70022333c87742839c7636f40438e4281074a0404142679e96021c84a425d8d2a044a11fc2170a3e256210ec8c1130218ec4d941f384ea09dc12682da8347068c1fa41e387da07cc0fe41418dc605020d3d027077e407a0d2c5290bca4fd424a87e90fe21e9c3a2835b0849022e3bd808a833b17ec12241978066307a0c6d093211a3d1c043c03d010d04fe7308e511d3e440c0438e98824b3dac782808790aa1d0c38f873b0f4e1704043845e82434c44211411b9fda3fa42278ec081f7067409240e99e7a0f1c7994005800a4aea052c0050f91024e002870e811700143e7407b800a1ce202ac05512a6411202ac3d107964082026c1e3027d012620488a48017002c5db8a23099a2e7a005c4bf12f62e8a002c00b000a012401ac52d0a8e0c52002c0050016355414191eb07a234ba005c00505060124005803524ca34ba01ac0050016012401a82a1190d00d6002800b1962354402684531081002e02680490016199c14285bf1a7e32b41508c85006a34ec1a993cf0f5d00d602485f308b611cc1ea83130872007407d91c50c5e0de2005c07b00920a84333804d00aa022c01a84450015022e026838b192632f422985b31a0501560498048809b015421a8049009a022c0d285590cce024e22d84730919022e1418005011501360028283009a022e067850e809b0a0c0248063034a167c9c682a1043e01342e885a1069e337404540558506012402a92c7019e16fa02ac283009249946154035889a4f5c19d400b80920cec3bf87a7051e0a5463f4005801600d4002837f034a10d2002c005050a34cc1df8d42800b001401a800b034e0154049837d06fe30da049c28505e10156141804908b6198c0908091084e1e0c666839b22d500d601a8005800a0a1469d83d11b0900d614280351a8608fc141811b0092116c0058285006a069c61583170f1a1e6414187030fa2350c67b80e91a7e0484049805504ca0c2c17240558092002c14180a5043a0a1401a81a718560c5c38187d11a8603a469f852d00aa15242eb857480ab01240058283014a08742f98325094e11d415b8648806b002c14180cf031a10d401a825d00aa1c5a0c6c04908b6063413392d706be136426a84d3040e065c313857d06422eac2078b92832f065c61b8cc1042a341a133c6670091065e0cb81a7801606960678282832f01240d282a1032d069613387030efe1e4c3a2833b073e06942298c74834b0a840244197982a114c0d2418d831a0124296807a831b099c3c98745031a065c662418d84ce1e4c3a283bb031a065c65a418d809213e422d85f300160a0c052916b22e6126424d83e5043a0634274849080170a142df83d10ac500161418005009624a40244005800a002c0d38c848017002c00285bf050613649e987a90f160d9c66983651a7e033c1b48c2a86cb0124187c52d0cc64502005c0050886069c224800a834f00142df8283034e0a3c3d4878b061e) (ReplayFast.packedGroup 6 0xc1c161808901862ae2045d195024e022604882c30576059c5988a650cb62b02042c91511ea1922023c3f7009500c60428854805f015402380310fde00ba023c00f00a900c602383a2805f00bc018904708c60152018c02f008e00c479c805508ca3b3c42a820700a717340a5866b03ed00c679c80550a52011c6fc80330e821fb43a1871f0e761e9c82085e5005e110c2328c1b1d9d00be82080471bf200bc82385e51e7200cc29480311d9e0394227870900623b3c79c802f208e011c42a82070b9a052c33581f700a900c60238df91e7200c4821839f0062410c01790472082011c6fc87430f0a1d7461a90208063447402a402f80a641040238df905423b3c018844d204214c4880829f06ba0a548218e6f0112402c79c839f0a3e1d0c0f2871905960b3401790370bbe33bc007928080a7011c029814b061e1732029c08b1d9e119c029902081174104029902101164404821408b80a6408479c8531052a402c2f680471bf20e7c28f873b26ee1e9c04491ed053240da029cf390696011c639860d006a25a2023c055008e4f5402393210566022c96380528117022c23280548117022c9d2902081170d2c02a40899cde05ac14f901681072c3c2048b0c80fb1ae406380f480f705c439d406f8a0213e414d406783761b8427287bf0f6647043938637240e0e148c5406388e20a6a02fc6eb0ca5016637186dd18010146335862105f1013e2678b9a8097012c2328045030d012e022811708b20114007804b235e014402c804f0bb10166251879d0941014622c91af008a003c47f804f8106091a025c04b008a003c47f8a1125f5012e2318481090e071c9bc85db008a005c581805e808b003c0258929009e0a3492a91ef08b213e427f80af00a2001c06792fb00fe081c505805911fe144c00b804f019e4954007804b08b247bc27c84ff015e014497d8929051a001c103805911fe144c0e38481008a024402fcb69080e0fe45e28bcf134e2f4431a8b6a80b3110c02c8f65077e3dca02cc059077e436477f808721bd016678690f7010e43ba029d041208e3ce40438ece80a345ac00380cf00b201fc0b0404f80a2012c494937900a6012c49491eb015e018c8f7922914ba13dc27f845900be03240d0800f009647bc27f805302c201bc27c8929003e013c32f8669057e026c032405fa35e297402583f7003e024420184a324ce02540cf922d11aa04bc0ce824505ce0b1402f882080c702bc029800f24ae106402cc4a509461b1c04a93ed1071014e025892900a24de405788d880a3012c494801f008a013c97a81c705920714099804b23de4cd427b84ff0d7a0d0c47e404f809624a48f5875d009d01162439228806f19a419a4017802e12e408f4017816e2ec2007c067001e47bc27b92f309fe13e431080170626016472c4017806e018c00b8621008a014495c821723410146310801700c6019c01b80450bb6014c14240458bb63dec6ea888b1e7a48e410d801f151500de028800f23de145c914844300c61d7402280170c4208bc06780890482007c155808b0bca00dc7bd8eaf1baa3dac7968f2701ca00c40e6807c806f188400b8063001e1d7402280cf23de48a4221851700a2022419d8241003e0aac0458de1050601ec0198f151da63b1c01b8eba811737847218f7f21fe414c8038fcb006600da044c089001a42640b7808a811302347a590971c1e0864044408d811a3c547578dbd04ba00cc143408d811a21d46ea408d807a31f2045ce431efe43fc006821926ed0226133811280cf0574007922909020c4c13e4051801e47bc28b84f72452018c02280170c423ddc033848106c60c4c1bc8de11c76014404490ef051e2dea044c06708220572033c0450c42005c00790fd1eee018c87c922908860244033822f019e38ec00f839f04321d0405787ed136e1a7c0ff88130c960f0a033c017008a003c04886211eee018c87c922921de0c2c71d821900a7007c11a403780a6093c169400f808a005c007803680c70b6c88040379d320f34877822f0782438a007c045002e1884007844308ca0b6c01b836306263784881813f00c63abc6ea8f7f1e4e17940e5805300ce3dac11783cd1ee5019e072834101121c1c14c4063801e119422180170c4200dc189804505b60d8c6f0813f22060a0c00782db08ca110c00b8621079a0f04142822f011900de00782db08ca110c02280170c4211ac01b806700c63a6c6d18219027d018e3108017001e110c23282db08d600dc033910300c6022c1e0808da1ce43ac10c81248117188400b800f08861194235803705b6019c031822f079a43cc10c828480c736f40318e4280cf39847578f7f00c703942f284230f5e1c843464037801e11ac16d84650886005c31092bf008e018c00384ff040e022c0338e611d5e00dc1e683c11ee608bc092408b9d3e0f341e090f7045e43aa033c207010e179478a8e510072019c39d87a70846107c07084950056049404e824680cf30f4769404588e611640db40178c42005c95f9255051a011c03192db06e60c4c27b84f909fe0ddc23d84810122016418a8045045e282c03383590b860c22033c01724aa0114117862106264afc27c84ff09ee018c1bb847b0902016412a4045802e0a3492a8063257e13fc31083cb062613e427b837708f6120402c8045000e081c22183d71cba)) (q (ReplayFast.packedGroup 6 0x22c92d837b078e0d3439d90d3014b1e9c01d408b85ca101c04580451de1022e01e81d70e7e1d6413a824f008a3e9a03ac037000e025410f8265006201ac0ba8075200a0f1c0228fea80eb00dc00380950112087c13282e5080e09141038381070e01d404580451d81022e28f807101c6369439d873f01be1e9c3ac827704fe01ec6548c65259206d43cf407b8886495414f811a80eb01147f44031806e02540678007043e0994035824505ce05d410380750062400c8008f831d8a3ffc29285c30a7600f46d2823f0e761cfc06f875904fe09dc02287f702223f9a018c03702ea033c0038095043e0994035807501120b9410381c900e200c48768fbd1ae243cc7858d7f068203942f685250b0a00f46d281e90e761cfc154874f0f4e0e2439b87590462431c29e8275059e00ec2e2887f014900c601b8175019e001c04a821f04ca01ac03a8245040e147c0ec80cf000e087c39d80311e1a05c475b40318e7e1d6428f8037000e0254044821f04ca0b94067820700f6219487782750ab600c414f90f680f7038c39f87d70eb21cec3d380df0b8616140b8896704ee165c7dd82530dba12bc2f6827f09564b243f9844324aa3e8a03aced720d63e5c8368fdf007a01ec3d0406b848220aa01dd2c902d211ac24989f725c100de0228037019e05d401d405d843e02248f182e48077031407790e7076242e201bc045007600dc02e80cf0aae2bcc0448007043e033406380910a3e081c02180a900ea24cc49785c300d61cec39f81710eb21f5c44d896703a6090412686e9113e06bc181815f0b02160c502405d8aae011401d8007019e00dc10380751266017439d806a80eb0e1c1c0909b076a428a02ec0a9019e155c57980cd043e01fc06380910a3e081c03889331aba24bc2e181711136074c04582410e463bdc44f80e1007a369411f873f0c961d64246848f04ee0534221930306520cac3dd860112164b3a01bc007019e033410f807f018e010c0d4854f006e04dc1e789b0806f001c022803b019e01d41fd93ab1cb201fc10f80c71a42033c0d480cd0122147c103804301521c8c2d6834701ee0cf40d7915702be091449a873b0e7e1cf43ac870500ba00dc745802e806f0a7c17385350aae081c2e382770aca192c188919d07fa00dc2408451032101763a78387005e017449783bb02e23fd203ac00700fe155c022803b019e087c0638d2100ea0e1c017891502a101d656a85af00fe033c10f80c71a4206a423d807507b20c0c12240758086033403f80c7015216a4067821f1a42153c0d4809108e601d414f8ad50b5e1b1c29985ff1d2624b448a8151204101d624280be80bb3efc8018c5d21b900ee02280070076017403a840b000e011401d805d00ea081c1d8821f1f5214ec14b4075819e00bc067821f01120b948f1808d0482424202ec03b019e437401d8007008a087c003807f018e081c044903d0b920b941268d2121563edc08690c48077033c0638045000e00ec02e83c716da087c04482e523c60234120907a80bb01fc853802f043e022410182e51a42048a01dc0cd019e001c03f80c7008a0ed401785c307762294391821f01ee0cb407a8fa3215a3bb482a853b007a05ca01cc593076d006600c8041007239ea00cc03b1ea100160448019011a001200cc091139e01d402e8019033d01d603a82e70112091411b937909a102de92381f880eb02245048091144a273c138800700ea406c4914075812201d41888a292036022416489f11412024451286e71296273c0a187750ec2067c0f0894d143e12141444075811228240488a25139e09c4003894b054a0a741488311057e28a451382f914ce20ec0818dfb075e3b443018075231100660448a09012228944e78271011200641738245046e134430b81988033001c048801903f615dc14f89228033199c1644005941202dc002824123c6087c005c29f003d001650480bb129600140f081ef043e27c443d801f245e289c0ef80190015001650480b7017602445128b3b15d21dc43b386e704c630cc11482370b3227fc3398a21053e035451482c7000a0af4513863913e1035661986bf0ca502de06d89ff0122289459d8ae90ee21d9c12580a9048a08a43398a21016e28a42ca866f0ae618040d540b7944a2cec57487790f861b9c1cd8a23141e1392046c0bb05ce036c10684d081170cb418686b901a9022604481c301160b0c1fb8091026602f4050408b81120fdc0e18207026602f49a188fe8113023405b86d901120b14183919701162ed416182bb02ce2a245868ad303261a3a045c307232e0b1404680b70116022404882c30576059c003857d02161654089410b95622bbc2af810a8227156c0899127226207842ce819f14ad044e5308abf021701dc1368dfa81871ad440c40b7858a022c044919503860c1c8cb8337176e2ffc36a82c30576059c5598b2d131e2bc2058c481154d02360458089232a0244162934317662fec16182bb02ce15ac5578b2b131e2bb2045c0890122022c9a189ba81170b141618089232a0244003857d268626f44af89bf0b2a221495c408981124654183824b015e4a3a044d19501220b1436d84e30386022418382c30576059c046808b07ee0b8c47f408d89862ef2045d2a101861f0452f8b0f15761f8434740898986465404882c50db61014045922b00ee) (ReplayFast.packedGroup 6 0x5d4283806f0a9200d431083f7049602b408c8245135a03241b892ef085a49f4165814f05aa18bc108844304023d3c12b818f05ca01040eb87430e821c7c3b6816f05ea24940878595120903ae1e88e36807300e4123409381262f8c42384cf1469024e0c28a35012613145ee4093974246545b98185146a26ac0dc809f063a03cc2898411178202d407e8bd70252498c30a87a3163603ac04940fd813e02d42d286ef132a26ac0dc831d09722f6433c832508ea191c89188131636051c1ca40f387ee144a075c14702924d845a240e7891e003c90b40a383da0f0405140e5812208d2071c55f0e59038604e85930635037e0c181a681b7035457940d7a50205449f640d599da2454676841d01aa4a0405f40d599da001c0a893ed083a02fe44980b7815e0002058c215009500360ba80bf008a02c474f80bf000e081c3ae800d24aa05b405b40bf817e3a7c1e990bc817f42f4003820702ea43fc06790f720a6237c1c381f326de496a05bc44308b24ddc87e40b18a4a3d2201bc8e5006d019e15a8e9a80bf157416f83330d6a1942025c84700960bfc02f80910112019c25b84cf13aa02dc4ec8941139a273c24381b9080e136c01e880f0c6e19ec4da85eb0491019e02582ff00be022404889dd156e259454186e7036602c4243803d0c6e0f0c4da816f19a1017e025875307922742025c067017e132c06a869f1532012c02f803d01222abc53e86e712be06cc54482350ab6203c447800701ae29748ac8229046e29b48848149065e1abc4da40d7a4ae227206ac0bf0972132c06282d1152d03163779335000e121c3159247053a00fa05fc06713ae1fac4e884b305a22752033c4c513de24fc33c894103760bac01e86e10836276420493530f7e1e543fc89cf09b602fc033918107a2274c4e4838f0852237205fc9d9007a136c20940b78902274a055c0fd1779029e8d0821b042e3752052c8510acd008e15f802281370a7414f846880b702ac02d4087888e021a04ac6df0d1d000e001800680b31b9c02c405f8c3a017a019c033047901060208196811f070c119408b8dce050a03dc091105901d6193817a80b706541ff405787de026a024c3a90645010e00f82c8804b138c04880570122012402d84e311fe02f402183f702b206fc04a83a5004a4fb4363860700f604e406e404989c624b402440258086138c47f83f7017a02541d28159088206fc02d802500ea19e46c1860708fa141c03d407589c623fc1fb8043017a025402d81bf02b200941d2809100ea24b4045407587ee138c47f8043017a025402d8075011d02564668790811f06fc0ac802511fe0e94045c115015e0fca03ac4c311f5016e048804309c623fc1fb805b02b2061403a93ed07f60e94045892d11f61324474408b837e0094045848880f7029c03d408b888202f4098830500f501d6271804300b605643638d2b05b201d203dc1bf0302035a03ac1bf11fe02f421f844080b702442718057898a10145074043880a10242568091175900f601e8ab12686024402b804300760c440488ab51502015c1378a59007a2ac4021803b110602da02bc05b00ea06144ed805709962a7202dc03d156201d40c289db00b62a04174924d14e101d60be803a80b7016c54e831109922ae202dc2e700b6015e01e8ab1151a144c5408091156a00f4558818513b647fc3bc876f00ae10442408a95154a166c1b080f3077e0f6a02dc2e700ae2a040488ab5007a2ac455c89630372016c2ca91fb0b36104454a405b85ce00f4558803b03822ae427584810d762a944b181291502024455a86e703720cc43ba87b300ae165425b91fb15561ad42378d2a80af024455a803d15620fdc546840107322a5201ec03d098a276a025c6790de1010e55a8a8104de2964003890e807b06142618ab88077276c2678ab8806f1be41398a38806300bc025925480130fdc9f688fe8003001c0218037012a031c03f80cf019a087c132800300d60914004829d0001002604a80f70e46141c28684ff075a0eac88c849b035e11f49f6891f00a9000e06681d500f9000601b8095000e087c13280cf02ea081c0358245000200bc047800300123afc7ec8fcd1faa00f46d283c7073a1cec03d80a51f9d0026047804300123e4c7598f851f1e00f46d2839d0e763e2c3d383c700764f547c44009811e14ec02b8da500621cec806901102ca0f1c00492652011015e76983c7008a3b2a018c53b012a07246d2873b0f4e00c482583410bda1cdc2c083ad092605a4221844d24aa409a018cda50e7614ec0e48585078e01148118341185d000e04781c9209e3f5c7c8900f20923b4495285850bda1cec1c487a7206200ec221925502fd000601b8095000e087c132806b048a0b9c04481750122081c03882e50062101c001800120e63b647cc8fe10a4a369412788288003101c1c38057000201147ed4057808a3e52001c037000e0254044821f04ca0b94018840700d6091417381750122081c0e4807100ea022c28f8381070e000405f834101d617b4001825100ae00f46d2873b01be09fc140822b045a073c39b812b00b614dc3b182ac80af011475a400384ea1d543ab874f0e7a076c6d280031d75000629d824f01ce25c4565800100ae4c3411f40bf87963f0a045c09504ca0b94203808b21f23f04292824f2661022e04a826505ca))) (q (q (ReplayFast.packedGroup 6 0xde008809117fa2e0c0138a4500964b143b88767006e229c0088091004e29144fd8b4d02aa08a40d640378122009c0088a4517fa26ec02592c50eea1c9c5d9803700ee0bf415f8b2a806f004404889bb00962ecc03b8027148a06cc00b8bfb110a19540a080338c02040401f4027802e0462011c4c70cf5006e1638033058e006c15f911280370b1c00d80bb002e199c33482bf13f6008c0d0819b128a01a41d981e30632082415140238036004452e82bf0cbe19a400a801100ca16dc437805703ce100c24c824b01361e3a00dc011058e19a432f82bf1a3607f45318501003601a42b48a5d0346100a010c09124322d8200ac0890022005c31080150922039c0214015802e188400f804b0eba01149c18187002e014400a8045002208941eb80670abe01bc05c807726cd005605392b88027156c2af803c8023008400b80111d4a007a008c0370dea009c0108411002e024424284870cce19ac011835506ae13dc27c80110026005416083ab063e028c0254023806e197c24286f500420714208898304c210cc1d58023067100de01b8021049500de14e829f0109009e01081c5002e3702010c045006e012405680a9012202241ef80c9038a005c0108403025e24e437a805b004e21e40278c3324260fa421e830d0cce0a8a027c021080600dc024804f015a022404883df015204bc0e283eb0065009e02d8089006e0124056809107be02a40108403127202bc8fc867b0996121c013405b8042100c01b8049009e02b4044809107be02a449c86f5038a1b1c02d8032804300dc0578091011210440d08021053a0a4c0768245090e0b2403986cb013101ce01b8089009202441ef80af038a0324010832d01da104414e8245090e0b243918293034202b400b8701020a454c27382b705b900860398097034201cc04e8037009e012405780890822005c04886250592186414f82950c5a091404f82e50cf60414322816f0041027e17d8c32813b00dc0448411012e121c365809105920a7c14a82450133163415c4097890e00dc042c017007d01ce01b8049015e0224048802700e602142658004810b02440248089006e009c0278017069a228c0254073812201ca027c0370122406a024c0370122406c0488017010a012402780af006e025c06288e2812f024400b80850092013c4d080af144a03b404b8ba0809f005c0428049013202bc0cf81e103a200dc0448411009e262c4cc894b16760cfc09d877113461cc40628b1103f225aa027c099033e078400b808500920224208804f1436282404587710e622c4400289e2809f00dc04e80c5002e0214024808905e600dc04e80c5002e02140248411009e026404587770fc200dc04e80c507ee02442cd82e10602121c26780aa813b02640cf81e1002e02140248089082203b404b809f171e2d6c05a825a813300dc0254097820e084a042c411006e4f2c0194049808a1bda01bc017003e002411384110122005c00f829f048a16342ef82bd058e0a849e580ad03a2499400480a9015e03240e284e7077a01240bc81f102b615bc07b8a0b267e00da024c4e724ca03240e2808500921234374847f0d8a493c2508036810b0224208801707ee024424080df05ca063c12b889901de170c0b7892480ff1d7400c4063842a00ba029c20700320acc029403982e21d52019c19f0095006603f8033019a00640178f5100c6081c0ba90af03ba1cfc3ac824721620edc01c809d0d1500ce03182071ea200bc70a801f2162002429290af044e00cc5d3873f213a1d64145896680ff01fc97a9257074e38540318f51003e00248578227174e4f2c84e407f9ea202dc7a88d6727420e9c05f4063805e3d4400380b11c2901660ba802b8012007a00bc4370056016400b875d0822177c27a405981a6032c00381d301ee1ae404b8477057a2c8a00bc02b019e074c003807f01020c5420885df0196034c50580590902005c07a8eb9085e0ac4218401780c600ac0678007010210442ef805908d244640e9807f1416029400b919b05ae0a8a02cc3571305005e01584110bbe001c04081d300fe282c2738063090e1204234834b223213dc27d82bd0546021417383250b32005c096818b03a6001c040807f0056033c18a8411011202941fb8071012210ec02c832f0eea1e541c883930132156c97b930881332c944ab401783a6001c040807f019e0c5404480a500e2024400b843b00b2467c4ab401783a6001c040807f0056033c18a84110bbe022405283f702ea01c421d8017261a0874037855b01de4452037c09112aa133c4e1402b83a6001c03f8081013202742b38593133a032c0e98007010201fc01580d301ee0a9c03784a4813329740e98007019e032c06980990342057c059800f1305026600382c7000e01fc04880f324fe074c04080990d8e12a4052849111b2074c003807f0102033c069811d02a503ce218809914ba018c003807f0196034c00792f308f60dbc234862307c502660e980070196034c07b86b90132025c23b8623085d029606788b080df032c363823904d1018e14f8e7c808321ac052403593c6279c4f081bd13d10026331852d0c4200d41a8806f0a0e15242a1817505420a5402093ed022e4bd492b917322a603ec004851305aa03fc39140418cc602442be82bd052a0224150829f040e0d442a1852d00c6) (ReplayFast.packedGroup 6 0x5d4443804501a900060048001026a003406c8081048e21dc4c1804706ad000600780010012002c0258017057a31dc16380d6800302a40068005080e003c057800310b60002001c00f001600340028407009602a400183110022000617680008023133c4764001819a02f4048800b001a0014203804b01521ae407b80af0002000c022829f00c2026c04940038152000c0ba80bd001200140a6926501b608e4163802d048a0dc43c8400f8122002c0068005080e012c1fc80ad015202bc0048bc916d222ec0e2800f02ea031c176807d00220a8c932824507ce036a008c311099e2f42007c00924ae0014006809117920714005804b002e004c9e580db057a105a005c091000a081c003800d080a0fe42038089111e09f49398b6a800b001404482e4800b00240028207000e0034048808f22ee2c2c13880251765001600c824b003608a400c8ddf01120b94007800d017600249068091000a007c0f0823901ba45dc0d8801104f22c2c072800b04420234041801500f2049c1058b40803f0034004920d011202449168345002202848bb808d000228b200dc08905ca00248ac8011038a45dc02e82328033002404482e5003608e406c91770482006200dc0bb001248b4131801104823f1a00cd159002323fc006400f801a02ec90a801d046e478c47f8009038a3f1c13d8bd50e450036004800d00e20364004802f002202a40068071001e090400c85cd0096004c4448591011204241724019802200247b991eb07a20062007c009001e47ac00c801107a23dca007c089001200447a3802f015e003403885cd001e0114444400f8012495c172808d001d0046006800900c6004200bc059044d005600488688023003403880110096022400a802b0012003403880130032007c1138d3d00e2002413e9177279633d4172401580120034038804b002600642218c73071600541e890f2802b003402580710055004e932801e801f0b945348af908290036004801700320054009925508b2002400c92bf0a62014c03f800f003600840068f0d010e43ba010c00906920104123401b9cba0f5c7b94013802600560048015002f005c003821f06960acc00d80210152000c004802f02ea099403580b71ee23c8c4fe8f2b1ee600e44b34021815e002400085908037002434b4017801203aa00ac0450031004e00480d880230024017400b8b6e2172004c00900160044666400b80120c4435280098016006c125809100222974009801701920b0c00f82c705421bfc00485b70029004e005801b049602b412280d101920b0c00880910026297491685b703e203e418c82a3058e1bfc00ac42b0ade18b43ec401380360164005801b0496005c0138245045200441618adf002a004c1fb8091003e089c163856d052a0784415935300f61ef42cc81510e62096401a401b804e006c01080130986277200ec5b72429002e011801d05ce006c00983f70016479c4b2400b802e002a00ec307004e0072011c4c3002500862628012802b006c009802700960b0c010802305ce0fdc8f380148047008400d809100960b0c009802707ee00540118a0523cd008e00d80910096005c00f82950026009ca038a408043004c048801b00960b0c01382ae8037004c01380910036059c01082af0042006c0b38091004e004447b85eb140a476c00940218046004c1fb81f50041008e1388021804e006c0b3801d982e004a00dc013004e00441fb809100361b9400e808915be305c13880750eee1f84010815700be1a8c04a869112e900860088906803b009c00882c515be006c103801307ee024400e84c3004600844cb80e312e9008e0fa8b648043196c5c88ace803b008c121401b803a19ac00d401d8112024410380130db6009c00b83f7002a00740148b89028a008410280331c2100a65d28a4b0cf6055a00ecb8b18022bd41358156802b02444aa89c3174a264a009c089004e00444788015006e004401d8ab3003a004c00889bf245a2edc0f080f08027004400a803b156600dc1388013004e2b7c1fb802917990076008801500762acc01b89bf01161ddc3f0801307ee2bc400e8660807700540138011256e00dc013801115be00ec138801707ee029c33b403b8b2a00da014c59b005200762ab801a8027005401b802700222b7c1fb801d0026257c4c889bd04e215742ca8676802700dc0138015003a004c0088a7d170a157400b80910afa2d7c03b85951c7d004e0138037002a007400883f7007a09c44eb803b258a1dd43bb87f90fc22a2400989110b2a030a01ec01115be0fdc048803d0052004c4e3403d80222b7c58e86b10b32167401e8aef242a47e45a782291652291a01ec01107ee00f44c48a88807b0fdc33a401d80220fdc5598a49170e2ffc1388675067d00560138011002a292400e82c70011005601b84cf002a0076163803c802b009c0088a1315be02444f3897f0b3a0fdc1ee4009840e009c00a8017003e0a7c00482a1052a377c1258245044e15b403580d1003a1c8c03483e9007e0544517804d04261bdc0b18107122d00fe008807a803b005c00f829f0496091414a806b001215b411382bd002200749dc807a807b004404886ff004e005c05d801f053e0024122822704be0ef42b7862d044500de013801101222ff45228b8305de00dc04889bb058e0af45fd87f71655)) (q (ReplayFast.packedGroup 2 0x3842ef4005808a000405b80e90019000e000800900610006000800d0012000c06c80bb1f8e23fc11c922c800700040068009241a19640488005015202b42038405000648b48ac83f12502030400e806d04760904374899d01120f648bb8b0b148a2d34174804506d5000e000800d0176002400288ff22ee) (ReplayFast.packedGroup 0 0x300120364022800100120152001c00700060014123821f1306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27738 : (runProg 6 (evenMask 217) (s27738,get4 s27738 0) p27738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 40] [30] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h46 h72 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,Z7471,(R u1 Z3 1)⟩,⟨Z966,Z5131,Z966,Z966⟩,⟨Z2036,Z5872,Z2036,Z2036⟩,⟨Z2965,Z6812,Z2965,Z2965⟩⟩,⟨⟨(R u72 Z179 72),Z4244,(R Z7695 u118 118),(R u72 Z179 72)⟩,⟨(R Z1260 u26 26),Z5266,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2269 108),Z6126,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3164 127),Z7006,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,Z4632,Z459,Z459⟩,⟨(R u90 Z1533 90),Z5601,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2530 113),(R Z6378 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z7146,Z3317,Z3317⟩⟩,⟨⟨(R Z719 u110 110),(R Z4989 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1824,Z5746,Z1824,Z1824⟩,⟨Z2700,Z6663,Z2700,Z2700⟩,⟨Z3633,Z7299,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4054 u76 76),(R Z7524 u88 88),(R u65 Z27 65)⟩,⟨(R u92 Z1005 92),(R Z5152 u100 100),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2105,(R Z5974 u88 88),Z2105,Z2105⟩,⟨Z3005,Z6849,Z3005,Z3005⟩⟩,⟨⟨Z247,Z4354,Z7738,Z247⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5299,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R Z2342 u110 110),(R Z6174 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3226 u110 110),(R (R Z7039 u82 82) u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z507 u76 76),Z4688,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5639,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6442 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R Z7180 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5018 u76 76) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R Z5771 u100 100),Z1897,Z1897⟩,⟨(R u63 Z2821 63),Z6728,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3686,Z7354,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R Z7546 u88 88),(R u1 Z45 1)⟩,⟨(R u86 Z1110 86),Z5184,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2135,Z6030,Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z6882,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4456,Z7770,(R u79 Z343 79)⟩,⟨(R u92 Z1429 92),Z5442,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u46 Z2361 46),(R Z6223 u82 82),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u127 Z3251 127),Z7072,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4904 u76 76),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5669 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6562 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,(R (R Z7225 u82 82) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z788 79),(R Z5054 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u46 (R u38 Z1933 38) 46),Z5820,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z2871,(R Z6748 u82 82),Z2871,Z2871⟩,⟨Z3761,Z7385,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4188,Z7604,(R u65 Z117 65)⟩,⟨Z1174,Z5243,Z1174,Z1174⟩,⟨Z2171,Z6078,Z2171,Z2171⟩,⟨(R u108 Z3109 108),(R (R Z6915 u82 82) u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z406,Z4550,Z7805,Z406⟩,⟨Z1496,Z5490,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6294 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z7120,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4934 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,(R Z5714 u100 100),Z1770,Z1770⟩,⟨Z2667,(R Z6622 u118 118),Z2667,Z2667⟩,⟨Z3575,(R (R Z7263 u82 82) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z917,Z5091,Z917,Z917⟩,⟨Z2004,Z5850,Z2004,Z2004⟩,⟨Z2912,(R Z6777 u118 118),Z2912,Z2912⟩,⟨Z3829,Z7420,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R Z7491 u88 88),(R u1 Z8 1)⟩,⟨Z971,(R Z5138 u100 100),Z971,Z971⟩,⟨(R u38 Z2044 38),Z5915,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2989 u26 26),Z6830,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z201 1),Z4320,(R Z7710 u118 118),(R u1 Z201 1)⟩,⟨(R u90 Z1267 90),(R Z5273 u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6138,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3182,Z7013,Z3182,Z3182⟩⟩,⟨⟨(R Z480 u26 26),Z4640,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1539 90),Z5607,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2534 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z7152,Z3324,Z3324⟩⟩,⟨⟨(R Z723 u110 110),(R Z5001 u76 76),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1831,Z5750,Z1831,Z1831⟩,⟨(R u49 Z2719 49),(R Z6702 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R Z7310 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4072 u76 76),(R Z7530 u88 88),(R u65 Z32 65)⟩,⟨Z1023,(R Z5156 u100 100),Z1023,Z1023⟩,⟨Z2110,Z5990,Z2110,Z2110⟩,⟨(R u90 Z3009 90),Z6856,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z4362,Z7745,(R u86 (R u72 Z276 72) 86)⟩,⟨Z1356,Z5303,Z1356,Z1356⟩,⟨Z2347,(R Z6190 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R Z7046 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4704,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1620,Z5643,Z1620,Z1620⟩,⟨(R u49 Z2550 49),Z6522,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3436,(R Z7194 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z751 79),(R Z5038 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),(R Z5776 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),Z6733,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3699,(R Z7360 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4146,(R Z7554 u88 88),(R u65 Z66 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5189,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u46 Z2143 46),Z6042,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3068,Z6892,Z3068,Z3068⟩⟩,⟨⟨(R u72 Z383 72),Z4500,(R Z7780 u118 118),(R u72 Z383 72)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5460,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u46 (R u38 Z2365 38) 46),(R Z6231 u82 82),(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨(R u127 Z3256 127),(R Z7084 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4910 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5692,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6567,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3500,(R Z7245 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5060,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1937 38),Z5832,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2878,(R Z6753 u82 82),Z2878,Z2878⟩,⟨Z3765,Z7396,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4210,Z7612,(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R Z5248 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2187 u110 110),(R Z6094 u118 118),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z6946 u88 88),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4562 u100 100),Z7816,(R u1 Z424 1)⟩,⟨Z1503,Z5497,Z1503,Z1503⟩,⟨(R u108 Z2498 108),Z6318,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3274 63),Z7128,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z683,(R Z4955 u76 76),Z683,Z683⟩,⟨Z1788,Z5728,Z1788,Z1788⟩,⟨Z2671,Z6627,Z2671,Z2671⟩,⟨Z3591,(R Z7269 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z939,Z5099,Z939,Z939⟩,⟨Z2015,Z5854,Z2015,Z2015⟩,⟨(R u49 Z2927 49),Z6786,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3842,Z7447,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R (R Z7499 u88 88) u118 118),(R u65 Z19 65)⟩,⟨Z977,Z5143,Z977,Z977⟩,⟨(R u72 Z2065 72),Z5957,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2994,Z6839,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z225 65),(R Z4330 u100 100),(R Z7716 u118 118),(R u65 Z225 65)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5288,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6146,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u46 Z3194 46),Z7019,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R Z485 u26 26),Z4656,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5615 u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2538 113),Z6406,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,Z7160,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),(R Z5008 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1840 u44 44),(R Z5762 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2744 113),(R Z6710 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,(R Z7317 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4100 u76 76),(R Z7536 u88 88),(R u1 Z37 1)⟩,⟨(R Z1045 u22 22),Z5173,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2116,Z6006,Z2116,Z2116⟩,⟨Z3018,Z6862,Z3018,Z3018⟩⟩,⟨⟨Z300,Z4426,(R Z7752 u118 118),Z300⟩,⟨(R u92 Z1370 92),Z5308,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u46 Z2352 46),(R Z6199 u82 82),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u63 Z3238 63),(R Z7052 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4714,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1630,Z5651,Z1630,Z1630⟩,⟨(R u113 Z2575 113),Z6538,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R (R Z7204 u82 82) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z758,(R Z5044 u76 76),Z758,Z758⟩,⟨(R u38 Z1925 38),(R Z5782 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2847 127),Z6738,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3716,Z7370,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,Z4158,(R Z7565 u88 88),Z88⟩,⟨Z1132,Z5209,Z1132,Z1132⟩,⟨(R u46 Z2153 46),Z6063,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R Z3093 u28 28),(R Z6899 u118 118),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u72 Z394 72),Z4534,Z7786,(R u72 Z394 72)⟩,⟨Z1470,(R Z5466 u100 100),Z1470,Z1470⟩,⟨Z2401,Z6254,Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R Z7092 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z643,(R Z4916 u76 76),Z643,Z643⟩,⟨Z1736,Z5704,Z1736,Z1736⟩,⟨(R u113 Z2635 113),Z6591,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R Z7250 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5066,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u46 (R u38 Z1941 38) 46),Z5836,(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨Z2884,(R Z6757 u82 82),Z2884,Z2884⟩,⟨Z3793,(R Z7403 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z141,Z4222,Z7622,Z141⟩,⟨Z1200,Z5256,Z1200,Z1200⟩,⟨(R Z2214 u44 44),Z6099,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3138 63),(R Z6956 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4574 u100 100),Z7822,(R u65 Z440 65)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5505,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2515 49),(R Z6350 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),Z7134,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z692,(R Z4963 u76 76),Z692,Z692⟩,⟨Z1809,Z5734,Z1809,Z1809⟩,⟨Z2686,Z6641,Z2686,Z2686⟩,⟨Z3614,(R Z7275 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z949,(R Z5117 u100 100),Z949,Z949⟩,⟨Z2027,Z5863,Z2027,Z2027⟩,⟨(R u113 Z2943 113),(R Z6795 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3849,Z7454,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3934 u100 100),(R Z7519 u88 88),(R u65 Z23 65)⟩,⟨Z986,Z5147,Z986,Z986⟩,⟨Z2083,(R Z5963 u82 82),Z2083,Z2083⟩,⟨(R u90 Z3001 90),Z6845,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z237 65),Z4346,(R Z7732 u118 118),(R u65 Z237 65)⟩,⟨(R u90 Z1321 90),Z5294,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2338,(R Z6162 u118 118),Z2338,Z2338⟩,⟨Z3210,(R Z7025 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u90 Z502 90),Z4676,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5634,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6418,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,(R Z7172 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5013 u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1874 38),(R Z5766 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2806,Z6715,Z2806,Z2806⟩,⟨Z3665,Z7329,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4112 u76 76),(R Z7540 u88 88),(R u1 Z41 1)⟩,⟨(R u86 Z1052 86),Z5177,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2130,(R Z6022 u118 118),Z2130,Z2130⟩,⟨(R u63 Z3025 63),Z6868,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4440,(R Z7766 u118 118),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1393,Z5312,Z1393,Z1393⟩,⟨(R u46 (R u38 Z2357 38) 46),(R Z6207 u82 82),(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u63 Z3247 63),Z7062,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4724,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1659,Z5659,Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z6546,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,(R (R Z7208 u82 82) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z764 15),(R Z5050 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z5786 u100 100),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z2855,Z6742,Z2855,Z2855⟩,⟨Z3724,Z7376,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4176,Z7594,(R u1 Z104 1)⟩,⟨Z1151,Z5220,Z1151,Z1151⟩,⟨(R u108 Z2164 108),Z6070,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6907 u82 82),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4542,Z7797,(R (R u72 Z402 72) u88 88)⟩,⟨Z1490,(R Z5472 u100 100),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6270,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z7104,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4920 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5709 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2661,Z6604,Z2661,Z2661⟩,⟨Z3547,(R Z7256 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5070,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1977,Z5844,Z1977,Z1977⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6765 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3816,(R (R Z7409 u88 88) u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4234,Z7688,(R Z162 u8 8)⟩,⟨Z1235,Z5261,Z1235,Z1235⟩,⟨(R u108 Z2223 108),Z6110,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3153 127),Z6993,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4584 u100 100),(R Z7840 u118 118),(R u65 Z449 65)⟩,⟨(R u90 Z1527 90),Z5594,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2526 113),(R Z6366 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),Z7142,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z709,(R (R Z4981 u76 76) u100 100),Z709,Z709⟩,⟨(R Z1815 u100 100),Z5740,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2696 u100 100),(R Z6648 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3618,(R Z7282 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z960,Z5124,Z960,Z960⟩,⟨(R u38 Z2031 38),Z5868,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2955 113),(R Z6799 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3860,Z7465,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R Z7472 u118 118),(R u1 Z4 1)⟩,⟨Z967,Z5134,Z967,Z967⟩,⟨Z2038,Z5879,Z2038,Z2038⟩,⟨Z2977,(R Z6816 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4246,Z7698,(R (R Z191 u76 76) u100 100)⟩,⟨(R u90 Z1262 90),Z5267,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2271 108),Z6130,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3166 127),Z7008,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z460,Z4634,Z460,Z460⟩,⟨(R u86 Z1535 86),Z5604,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),(R Z6379 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z7149,Z3318,Z3318⟩⟩,⟨⟨(R Z720 u110 110),(R Z4991 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1825,Z5747,Z1825,Z1825⟩,⟨(R u49 Z2706 49),(R Z6666 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,Z7300,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4056 u76 76),(R Z7525 u88 88),(R u65 Z28 65)⟩,⟨Z1006,(R Z5153 u100 100),Z1006,Z1006⟩,⟨Z2107,Z5978,Z2107,Z2107⟩,⟨(R u90 Z3006 90),Z6853,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u38 Z256 38),Z4356,(R Z7739 u118 118),(R u38 Z256 38)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5300,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2343 u110 110),(R (R Z6178 u82 82) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7042 u82 82),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z512,Z4692,Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5640,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6446,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,(R Z7181 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5020 u76 76) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,(R Z5773 u100 100),Z1911,Z1911⟩,⟨(R u63 Z2824 63),(R Z6729 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3688,Z7355,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4130,(R Z7549 u88 88),(R u65 Z62 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5186,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2136,Z6031,Z2136,Z2136⟩,⟨(R u127 Z3061 127),(R Z6883 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4464,Z7773,(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5447,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u46 (R u38 Z2362 38) 46),(R (R Z6226 u82 82) u118 118),(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R u127 Z3252 127),Z7074,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4906 u76 76),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5671 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6563 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3495,(R Z7226 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R Z5055 u76 76),(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨(R u38 Z1934 38),Z5824,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2872,(R Z6749 u82 82),Z2872,Z2872⟩,⟨Z3762,(R Z7386 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4194,Z7606,(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),Z5244,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2176 108),Z6079,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3111 108),(R Z6916 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4552,(R Z7806 u118 118),(R u1 Z414 1)⟩,⟨Z1497,Z5491,Z1497,Z1497⟩,⟨Z2454,Z6298,Z2454,Z2454⟩,⟨(R u63 Z3271 63),Z7121,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4935 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1785,(R Z5715 u100 100),Z1785,Z1785⟩,⟨Z2668,(R Z6623 u118 118),Z2668,Z2668⟩,⟨Z3578,(R Z7264 u82 82),Z3578,Z3578⟩⟩,⟨⟨Z922,(R Z5092 u100 100),Z922,Z922⟩,⟨Z2006,Z5851,Z2006,Z2006⟩,⟨(R u49 Z2917 49),(R Z6779 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3830,Z7422,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R Z7494 u88 88),(R u1 Z9 1)⟩,⟨Z973,Z5140,Z973,Z973⟩,⟨Z2047,Z5943,Z2047,Z2047⟩,⟨(R Z2990 u26 26),Z6832,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z211 1),Z4322,Z7711,(R u1 Z211 1)⟩,⟨(R u90 Z1268 90),(R Z5274 u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6139,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3186,(R Z7014 u118 118),Z3186,Z3186⟩⟩,⟨⟨(R Z482 u26 26),Z4642,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u86 Z1541 86),(R Z5611 u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2535 113),(R (R Z6395 u88 88) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z7155,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5002 u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1834,Z5751,Z1834,Z1834⟩,⟨(R u113 Z2738 113),(R Z6703 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,(R Z7311 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4084 u76 76) u100 100),(R Z7531 u88 88),(R u65 Z34 65)⟩,⟨Z1037,Z5168,Z1037,Z1037⟩,⟨Z2112,Z5991,Z2112,Z2112⟩,⟨(R u90 Z3010 90),Z6857,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u72 Z284 72),Z4364,(R Z7746 u118 118),(R u72 Z284 72)⟩,⟨(R Z1364 u28 28),Z5305,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2349 46),(R Z6194 u82 82),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u63 Z3234 63),(R Z7047 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4708,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1621,Z5647,Z1621,Z1621⟩,⟨(R u49 Z2551 49),(R Z6526 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R Z7195 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z752 79),(R Z5039 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),(R Z5779 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6734 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,Z7361,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R (R Z7555 u88 88) u118 118),(R u65 Z68 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5190,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2144,(R Z6046 u88 88),Z2144,Z2144⟩,⟨Z3071,Z6893,Z3071,Z3071⟩⟩,⟨⟨(R u72 Z386 72),Z4508,Z7781,(R u72 Z386 72)⟩,⟨Z1447,Z5461,Z1447,Z1447⟩,⟨(R u46 (R u38 Z2366 38) 46),(R Z6238 u88 88),(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨(R u127 Z3257 127),(R Z7085 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4911 u76 76) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1712,Z5698,Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6570,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3501,(R (R Z7246 u82 82) u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5061,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u46 (R u38 Z1938 38) 46),Z5833,(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨Z2880,(R Z6754 u82 82),Z2880,Z2880⟩,⟨Z3771,(R Z7397 u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4212,Z7615,(R u65 Z129 65)⟩,⟨Z1187,Z5251,Z1187,Z1187⟩,⟨Z2189,(R Z6095 u118 118),Z2189,Z2189⟩,⟨(R u108 (R u92 Z3117 92) 108),(R Z6949 u88 88),(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4564 u100 100),(R Z7817 u118 118),(R u1 Z426 1)⟩,⟨Z1504,Z5502,Z1504,Z1504⟩,⟨(R Z2504 u110 110),Z6326,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3291 127),Z7129,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,(R (R Z4956 u76 76) u100 100),Z688,Z688⟩,⟨Z1789,Z5729,Z1789,Z1789⟩,⟨Z2678,Z6629,Z2678,Z2678⟩,⟨Z3593,(R (R Z7270 u82 82) u118 118),Z3593,Z3593⟩⟩,⟨⟨Z940,Z5100,Z940,Z940⟩,⟨Z2016,Z5859,Z2016,Z2016⟩,⟨(R u49 Z2930 49),Z6790,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3843,Z7450,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R Z7500 u88 88),(R u65 Z20 65)⟩,⟨Z980,Z5144,Z980,Z980⟩,⟨(R u72 Z2066 72),Z5958,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u90 Z2995 90),Z6840,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4332 u100 100),Z7717,(R u65 Z226 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5289,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2295,Z6147,Z2295,Z2295⟩,⟨Z3195,(R Z7020 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z491 90),Z4658,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u86 Z1546 86),Z5626,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2539 113),Z6410,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3352,Z7162,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z735 15),(R Z5009 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1844 u44 44),(R Z5763 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2745 113),(R Z6711 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R (R Z7318 u88 88) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4104 u76 76),(R (R Z7537 u88 88) u118 118),(R u1 Z38 1)⟩,⟨(R Z1046 u22 22),Z5174,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2121,Z6007,Z2121,Z2121⟩,⟨(R u63 Z3019 63),Z6863,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4428,Z7753,(R u15 Z314 15)⟩,⟨(R u92 Z1371 92),Z5309,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u46 (R u38 Z2353 38) 46),(R Z6202 u82 82),(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R u63 Z3239 63),(R Z7054 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4716,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1631 u28 28),Z5652,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6539,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3456,(R (R Z7205 u82 82) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),(R Z5045 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u46 (R u38 Z1926 38) 46),(R Z5783 u100 100),(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R u127 Z2849 127),Z6739,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,Z7371,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4164,(R (R Z7566 u88 88) u118 118),(R u1 Z91 1)⟩,⟨Z1133,(R Z5212 u100 100),Z1133,Z1133⟩,⟨(R u46 Z2154 46),Z6064,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6900,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u72 Z397 72),Z4536,(R Z7794 u118 118),(R u72 Z397 72)⟩,⟨Z1471,(R Z5469 u100 100),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6255,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4917 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1758,Z5705,Z1758,Z1758⟩,⟨(R u113 Z2636 113),(R Z6594 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3539,(R Z7251 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5067,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z5837,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z2885,(R Z6761 u82 82),Z2885,Z2885⟩,⟨Z3794,(R Z7404 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z149,Z4224,(R Z7630 u118 118),Z149⟩,⟨(R (R Z1203 u8 8) u22 22),Z5257,(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨(R u108 Z2217 108),(R Z6102 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3140 63),(R (R Z6957 u88 88) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4576 u100 100),(R Z7830 u118 118),(R u65 Z441 65)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5506,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2518 49),(R Z6358 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z7135 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z702,(R Z4964 u76 76),Z702,Z702⟩,⟨(R Z1812 u100 100),Z5735,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2691,Z6643,Z2691,Z2691⟩,⟨Z3615,(R (R Z7276 u82 82) u118 118),Z3615,Z3615⟩⟩,⟨⟨Z950,Z5120,Z950,Z950⟩,⟨Z2028,Z5864,Z2028,Z2028⟩,⟨(R u113 Z2946 113),(R Z6796 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3854,(R Z7459 u118 118),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3958,(R (R Z7520 u88 88) u118 118),(R u65 Z24 65)⟩,⟨Z989,(R Z5149 u100 100),Z989,Z989⟩,⟨Z2095,Z5966,Z2095,Z2095⟩,⟨Z3002,(R Z6846 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),Z4348,Z7733,(R u65 Z238 65)⟩,⟨(R u90 Z1324 90),Z5295,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2339,(R Z6163 u118 118),Z2339,Z2339⟩,⟨Z3216,(R Z7034 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z503,Z4678,Z503,Z503⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5635,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6422,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R (R Z7174 u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5015 u76 76) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1875 38),(R Z5767 u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2814 63),(R Z6717 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3680,Z7331,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4116 u76 76),(R Z7543 u88 88),(R u1 Z42 1)⟩,⟨(R u86 Z1053 86),Z5179,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2131,(R Z6023 u118 118),Z2131,Z2131⟩,⟨(R u63 Z3037 63),(R Z6872 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4448,Z7767,(R u79 (R u72 Z334 72) 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5433 u100 100),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u46 Z2358 46),(R Z6210 u82 82),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u127 Z3248 127),(R Z7066 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z567,Z4726,Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5660,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6547,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R (R Z7212 u82 82) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z765 15),(R Z5051 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1930 38),(R Z5787 u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2859,Z6745,Z2859,Z2859⟩,⟨Z3756,Z7377,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z113,Z4178,(R Z7595 u118 118),Z113⟩,⟨Z1154,Z5221,Z1154,Z1154⟩,⟨(R u108 Z2165 108),Z6072,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3100 108),(R Z6909 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4544,Z7800,(R (R u72 Z403 72) u88 88)⟩,⟨Z1491,Z5481,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6282,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),Z7106,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4922 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1762 u100 100),(R Z5710 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2664,Z6605,Z2664,Z2664⟩,⟨Z3553,(R Z7257 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R Z887 u22 22),Z5071,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1998,Z5846,Z1998,Z1998⟩,⟨(R (R Z2908 u88 88) u118 118),Z6768,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3823,Z7413,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4238,Z7689,(R Z164 u8 8)⟩,⟨Z1247,Z5262,Z1247,Z1247⟩,⟨(R u108 Z2224 108),(R Z6114 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3154 127),Z6994,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4586 u100 100),Z7841,(R u65 Z450 65)⟩,⟨(R u86 Z1528 86),Z5595,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2527 113),(R Z6370 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),(R Z7143 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z711,(R Z4985 u76 76),Z711,Z711⟩,⟨Z1819,Z5741,Z1819,Z1819⟩,⟨(R Z2697 u100 100),Z6650,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3619,(R (R Z7290 u82 82) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z961,Z5125,Z961,Z961⟩,⟨(R u38 Z2032 38),Z5869,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2956 113),(R Z6803 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3861,(R Z7466 u118 118),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R Z7486 u118 118),(R u1 Z5 1)⟩,⟨Z969,Z5135,Z969,Z969⟩,⟨(R u38 Z2041 38),Z5883,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2986,Z6817,Z2986,Z2986⟩⟩,⟨⟨Z194,Z4250,Z7702,Z194⟩,⟨(R u90 Z1264 90),(R Z5269 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2274 108),Z6131,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3175,Z7009,Z3175,Z3175⟩⟩,⟨⟨Z470,Z4636,Z470,Z470⟩,⟨Z1536,Z5605,Z1536,Z1536⟩,⟨(R u113 Z2532 113),(R Z6390 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z7150 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u110 110),(R Z4998 u76 76),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1828,Z5748,Z1828,Z1828⟩,⟨(R u49 Z2707 49),(R Z6667 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,(R Z7307 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4062 u76 76),(R Z7528 u88 88),(R u65 Z30 65)⟩,⟨(R u92 Z1016 92),(R Z5154 u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2108,Z5979,Z2108,Z2108⟩,⟨(R u90 Z3007 90),(R Z6854 u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z4358,Z7740,(R (R Z268 u8 8) u22 22)⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨(R Z2344 u110 110),(R Z6182 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7043 u82 82),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z513 15),Z4696,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5641,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z6494,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3433,(R Z7185 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z749 79),(R Z5032 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1912,(R Z5774 u100 100),Z1912,Z1912⟩,⟨(R u63 Z2826 63),Z6730,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3691,Z7356,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4132,(R (R Z7550 u88 88) u118 118),(R u65 Z63 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5187,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u46 Z2141 46),(R Z6034 u82 82),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u127 Z3062 127),(R Z6884 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4468,(R Z7774 u118 118),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5454 u100 100),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u46 (R u38 Z2363 38) 46),(R (R Z6227 u82 82) u118 118),(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨(R u127 Z3253 127),Z7075,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4908 u76 76),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5690,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6564 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3496,(R Z7240 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z5056 u76 76),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u46 (R u38 Z1935 38) 46),Z5825,(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨Z2874,(R (R Z6750 u82 82) u88 88),Z2874,Z2874⟩,⟨Z3763,Z7387,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4196,Z7609,(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),Z5246,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2177 108),Z6090,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u92 Z3112 92),Z6929,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4558 u100 100),Z7807,(R u1 Z415 1)⟩,⟨Z1499,Z5492,Z1499,Z1499⟩,⟨(R Z2479 u44 44),Z6310,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3272 63),Z7125,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z669,(R Z4936 u76 76),Z669,Z669⟩,⟨Z1786,(R Z5716 u100 100),Z1786,Z1786⟩,⟨Z2669,(R Z6624 u118 118),Z2669,Z2669⟩,⟨Z3579,(R Z7265 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z934,Z5095,Z934,Z934⟩,⟨Z2007,Z5852,Z2007,Z2007⟩,⟨(R u49 Z2920 49),Z6784,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3831,Z7445,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7495 u88 88),(R u1 Z12 1)⟩,⟨Z974,Z5141,Z974,Z974⟩,⟨(R Z2055 u8 8),Z5954,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2991 u26 26),Z6836,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),Z4326,Z7712,(R u1 Z213 1)⟩,⟨(R u90 Z1271 90),(R Z5275 u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6142,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3188,Z7015,Z3188,Z3188⟩⟩,⟨⟨(R Z483 u26 26),Z4644,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1542,(R Z5613 u100 100),Z1542,Z1542⟩,⟨(R u113 Z2536 113),(R Z6398 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R Z7156 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),(R Z5005 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1837,Z5752,Z1837,Z1837⟩,⟨(R u113 Z2739 113),Z6706,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3645,(R Z7313 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R Z4092 u76 76),(R Z7532 u88 88),Z35⟩,⟨Z1038,Z5169,Z1038,Z1038⟩,⟨Z2113,Z5994,Z2113,Z2113⟩,⟨(R u90 Z3011 90),Z6860,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z4366,Z7748,(R u86 (R u72 Z285 72) 86)⟩,⟨(R Z1366 u28 28),Z5306,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 (R u38 Z2350 38) 46),(R Z6195 u82 82),(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R u63 Z3235 63),(R Z7050 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4710,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1628 u28 28),Z5649,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u113 Z2569 113),Z6534,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3439,(R (R Z7200 u82 82) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z754 79),(R Z5040 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1922 u102 102),(R Z5780 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),Z6735,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3704,Z7363,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4150 u100 100),(R Z7556 u88 88),(R u65 Z70 65)⟩,⟨Z1129,Z5191,Z1129,Z1129⟩,⟨Z2145,Z6050,Z2145,Z2145⟩,⟨Z3082,Z6894,Z3082,Z3082⟩⟩,⟨⟨(R u72 Z390 72),(R Z4514 u100 100),Z7784,(R u72 Z390 72)⟩,⟨Z1452,Z5462,Z1452,Z1452⟩,⟨(R u46 Z2367 46),Z6242,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u127 Z3259 127),(R Z7086 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4913 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u38 Z1723 38),Z5702,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2633 113),Z6575,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3510,(R Z7248 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5062,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u46 (R u38 Z1939 38) 46),Z5834,(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨Z2882,(R Z6755 u82 82),Z2882,Z2882⟩,⟨Z3773,(R Z7398 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4214 u100 100),(R Z7616 u118 118),(R u65 Z130 65)⟩,⟨Z1189,Z5254,Z1189,Z1189⟩,⟨(R Z2211 u44 44),(R Z6096 u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3127 63),(R Z6951 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4568 u100 100),Z7820,(R u65 Z434 65)⟩,⟨Z1510,Z5503,Z1510,Z1510⟩,⟨(R u49 Z2509 49),(R Z6342 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),Z7130,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u46 Z689 46),(R Z4959 u76 76),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1791,Z5730,Z1791,Z1791⟩,⟨Z2680,Z6630,Z2680,Z2680⟩,⟨Z3602,(R Z7271 u82 82),Z3602,Z3602⟩⟩,⟨⟨Z941,Z5101,Z941,Z941⟩,⟨Z2024,Z5860,Z2024,Z2024⟩,⟨(R u49 Z2932 49),(R Z6791 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3847,Z7452,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R Z7513 u88 88),(R u65 Z21 65)⟩,⟨Z982,Z5145,Z982,Z982⟩,⟨(R u72 Z2076 72),Z5959,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2997,Z6841,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z227 65),Z4340,(R Z7721 u118 118),(R u65 Z227 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5290,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u46 Z2300 46),Z6158,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u46 Z3196 46),Z7021,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨Z492,Z4668,Z492,Z492⟩,⟨Z1553,Z5629,Z1553,Z1553⟩,⟨(R u113 Z2540 113),Z6411,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z7170 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z737 15),(R Z5010 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R Z5764 u100 100),Z1871,Z1871⟩,⟨(R u38 Z2767 38),Z6713,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3654,Z7322,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4106 u76 76),(R Z7538 u88 88),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),Z5175,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2122,Z6018,Z2122,Z2122⟩,⟨(R u63 Z3023 63),Z6866,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4432 u100 100),Z7756,(R u15 Z320 15)⟩,⟨(R u92 Z1375 92),Z5310,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u46 Z2355 46),(R Z6203 u82 82),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u63 Z3241 63),Z7058,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4718,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u92 Z1645 92),(R Z5653 u100 100),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2594,Z6540,Z2594,Z2594⟩,⟨Z3460,(R (R Z7206 u82 82) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),(R Z5047 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1927 38),(R Z5784 u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2850 127),Z6740,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3721,Z7374,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4172,Z7590,(R u1 Z92 1)⟩,⟨Z1141,Z5215,Z1141,Z1141⟩,⟨(R u46 Z2155 46),Z6066,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6901 u82 82),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4538,Z7795,(R (R u72 Z400 72) u88 88)⟩,⟨Z1481,(R Z5470 u100 100),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6258,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R Z7094 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),(R Z4918 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5706,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2645,(R Z6595 u118 118),Z2645,Z2645⟩,⟨Z3545,(R Z7254 u82 82),Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5068,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1943 38),Z5839,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2891,(R (R Z6762 u82 82) u118 118),Z2891,Z2891⟩,⟨Z3800,(R Z7405 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z155,Z4228,Z7631,Z155⟩,⟨(R (R Z1205 u8 8) u22 22),(R Z5258 u100 100),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨(R u108 Z2218 108),(R Z6103 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3151 127),Z6963,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4578 u100 100),Z7831,(R u65 Z446 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5507,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2524 49),(R Z6362 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),Z7136,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z703,(R Z4965 u76 76),Z703,Z703⟩,⟨(R Z1813 u100 100),Z5736,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2694 u100 100),(R Z6646 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3616,(R Z7277 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z951,Z5121,Z951,Z951⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z6797 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3858,Z7461,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3962,(R Z7522 u88 88),(R u65 Z25 65)⟩,⟨(R Z995 u28 28),(R Z5150 u100 100),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2099,Z5967,Z2099,Z2099⟩,⟨Z3003,Z6847,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z239 65),Z4350,Z7734,(R u65 Z239 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5296,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2340,Z6166,Z2340,Z2340⟩,⟨(R (R Z3224 u110 110) u118 118),Z7035,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u90 Z504 90),Z4680,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5636,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6426,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R Z7177 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5016 u76 76) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1879 38),(R Z5769 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2815 63),Z6723,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3683,Z7350,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4120 u76 76),(R (R Z7544 u88 88) u118 118),(R u1 Z43 1)⟩,⟨(R u86 Z1058 86),Z5180,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2133,Z6026,Z2133,Z2133⟩,⟨(R u127 Z3050 127),Z6873,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4452,(R Z7768 u118 118),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5436,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u46 (R u38 Z2359 38) 46),(R Z6211 u82 82),(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨(R u127 Z3249 127),Z7067,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z576,Z4728,Z576,Z576⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5661,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2607 49),Z6558,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3489,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z768 15),(R Z5052 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1931 38),(R Z5788 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2860,(R Z6746 u118 118),Z2860,Z2860⟩,⟨Z3758,Z7380,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4180,Z7596,(R u65 Z115 65)⟩,⟨Z1167,Z5236,Z1167,Z1167⟩,⟨(R u108 Z2166 108),Z6074,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3105 108),(R Z6910 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4546,(R Z7801 u118 118),(R (R u72 Z404 72) u88 88)⟩,⟨Z1493,Z5485,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6286 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z7118,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4926 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1763 u102 102),(R Z5712 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2665,Z6606,Z2665,Z2665⟩,⟨Z3555,(R Z7258 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R Z888 u26 26),Z5072,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2001,Z5847,Z2001,Z2001⟩,⟨(R (R Z2909 u88 88) u118 118),Z6772,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3826,Z7415,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z165,Z4240,Z7690,Z165⟩,⟨(R Z1256 u26 26),Z5264,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R Z6999 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4588 u100 100),(R Z7842 u118 118),(R u65 Z452 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5597,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2528 113),(R Z6374 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3300 127),Z7144,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z714,(R Z4987 u76 76),Z714,Z714⟩,⟨Z1821,Z5742,Z1821,Z1821⟩,⟨(R Z2698 u100 100),Z6651,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3620,(R Z7291 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z964,Z5126,Z964,Z964⟩,⟨(R u38 Z2033 38),Z5870,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2958 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3862,Z7467,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R Z7488 u118 118),(R u1 Z6 1)⟩,⟨Z970,Z5136,Z970,Z970⟩,⟨(R u38 Z2042 38),(R Z5899 u88 88),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2988 u26 26),Z6829,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),Z4252,Z7706,(R u1 Z200 1)⟩,⟨(R u90 Z1265 90),(R Z5270 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2280 108),Z6135,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3177,Z7010,Z3177,Z3177⟩⟩,⟨⟨Z472,Z4638,Z472,Z472⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5606,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2533 113),(R Z6391 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,Z7151,Z3323,Z3323⟩⟩,⟨⟨(R Z722 u110 110),(R Z4999 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1830,Z5749,Z1830,Z1830⟩,⟨(R u49 Z2712 49),Z6670,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3641,(R Z7309 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4064 u76 76),(R (R Z7529 u88 88) u118 118),(R u65 Z31 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5155 u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2109,Z5986,Z2109,Z2109⟩,⟨Z3008,Z6855,Z3008,Z3008⟩⟩,⟨⟨(R u72 Z275 72),Z4360,Z7741,(R u72 Z275 72)⟩,⟨Z1355,Z5302,Z1355,Z1355⟩,⟨(R Z2345 u110 110),(R Z6183 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7045 u82 82),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z518 15),Z4700,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,Z5642,Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6510,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R (R Z7186 u82 82) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z750 79),(R Z5033 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),(R Z5775 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6731 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,Z7359,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4140,(R Z7551 u88 88),(R u65 Z65 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5188,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u46 Z2142 46),(R Z6035 u82 82),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u127 Z3063 127),Z6890,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u72 Z380 72),Z4496,Z7779,(R u72 Z380 72)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5457,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u46 Z2364 46),(R Z6230 u82 82),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u127 Z3254 127),(R Z7080 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,(R Z4909 u76 76),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5691,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6566,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3498,(R Z7241 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z794 79),Z5058,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1936 38),Z5828,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2875,(R Z6751 u82 82),Z2875,Z2875⟩,⟨Z3764,(R Z7395 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4204,Z7611,(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),Z5247,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2182,Z6091,Z2182,Z2182⟩,⟨(R u108 (R u92 Z3113 92) 108),Z6938,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4560 u100 100),(R Z7815 u118 118),(R u1 Z423 1)⟩,⟨Z1500,Z5493,Z1500,Z1500⟩,⟨(R u108 Z2497 108),Z6311,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3273 63),(R Z7126 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,(R Z4953 u76 76),Z671,Z671⟩,⟨Z1787,Z5725,Z1787,Z1787⟩,⟨Z2670,Z6626,Z2670,Z2670⟩,⟨Z3589,(R Z7266 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z935,Z5098,Z935,Z935⟩,⟨Z2009,Z5853,Z2009,Z2009⟩,⟨(R u49 Z2921 49),Z6785,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3832,Z7446,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R Z7498 u88 88),(R u1 Z18 1)⟩,⟨Z976,Z5142,Z976,Z976⟩,⟨Z2064,Z5955,Z2064,Z2064⟩,⟨Z2992,(R Z6837 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z221 65),Z4328,Z7715,(R u65 Z221 65)⟩,⟨Z1287,(R Z5276 u100 100),Z1287,Z1287⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6143,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3192,Z7016,Z3192,Z3192⟩⟩,⟨⟨(R Z484 u26 26),Z4648,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5614 u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2537 113),(R Z6399 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3347,Z7157,Z3347,Z3347⟩⟩,⟨⟨(R u15 Z730 15),(R Z5007 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1839 u44 44),(R Z5761 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2743 113),Z6707,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,(R Z7314 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4098 u76 76),(R Z7533 u88 88),(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),Z5170,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2115,Z5998,Z2115,Z2115⟩,⟨Z3012,(R Z6861 u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z4368,Z7751,(R u86 (R u72 Z287 72) 86)⟩,⟨(R u92 Z1369 92),Z5307,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u46 Z2351 46),(R Z6198 u82 82),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u63 Z3237 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4712,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1629 u28 28),Z5650,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2570 113),Z6535,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3446,(R (R Z7202 u82 82) u88 88),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z757 79),(R Z5041 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,(R Z5781 u100 100),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6737,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3706,Z7367,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4152 u100 100),(R (R Z7564 u88 88) u118 118),(R Z87 u82 82)⟩,⟨Z1130,Z5192,Z1130,Z1130⟩,⟨Z2146,Z6062,Z2146,Z2146⟩,⟨(R Z3092 u44 44),Z6898,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u72 Z392 72),Z4527,(R Z7785 u118 118),(R u72 Z392 72)⟩,⟨Z1465,Z5463,Z1465,Z1465⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6250,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u127 Z3260 127),(R Z7088 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4914 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1725 38),Z5703,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2634 113),Z6579,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R Z7249 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5063 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1940 38),Z5835,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2883,(R Z6756 u82 82),Z2883,Z2883⟩,⟨Z3774,(R Z7402 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z139,(R Z4216 u100 100),Z7617,Z139⟩,⟨Z1191,Z5255,Z1191,Z1191⟩,⟨(R Z2212 u44 44),Z6098,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),(R Z6952 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4572 u100 100),(R Z7821 u118 118),(R u65 Z437 65)⟩,⟨Z1516,Z5504,Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z6346,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),Z7131,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u46 Z690 46),(R Z4962 u76 76),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1808,Z5731,Z1808,Z1808⟩,⟨Z2684,Z6631,Z2684,Z2684⟩,⟨Z3613,(R Z7272 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z948,Z5116,Z948,Z948⟩,⟨Z2025,Z5861,Z2025,Z2025⟩,⟨(R u113 Z2940 113),(R Z6793 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3848,Z7453,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R Z7515 u88 88),(R u65 Z22 65)⟩,⟨Z983,Z5146,Z983,Z983⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5962 u82 82),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u90 Z2998 90),Z6842,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z232 65),Z4342,(R Z7730 u118 118),(R u65 Z232 65)⟩,⟨(R u90 Z1320 90),Z5293,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2312,Z6159,Z2312,Z2312⟩,⟨Z3199,Z7024,Z3199,Z3199⟩⟩,⟨⟨(R u90 Z495 90),Z4672,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5631,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6414,Z2541,Z2541⟩,⟨Z3359,Z7171,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),(R Z5011 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1873 38),(R Z5765 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2775 u22 22),(R Z6714 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3656,Z7325,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4108 u76 76),(R Z7539 u88 88),(R u1 Z40 1)⟩,⟨(R u86 Z1051 86),Z5176,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2125,Z6019,Z2125,Z2125⟩,⟨(R u63 Z3024 63),(R Z6867 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4438,Z7758,(R u79 (R u72 Z328 72) 79)⟩,⟨(R u92 Z1376 92),Z5311,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u46 (R u38 Z2356 38) 46),(R Z6206 u82 82),(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u63 Z3242 63),Z7061,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4720,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1656 u88 88),Z5656,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2596 49),Z6543,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3465,(R (R Z7207 u82 82) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z762 15),(R Z5048 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1928 38),(R Z5785 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2852 127),Z6741,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3722,(R Z7375 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4174,Z7591,(R u1 Z102 1)⟩,⟨Z1142,Z5218,Z1142,Z1142⟩,⟨Z2156,Z6067,Z2156,Z2156⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z6903 u82 82) u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u72 Z401 72),Z4540,(R Z7796 u118 118),(R u72 Z401 72)⟩,⟨Z1482,(R Z5471 u100 100),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6267,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z7100,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4919 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5707,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2647,Z6599,Z2647,Z2647⟩,⟨Z3546,(R (R Z7255 u82 82) u118 118),Z3546,Z3546⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5069,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u46 (R u38 Z1944 38) 46),Z5840,(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨Z2902,(R Z6763 u82 82),Z2902,Z2902⟩,⟨Z3813,(R Z7408 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z161,Z4232,(R Z7632 u118 118),Z161⟩,⟨(R (R Z1208 u8 8) u22 22),Z5260,(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨(R u108 Z2219 108),Z6106,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3152 127),Z6970,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4580 u100 100),(R Z7832 u118 118),(R u65 Z447 65)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5508,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),(R Z6363 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),Z7138,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z705,(R Z4980 u76 76),Z705,Z705⟩,⟨(R Z1814 u100 100),Z5737,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2695,(R Z6647 u118 118),Z2695,Z2695⟩,⟨Z3617,(R (R Z7281 u82 82) u118 118),Z3617,Z3617⟩⟩,⟨⟨Z953,Z5123,Z953,Z953⟩,⟨Z2030,Z5866,Z2030,Z2030⟩,⟨(R u113 Z2953 113),(R Z6798 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3859,Z7462,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4052 u76 76),(R Z7523 u88 88),(R u65 Z26 65)⟩,⟨(R u92 Z1004 92),(R Z5151 u100 100),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2104,Z5970,Z2104,Z2104⟩,⟨(R u90 Z3004 90),Z6848,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z244,Z4352,Z7735,Z244⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5297,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2341,(R Z6170 u82 82),Z2341,Z2341⟩,⟨(R Z3225 u118 118),(R Z7036 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u90 Z505 90),Z4684,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5637,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z6438,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R Z7178 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5017 u76 76) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1880 38),(R Z5770 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2820 63),Z6724,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3684,Z7353,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4122,(R Z7545 u88 88),(R u1 Z44 1)⟩,⟨Z1075,Z5183,Z1075,Z1075⟩,⟨Z2134,Z6027,Z2134,Z2134⟩,⟨(R u127 Z3056 127),(R Z6881 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4454,Z7769,(R u79 Z340 79)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5439,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u46 Z2360 46),(R Z6222 u82 82),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u127 Z3250 127),(R Z7068 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4732,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5668 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),Z6559,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3491,(R (R Z7214 u82 82) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z5053 u76 76),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u46 (R u38 Z1932 38) 46),Z5819,(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨Z2866,Z6747,Z2866,Z2866⟩,⟨Z3760,(R Z7381 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4184,(R Z7603 u118 118),(R u65 Z116 65)⟩,⟨Z1168,(R Z5237 u100 100),Z1168,Z1168⟩,⟨Z2170,Z6075,Z2170,Z2170⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z6914 u82 82),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4548,Z7802,(R (R u72 Z405 72) u88 88)⟩,⟨Z1495,Z5486,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6290,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z7119,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4933 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R Z5713 u100 100),Z1765,Z1765⟩,⟨Z2666,Z6607,Z2666,Z2666⟩,⟨Z3572,(R Z7262 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5089,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2002,Z5849,Z2002,Z2002⟩,⟨(R (R Z2911 u88 88) u118 118),Z6776,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3828,Z7416,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4242,Z7694,(R u72 Z173 72)⟩,⟨(R Z1259 u26 26),Z5265,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2241,Z6119,Z2241,Z2241⟩,⟨(R u127 Z3163 127),Z7001,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,Z4628,(R Z7852 u118 118),Z455⟩,⟨(R u90 Z1532 90),(R Z5598 u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2529 113),(R Z6375 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3316,Z7145,Z3316,Z3316⟩⟩,⟨⟨Z718,(R Z4988 u76 76),Z718,Z718⟩,⟨Z1822,Z5743,Z1822,Z1822⟩,⟨(R Z2699 u100 100),Z6662,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3632,(R (R Z7292 u82 82) u118 118),Z3632,Z3632⟩⟩,⟨⟨Z965,(R Z5128 u100 100),Z965,Z965⟩,⟨Z2035,Z5871,Z2035,Z2035⟩,⟨Z2961,(R Z6805 u88 88),Z2961,Z2961⟩,⟨Z3863,Z7468,Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27738 ok27738)
