import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s32637 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359023) (lf 7969759141945038684196) (lf 90117)) (node (lf 55528357437477) (lf 1135039058432458864) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 1135007169977434156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175112393) (lf 107764958773298) (lf 16175112393) (lf 16175112393))) (node (node (lf 109960827576454) (lf 3514795) (lf 1062957275339915302) (lf 109960827576454)) (node (lf 16040452263) (lf 131948911853592) (lf 16040452263) (lf 16040452263)) (node (lf 14832738501) (lf 1135030263480287284) (lf 14832738501) (lf 14832738501)) (node (lf 16175194349) (lf 1004418179181199434) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 85764860043292) (lf 972885284000301112) (lf 14161207443)) (node (lf 134702591025317) (lf 981870486713860124) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 8043708269816829296716) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 882798994580127752) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164998020239958036) (lf 981880387217866798) (lf 1062970471492714588) (lf 10478164998020239958036)) (node (lf 1548349) (lf 95661806960680) (lf 1548349) (lf 1548349)) (node (lf 1135030266232406172) (lf 107764958527508) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1958111) (lf 6936723450620822208532) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335435) (lf 3277117) (lf 882808892063973412) (lf 1335435)) (node (lf 56628540203047) (lf 810727101253877776) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 123158724673580) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 1004421476508172344) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758603403) (lf 3449251) (lf 8707691958588081111082) (lf 13758603403)) (node (lf 92487031319405306755432466) (lf 918833285130780696) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523156041) (lf 1008916280176607290) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880275) (lf 134148203995216) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 4496654376) (lf 9002956965054864048184) (lf 810733704834072708)) (node (lf 65424633258023) (lf 1134992876326191132) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509769) (lf 9298140911126400680014) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329235005) (lf 7969822176946659196936) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14832607389) (lf 102265520652346) (lf 1099008059235991632) (lf 14832607389)) (node (lf 68723839311901) (lf 918834384642424872) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 1098959680724262932) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 882806691966943252) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 7969885242734605287460) (lf 13221666949)) (node (lf 1333096278779019300) (lf 8043681215233716191248) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 50033081294923) (lf 1135026961187029036) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057823949) (lf 122608835657798) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731956871) (lf 107212047581200) (lf 1062942977796210730) (lf 9731956871)) (node (lf 31339638579221) (lf 131948912050200) (lf 31339638579221) (lf 31339638579221)) (node (lf 6107619411) (lf 927853678659469376) (lf 6107619411) (lf 6107619411)) (node (lf 1135041812513980596) (lf 1099000919389798492) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31338296188937) (lf 119857706909736) (lf 7748542341442337062972) (lf 31338296188937)) (node (lf 1515577) (lf 7896107269240841109532) (lf 1515577) (lf 1515577)) (node (lf 138003407855771) (lf 666607518017028104) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104664527069) (lf 972885280779075592) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269911) (lf 119859854393408) (lf 1269911) (lf 1269911)) (node (lf 138551150149788) (lf 1080973869248479272) (lf 138551150149788) (lf 138551150149788)) (node (lf 1990819) (lf 1004421475165995044) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 990899680093896724) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3195219) (lf 882806693174902822) (lf 1122313)) (node (lf 8633913991695749628042) (lf 1080987065535823888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 1008908583192444980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194343) (lf 129755526979692) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715081) (lf 100066497314840) (lf 9002956961756329164850) (lf 10805715081)) (node (lf 64325524299797) (lf 981897974504865816) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852417045) (lf 7896125307828606435400) (lf 7852417045) (lf 7852417045)) (node (lf 2023609) (lf 7453223270889304653832) (lf 2023609) (lf 2023609))) (node (node (lf 12550643867) (lf 109964249595948) (lf 1098987173883838534) (lf 12550643867)) (node (lf 32439015923739) (lf 1008926173768138780) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369885) (lf 122604673957896) (lf 8389369885) (lf 8389369885)) (node (lf 1007711) (lf 8707809033486695284744) (lf 1007711) (lf 1007711))) (node (node (lf 4362346513) (lf 1135019267223158860) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 837765192095219756) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 990896932522786854) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 9003074038853966594068) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 801730898994544676) (lf 155659)) (node (lf 88255274414891845003001860) (lf 918813493921251344) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 113812943986823) (lf 1080966172666970156) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 1004421476105519154) (lf 1925227) (lf 1925227))) (node (node (lf 2885902347) (lf 3178861) (lf 8707773021182350671910) (lf 2885902347)) (node (lf 16174669969) (lf 102258474057752) (lf 16174669969) (lf 16174669969)) (node (lf 1695823) (lf 123157516648502) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 1004423676739420234) (lf 1974509) (lf 1974509))) (node (node (lf 1220629) (lf 819744752848519196) (lf 7969885253729721565240) (lf 1220629)) (node (lf 134702859460757) (lf 783712100156801052) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 1008923977966075980) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 7969759126551875895304) (lf 16846315707) (lf 16846315707))) (node (node (lf 12684861595) (lf 819754099167117364) (lf 945864778902536262) (lf 12684861595)) (node (lf 68723839311931) (lf 98960341893160) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 1004411578487455764) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 9002758786880050085908) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 8117414159328276348964) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 810727101253910544) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125765) (lf 123158993141804) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792478765) (lf 1099000916973879352) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13758603397) (lf 3391869) (lf 846770193803214890) (lf 13758603397)) (node (lf 102816485367955) (lf 1135006070465789976) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523123217) (lf 1008919578711539770) (lf 44535523123217) (lf 44535523123217)) (node (lf 16309182643) (lf 990907373118521426) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838675991) (lf 107214463729704) (lf 8707854095871248138296) (lf 5838675991)) (node (lf 101717107957927) (lf 9297969746852769595420) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866687688) (lf 8855419057754612645974) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658288700) (lf 882808890184925192) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778273) (lf 981886984287633466) (lf 9003002018643323879512) (lf 778273)) (node (lf 68723570745373) (lf 102258876825640) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 1004400584444756004) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 9002839851673342902292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 1098968476817162276) (lf 4764803079)) (node (lf 58827026571307) (lf 7896125277042280857616) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233316286277107722) (lf 6715425586424339398702) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135039063399416036) (lf 13153992767) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706443) (lf 89619861864464) (lf 7969822200036403380274) (lf 13892706443)) (node (lf 64325524299827) (lf 963880277192015896) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605092909203) (lf 1135019264605519936) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023655) (lf 6789068426640514777096) (lf 2023655) (lf 2023655))) (node (node (lf 84626873552489231146975240) (lf 131952334995496) (lf 1062952873400860732) (lf 84626873552489231146975240)) (node (lf 35737953558569) (lf 7600977378459460927516) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 860278797419986952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 891787498379329544) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237135) (lf 131954482479168) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 1135019264605519912) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 860280998456541222) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 9002902902068126203924) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852209157) (lf 3424597) (lf 8707691956389057855526) (lf 40133852209157)) (node (lf 59927477723173) (lf 900805692213133336) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132727140427) (lf 963869282075672628) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943791) (lf 134153572876383) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 109964249595928) (lf 882808893406150712) (lf 1204243)) (node (lf 103916265447603) (lf 123159664312344) (lf 103916265447603) (lf 103916265447603)) (node (lf 7852498965) (lf 7896134315027861192776) (lf 7852498965) (lf 7852498965)) (node (lf 2007257) (lf 8117306057544056471560) (lf 2007257) (lf 2007257))) (node (node (lf 12550627467) (lf 117658683621420) (lf 115461874925648) (lf 12550627467)) (node (lf 103916399648923) (lf 98959536521256) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890977949) (lf 990866691188293640) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 9003074032256896827400) (lf 2105595) (lf 2105595))) (node (node (lf 123156108116112) (lf 1135020366734786638) (lf 123156108116112) (lf 123156108116112)) (node (lf 1728707) (lf 98960341893164) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 1099000915765919782) (lf 2023655) (lf 2023655)) (node (lf 3211559) (lf 6936723459416915230756) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 7305739405685070168100) (lf 1204357)) (node (lf 125355399856260) (lf 1134986279256260624) (lf 125355399856260) (lf 125355399856260)) (node (lf 118211393151111) (lf 113254932676652) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 1004406083345154104) (lf 16040960235) (lf 16040960235))) (node (node (lf 1400971) (lf 3375473) (lf 8707836071577133973542) (lf 1400971)) (node (lf 16107552912) (lf 117653515894808) (lf 16107552912) (lf 16107552912)) (node (lf 113813078204559) (lf 1008923976489680950) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 122609640030288) (lf 7852679219) (lf 7852679219))) (node (node (lf 3557007381) (lf 918823944650850332) (lf 7969903268128231079992) (lf 3557007381)) (node (lf 9002857885867424759956) (lf 85766202294300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 8855419052257054507084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 801715505831755784) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914654638229) (lf 1080971125033140276) (lf 1062960569982255178) (lf 103914654638229)) (node (lf 33539064438813) (lf 963869282075574312) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 945837291984273428) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 8117333085738890510356) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1122437) (lf 3547567) (lf 909834887874822180) (lf 1122437)) (node (lf 1035927981531652258) (lf 6715425569931664982032) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119310502125705) (lf 1080977167783411756) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722466349) (lf 1004411581171810364) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112160656195722) (lf 3359103) (lf 891820489767960618) (lf 112160656195722)) (node (lf 6863008549520194945170) (lf 123157516566552) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418129) (lf 1080987068354396218) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724936101522781798452) (lf 1099000918718709842) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12282159239) (lf 10939269160) (lf 107764756643900) (lf 12282159239)) (node (lf 135802102669479) (lf 9297996768450533867548) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 9298239994716249522262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 7969840191345168711688) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778263) (lf 109964249595968) (lf 778263) (lf 778263)) (node (lf 103916399665309) (lf 109955995140136) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925351) (lf 846766896274964516) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 846758099175309332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 6789167522324991524902) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 8043708236831480463376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455051) (lf 1008916279371300910) (lf 113813212455051) (lf 113813212455051)) (node (lf 1135039063399366860) (lf 115461875032146) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1187857) (lf 123156242235408) (lf 9002857882564526833714) (lf 1187857)) (node (lf 33538930286629) (lf 1135017065582231576) (lf 33538930286629) (lf 33538930286629)) (node (lf 1089988771729391762) (lf 1080977167783411776) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 7969660047360073564168) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 98966985670700) (lf 8707836083671761879100) (lf 1269787)) (node (lf 35737953542169) (lf 9298077833243826683932) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241869901) (lf 860288693024784392) (lf 6241869901) (lf 6241869901)) (node (lf 9335178535360133824700) (lf 909801896888844296) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1826959) (lf 927851487487967304) (lf 1826959) (lf 1826959)) (node (lf 1564847) (lf 123159664312360) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 860290894061338662) (lf 2007269) (lf 2007269)) (node (lf 3490077) (lf 1098959680724140052) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926082057) (lf 3277145) (lf 846767994779959334) (lf 40134926082057)) (node (lf 1433647) (lf 2953117720) (lf 1433647) (lf 1433647)) (node (lf 1495254456089575501) (lf 9298059832039456702516) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 8855513644349823500462) (lf 972886377539240006) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422740499) (lf 117658683621400) (lf 7969840217733447778360) (lf 3422740499)) (node (lf 103915996995733) (lf 1080983764853276696) (lf 103915996995733) (lf 103915996995733)) (node (lf 65426780905495) (lf 8043744296414825070664) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105529) (lf 882796795556839432) (lf 2105529) (lf 2105529))) (node (node (lf 1286173) (lf 131952334995500) (lf 134153572876368) (lf 1286173)) (node (lf 102816351084699) (lf 109955994976296) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218701) (lf 1004392886789505044) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105535) (lf 6936714443421567451156) (lf 2105535) (lf 2105535))) (node (node (lf 352291) (lf 1080981571400237142) (lf 352291) (lf 352291)) (node (lf 918844288368394372) (lf 963869282075574316) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911015) (lf 891817740988891178) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 7969741127546529169444) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 7969822192339821985828) (lf 1204359)) (node (lf 30239724216359) (lf 7895909104260166680592) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 131948912050220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 1004411580903374904) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3506545) (lf 882806693443338282) (lf 13624369291)) (node (lf 32439284441139) (lf 123156979630104) (lf 32439284441139) (lf 32439284441139)) (node (lf 999912930287337614) (lf 963872580610555962) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 122610311200848) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 123156242333724) (lf 1062950674377605176) (lf 810733704834072708)) (node (lf 1499191) (lf 963856087935975452) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 1008923978100293710) (lf 5973401625) (lf 5973401625)) (node (lf 70926889492573) (lf 6936804508817045258248) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719763613) (lf 981884785264377910) (lf 1062968266563715152) (lf 121508719763613)) (node (lf 35738221977629) (lf 1135006070465789992) (lf 35738221977629) (lf 35738221977629)) (node (lf 1013431976714764448) (lf 990873288258060308) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162371) (lf 882803393432010772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3260743) (lf 990899681167638564) (lf 1220741)) (node (lf 31338833174565) (lf 1008908580776525840) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490495625) (lf 1080981565829988396) (lf 13490495625) (lf 13490495625)) (node (lf 110016824868412175078228012) (lf 1004423675799896124) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3154255887) (lf 3539327) (lf 1098986072627380266) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 109955995140120) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 101553901283135817486237712) (lf 963880277192015936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549861) (lf 1098997064119607384) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759301641) (lf 112161125400616) (lf 1098986073835339836) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 1080949679992602652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 105013293342740) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719037) (lf 891820487486259208) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319063) (lf 113262784528448) (lf 1319063) (lf 1319063)) (node (lf 103916332548252) (lf 138546787123240) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990891) (lf 122608701177892) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 891820488291565588) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3260753) (lf 8707628905994274553894) (lf 11208417415)) (node (lf 837765199679471754) (lf 9298122862643030704144) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410416439435) (lf 6863008549512073887796) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 122610043617368) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389081661512728584) (lf 13086556184) (lf 9002902918560800620594) (lf 10035389081661512728584)) (node (lf 64325255864357) (lf 123158993141784) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852466259) (lf 123159932780608) (lf 7852466259) (lf 7852466259)) (node (lf 2023669) (lf 6789140484234552836104) (lf 2023669) (lf 2023669))) (node (node (lf 6107389979) (lf 10939269164) (lf 108864805142598) (lf 6107389979)) (node (lf 12416639157) (lf 8855364982673246896156) (lf 12416639157) (lf 12416639157)) (node (lf 51133398229021) (lf 107761267105800) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 972852292208951304) (lf 1056879) (lf 1056879))) (node (node (lf 2214830097) (lf 927853684363739212) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705601568) (lf 131956428636200) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676933) (lf 909832139229970470) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 8707836061681529323540) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79174032212100) (lf 3490139) (lf 909834888009039910) (lf 79174032212100)) (node (lf 11142328850567594819598) (lf 109955994943512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960629963) (lf 8043744285419708792884) (lf 130306960629963) (lf 130306960629963)) (node (lf 1657386792662171728) (lf 1098987168514957382) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10403094675) (lf 15033983000) (lf 891820490707484728) (lf 10403094675)) (node (lf 103916265447589) (lf 810733698323644444) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 8855419050058031251528) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 8117315064743311228936) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164982626875818004) (lf 95668450885678) (lf 1098993770953605202) (lf 10478164982626875818004)) (node (lf 9224227824150620029098) (lf 119852807585832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520908) (lf 1004400583371014164) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056383) (lf 8117306064141126238228) (lf 2056383) (lf 2056383))) (node (node (lf 1400995) (lf 1135026963804553306) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 837769590141796396) (lf 1630279) (lf 1630279)) (node (lf 1974503) (lf 972870984376451114) (lf 1974503) (lf 1974503)) (node (lf 3326251) (lf 6789167521225479897124) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 6789203550022498926628) (lf 155653)) (node (lf 88253503491431971867082756) (lf 79167521751056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 102258876825644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876169) (lf 107764085678130) (lf 1876169) (lf 1876169))) (node (node (lf 109960827576452) (lf 3162467) (lf 1098986072358944806) (lf 109960827576452)) (node (lf 131403384971407) (lf 138546786926616) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480325) (lf 1008908583326662710) (lf 15906480325) (lf 15906480325)) (node (lf 16175194349) (lf 972888576562495562) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013756563) (lf 89620667007004) (lf 990899682509815864) (lf 12013756563)) (node (lf 134702591025301) (lf 123155771621404) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 1008919579919499340) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 7305676339897124077576) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361557) (lf 123156980588590) (lf 1098999268511744092) (lf 10537361557)) (node (lf 35738222026805) (lf 900815587817930792) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 107762072412180) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 882796796362145812) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3350935) (lf 7453331372673524531236) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 819734300642836496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 1080973869248479276) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 990893079467360312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537279621) (lf 3187075) (lf 882808892466626602) (lf 10537279621)) (node (lf 102816619602099) (lf 963869282075574296) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843434573) (lf 8855337977568157040698) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880243) (lf 134155384815696) (lf 16577880243) (lf 16577880243))) (node (node (lf 98966516703364) (lf 13086588968) (lf 8117540271112959230008) (lf 98966516703364)) (node (lf 93694038668630720082395158) (lf 6862999529118679597084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272279) (lf 1080987069696573518) (lf 15101272279) (lf 15101272279)) (node (lf 68726792364093) (lf 8117396129536604045320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939732) (lf 107214866481210) (lf 8117540285406610391122) (lf 8117414157133615939732)) (node (lf 33538661785629) (lf 123157516566568) (lf 33538661785629) (lf 33538661785629)) (node (lf 942183) (lf 1099000914557960212) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 828743700665794580) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3195211) (lf 7969903257133114802212) (lf 13221798021)) (node (lf 1333096278779019272) (lf 1008916277358034960) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 99740291233317385855918146) (lf 131956428636204) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104396091597) (lf 111063829307466) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745239183) (lf 734172510832263184) (lf 8707836073776157229098) (lf 11745239183)) (node (lf 64325255864371) (lf 138546787123224) (lf 64325255864371) (lf 64325255864371)) (node (lf 102158438020456222074355730) (lf 963882476215304256) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798679) (lf 1099008059235991647) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233353) (lf 119859854393384) (lf 8707773033276978577468) (lf 48930482233353)) (node (lf 35737953558581) (lf 1008916278163341340) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407790235) (lf 1004384089891045384) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104664527037) (lf 990899679288590344) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269903) (lf 15033720896) (lf 1269903) (lf 1269903)) (node (lf 1564735) (lf 927853678659469352) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 1004423674189283364) (lf 1597603) (lf 1597603)) (node (lf 3473689) (lf 1062957274131955732) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271623) (lf 3227987) (lf 828753596270444582) (lf 13745036271623)) (node (lf 33538124898341) (lf 1135030261064368144) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634058123378647646346) (lf 9297996781644673400884) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194319) (lf 129755526299743) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187977) (lf 102265520603160) (lf 9002983983354093436978) (lf 1187977)) (node (lf 64324987297813) (lf 123159127375896) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852499033) (lf 8043699260418551283784) (lf 7852499033) (lf 7852499033)) (node (lf 2105589) (lf 738665111048454152) (lf 2105589) (lf 2105589))) (node (node (lf 14698127515) (lf 112161125400620) (lf 111063828398154) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 1080987066341130268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788972978204) (lf 1004418174752014344) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 974959) (lf 8117540244724680163336) (lf 974959) (lf 974959))) (node (node (lf 10805813393) (lf 963883580894396494) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 123156979630124) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1004423674323501094) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 6272640672762163413028) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 9002812838871671652388) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 963849490866044944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 1135009369000722476) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 1004423675128807474) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3244397) (lf 972868784883367974) (lf 5033517067)) (node (lf 1425552) (lf 4295327768) (lf 1425552) (lf 1425552)) (node (lf 44535523139655) (lf 1080963973643763766) (lf 44535523139655) (lf 44535523139655)) (node (lf 2105585) (lf 1062972121162809418) (lf 2105585) (lf 2105585))) (node (node (lf 29139004497941) (lf 837759151358033948) (lf 8707755016679445807160) (lf 29139004497941)) (node (lf 134702322458773) (lf 810733698323677212) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 8855401037858544992332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250203) (lf 8117333079141820743688) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832345243) (lf 837768497676632116) (lf 1062958370958999622) (lf 14832345243)) (node (lf 33539064504365) (lf 900818886352863272) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843423) (lf 1004413777510744084) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 6789167512429386874900) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 8707709969688055742500) (lf 1409359877)) (node (lf 127005875364007) (lf 900799095143497744) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 1080976068271767596) (lf 13490512069) (lf 13490512069)) (node (lf 62129722662957) (lf 107764958855228) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 85771571773572) (lf 3416479) (lf 7969840210036866383914) (lf 85771571773572)) (node (lf 133603213615283) (lf 100059853537304) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843434513) (lf 8043744288718243676218) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 1004423677276291154) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 107214597963816) (lf 9003002001051137835064) (lf 5838921751)) (node (lf 101717107957911) (lf 837755296893321244) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 9298140915524447191126) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 7305757404690416893960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221207) (lf 123157785894970) (lf 9003074076237361938520) (lf 221207)) (node (lf 95507501207548606221221916) (lf 900822184887795752) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1990885) (lf 860288694903832612) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 882808890990231572) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 8117540260117842952228) (lf 4765048839)) (node (lf 32438747488267) (lf 8043699229632225706000) (lf 32438747488267) (lf 32438747488267)) (node (lf 99740291233317385788735498) (lf 6862999539014284247086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080994218402152652) (lf 13154115664) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11745222791) (lf 107212047908880) (lf 9002839868166017318962) (lf 11745222791)) (node (lf 29140480991253) (lf 981894675969933336) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605361344659) (lf 963883575726948416) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023639) (lf 6936642379230459625480) (lf 2023639) (lf 2023639))) (node (node (lf 84628054144109948558278664) (lf 138549404860456) (lf 1098981670956695612) (lf 84628054144109948558278664)) (node (lf 35737953558553) (lf 7896125283639350624284) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 747672311309844488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131196) (lf 7748524298456525225992) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564823) (lf 138549404860480) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 123159127375912) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 860285396503117862) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 7748542319452104507412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3359063) (lf 9002839861568947552294) (lf 22541666230281)) (node (lf 11068532865973856059428) (lf 918820090991050776) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162635) (lf 123157382430772) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911055) (lf 134155385471092) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 112161125400600) (lf 7305757431078695960632) (lf 1812111379)) (node (lf 101716973740197) (lf 1080981565829988376) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531287651155116114) (lf 8043708267617806041160) (lf 1531287651155116114) (lf 1531287651155116114)) (node (lf 2007225) (lf 8707601867903835865096) (lf 2007225) (lf 2007225))) (node (node (lf 14698111115) (lf 117660831105068) (lf 118760409858128) (lf 14698111115)) (node (lf 138001394393267) (lf 100059182366760) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766861) (lf 1004423672310235144) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105591) (lf 6125057704176870785044) (lf 2105591) (lf 2105591))) (node (node (lf 1335331) (lf 981902379597906006) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 900818886352863276) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892551) (lf 107764958707754) (lf 1892551) (lf 1892551)) (node (lf 3309863) (lf 882796797435887652) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 7453313358275015016484) (lf 1335429)) (node (lf 1026919682161262724) (lf 702640709660016656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489772093634) (lf 117653516058668) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 107764958822456) (lf 16846266603) (lf 16846266603))) (node (node (lf 1663115) (lf 3408241) (lf 6936777505910978658346) (lf 1663115)) (node (lf 16107552912) (lf 15032746008) (lf 16107552912) (lf 16107552912)) (node (lf 131405532717199) (lf 1008926175512969270) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986896947) (lf 118753631862864) (lf 7986896947) (lf 7986896947))) (node (node (lf 83417800140907063963435012) (lf 927831143905607708) (lf 8707773031077955321912) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 900805692213264412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 1080987069562355788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 7969795155348894924808) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682645) (lf 837769597188259894) (lf 8707836091368343273546) (lf 121506840682645)) (node (lf 68723570860077) (lf 981883680853491752) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345474265) (lf 1004418175557320724) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105585) (lf 9002776801278559600660) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 107763146031140) (lf 10000343173)) (node (lf 1035923583015338118) (lf 810727102059282448) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 1135020364117164076) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 122608163618876) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112160656146564) (lf 3383707) (lf 107763548684330) (lf 112160656146564)) (node (lf 8929061901273753084066) (lf 1080963973643681816) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843385361) (lf 1135030263882940474) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980549875) (lf 990910671653404760) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642887) (lf 13086752808) (lf 945863686504464444) (lf 14429642887)) (node (lf 100617327796375) (lf 900805692213428252) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 1080987070501879898) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180221) (lf 8117414143935113560072) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778255) (lf 112161125400640) (lf 778255) (lf 778255)) (node (lf 139100906021045) (lf 112155286831144) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990887) (lf 1004406082002976804) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 7969840197942238478356) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 6936741474914936373286) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 1008919575892967440) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129207314784459) (lf 1008919577906233390) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 122609640964178) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971784712) (lf 1080971122617221136) (lf 107764085555250) (lf 1224996691971784712)) (node (lf 33538930286613) (lf 927853678659469336) (lf 33538930286613) (lf 33538930286613)) (node (lf 1089990970752647314) (lf 981902372551442496) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 8707529810309797806088) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 100066497314860) (lf 9002983988851651575868) (lf 3959660571)) (node (lf 31339638497305) (lf 7896134290838605381660) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369947) (lf 1004403881100640264) (lf 8389369947) (lf 8389369947)) (node (lf 9445872510601273245884) (lf 7969903241739952013320) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627507527822) (lf 963880284506996808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806208975238779568160) (lf 1080981565829988392) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876165) (lf 107764958674982) (lf 1876165) (lf 1876165)) (node (lf 3522845) (lf 7969939277134040809492) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79790579942186610048679940) (lf 3359067) (lf 7969840207837843128358) (lf 79790579942186610048679940)) (node (lf 25841409253391) (lf 98959536488472) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849541) (lf 1008918478797242420) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 1004421477447696454) (lf 1974385) (lf 1974385))) (node (node (lf 3422773267) (lf 117660831105048) (lf 8117414170323392626744) (lf 3422773267)) (node (lf 134702859460787) (lf 131956428636184) (lf 134702859460787) (lf 134702859460787)) (node (lf 103366625961301253300994070) (lf 1008923977697640520) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1777849) (lf 7305658325498614562824) (lf 1777849) (lf 1777849))) (node (node (lf 33537319477269) (lf 138549404860460) (lf 972892981387001938) (lf 33537319477269)) (node (lf 138001260109995) (lf 112155286667304) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890863261) (lf 860278798225293332) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056439) (lf 882795696850501652) (lf 2056439) (lf 2056439))) (node (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 123157382332460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 909832139498405930) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 8117315080136474017828) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 8117396144929766834212) (lf 1335431)) (node (lf 56628003282983) (lf 8043483056850111528976) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466157489704943750) (lf 138546787123244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 105015709139000) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3539313) (lf 828755795293700138) (lf 13624500363)) (node (lf 92484965266054652776169490) (lf 819754091852234776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071978770998050958) (lf 123157785083962) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 129755190755408) (lf 16846332147) (lf 16846332147))) (node (node (lf 85771907383428) (lf 1080953531236483100) (lf 1098979471933440056) (lf 85771907383428)) (node (lf 31339772796967) (lf 981870486713892892) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106505241) (lf 8855401038958056620110) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926889492541) (lf 882806691161636872) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12684861589) (lf 123157517459510) (lf 1098997064119550032) (lf 12684861589)) (node (lf 68723839311925) (lf 837769590141796392) (lf 68723839311925) (lf 68723839311925)) (node (lf 9445746397716005191840) (lf 1004423673115541524) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3187075) (lf 801722102901522452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1351813) (lf 3293511) (lf 1062957275205697572) (lf 1351813)) (node (lf 22542605918217) (lf 963849490866372624) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270217) (lf 1135024762163740716) (lf 14564270217) (lf 14564270217)) (node (lf 139104396091627) (lf 1062952873400983612) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301739535) (lf 100066497421366) (lf 8707755008982864412714) (lf 5301739535)) (node (lf 1482805) (lf 112155286831128) (lf 1482805) (lf 1482805)) (node (lf 12396716465226540220432) (lf 123158724673600) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16980549813) (lf 1099000919121363032) (lf 16980549813) (lf 16980549813))) (node (node (lf 31337759285257) (lf 113260637044776) (lf 891816085681651772) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 1134992876326354972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 105015977697340) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 909834885995773960) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319055) (lf 117658683621440) (lf 1319055) (lf 1319055)) (node (lf 138551150198964) (lf 918844280247222312) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925315) (lf 1004411579561197604) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 107762072289300) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3293521) (lf 9002776811174164250662) (lf 13355901063)) (node (lf 1053944579064422562) (lf 1008926172962832400) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314768011) (lf 819754092523339828) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584210991) (lf 120959433957468) (lf 7584210991) (lf 7584210991))) (node (node (lf 1225023081257508872) (lf 10939105304) (lf 9002920932959310135346) (lf 1225023081257508872)) (node (lf 64325255864341) (lf 1080976068271767576) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973368853) (lf 1080983764853276736) (lf 5973368853) (lf 5973368853)) (node (lf 16577896665) (lf 6936714436824497684488) (lf 16577896665) (lf 16577896665))) (node (node (lf 85232590957988797898440714) (lf 4496818220) (lf 945864786552963142) (lf 85232590957988797898440714)) (node (lf 12416630964) (lf 8043744272225569259548) (lf 12416630964) (lf 12416630964)) (node (lf 68725718605853) (lf 122608700948488) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 990866690986868744) (lf 1056863) (lf 1056863))) (node (node (lf 4362346525) (lf 963882481382768716) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705568800) (lf 138553498501160) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676901) (lf 105014501179430) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 9002983966861419020308) (lf 3178789) (lf 3178789)))) (node (node (node (lf 900799099506311300) (lf 3539291) (lf 107763280248870) (lf 900799099506311300)) (node (lf 11745452199) (lf 112155286634520) (lf 11745452199) (lf 11745452199)) (node (lf 14832738507) (lf 1008923976355463220) (lf 14832738507) (lf 14832738507)) (node (lf 13577380161132323242064) (lf 1099000917913403462) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013707411) (lf 131954482479128) (lf 909834889216999480) (lf 12013707411)) (node (lf 103916265447573) (lf 85766202261532) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415315) (lf 1080987069293920328) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 8707610875103090622472) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 107214061174830) (lf 990910678431400024) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 15032746024) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197264028) (lf 828743701672427540) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2023663) (lf 9002749779680795328532) (lf 2023663) (lf 2023663))) (node (node (lf 1466531) (lf 131956429054064) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 100059853537324) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175128777) (lf 1004423674591936554) (lf 16175128777) (lf 16175128777)) (node (lf 3375405) (lf 6936741473815424745508) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 6936777502612443775012) (lf 90119)) (node (lf 88255274414894044227608610) (lf 79167790186512) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 118211393167559) (lf 918836583665713196) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974473) (lf 122608701292594) (lf 1974473) (lf 1974473))) (node (node (lf 1138699) (lf 3309923) (lf 891803991053746214) (lf 1138699)) (node (lf 131403384938639) (lf 98959536521240) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611405) (lf 900819985864589366) (lf 15906611405) (lf 15906611405)) (node (lf 1974511) (lf 1004421477716131914) (lf 1974511) (lf 1974511))) (node (node (lf 14161240211) (lf 85766403620892) (lf 1062957276547874872) (lf 14161240211)) (node (lf 103915996881045) (lf 1080949679992406044) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 9298086866831360507980) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 7453250292487068925960) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186389) (lf 1080959579020197934) (lf 1099008064604766316) (lf 103914386186389)) (node (lf 35738222026797) (lf 819754091852234792) (lf 35738222026797) (lf 35738222026797)) (node (lf 778331) (lf 122608701046804) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 747678907372978196) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3375425) (lf 846766895268331556) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 918813493921382416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 1135017065582231596) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 1004423675531460664) (lf 1941613) (lf 1941613))) (node (node (lf 13758505093) (lf 3219847) (lf 7305757423382114566186) (lf 13758505093)) (node (lf 100617462112403) (lf 123157382332440) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523155985) (lf 9298059835337991585850) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315731) (lf 972892974609006674) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 95668450738216) (lf 8707836081472738623544) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 810733699129049116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 1135030265225117774) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658419804) (lf 8707691939896383438856) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 918836589504331834) (lf 9002984000946279481426) (lf 270363)) (node (lf 68723570810925) (lf 1080963973643681832) (lf 68723570810925) (lf 68723570810925)) (node (lf 106994141370981130044981282) (lf 860278799299035172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 7969822183543728963604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3244363) (lf 972867685371740196) (lf 1105927)) (node (lf 1400875) (lf 9298059812248247402512) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 138553498501164) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104127590605) (lf 111063828521034) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892722831) (lf 107212047712272) (lf 6936804531906789441586) (lf 13892722831)) (node (lf 33538661834789) (lf 918844280247222296) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361377491) (lf 123158993141824) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 6051198663690790535176) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092911641) (lf 15033720872) (lf 972880879511273532) (lf 48932092911641)) (node (lf 31339772813353) (lf 8855337961075482624028) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675210) (lf 860277697908342792) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664395965) (lf 1062957273326649352) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564827) (lf 15033983040) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 123158993141800) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 1098968476817285156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 1098986071150985236) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3277139) (lf 7969822193439333613606) (lf 13745036271621)) (node (lf 59926403964965) (lf 85764591550488) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634058124478159274122) (lf 900818886352961588) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 129757338959980) (lf 16175194287) (lf 16175194287))) (node (node (lf 1319057) (lf 10939269144) (lf 9003001997752602951730) (lf 1319057)) (node (lf 93091568025198314593337364) (lf 1080977167783411736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241853461) (lf 1008918480139419720) (lf 6241853461) (lf 6241853461)) (node (lf 17248985305) (lf 7748371176069194350600) (lf 17248985305) (lf 17248985305))) (node (node (lf 12550627475) (lf 113260637044780) (lf 945866985576218698) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 1135030261869674524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977997) (lf 972852292678778888) (lf 123709890977997) (lf 123709890977997)) (node (lf 909407) (lf 8707836055084459556872) (lf 909407) (lf 909407))) (node (node (lf 15100813469) (lf 123159128072270) (lf 15100813469) (lf 15100813469)) (node (lf 1630403) (lf 819754091852234796) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1062954526560845862) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 6567788577942053109796) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 6936804524210208047140) (lf 1106053)) (node (lf 98967120789636) (lf 981863889643962384) (lf 98967120789636) (lf 98967120789636)) (node (lf 118210990497927) (lf 109955995140140) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742763) (lf 1098983324385181746) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171595) (lf 3342701) (lf 1062940778772955174) (lf 1171595)) (node (lf 1966254) (lf 109955994976280) (lf 1966254) (lf 1966254)) (node (lf 100949364644900102929432590) (lf 1135007169977516086) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 1098989367538212938) (lf 1990771) (lf 1990771))) (node (node (lf 1946361877) (lf 89620667170844) (lf 9002902921859335503928) (lf 1946361877)) (node (lf 6936804533563976614036) (lf 819740897712635932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 9298122895628379537484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250171) (lf 8707628889501600137224) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730843) (lf 900827139937992756) (lf 8707836089169320017990) (lf 121508719730843)) (node (lf 33539064504349) (lf 918833285130780712) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 81370236452884) (lf 1827035) (lf 1827035)) (node (lf 2105597) (lf 6936741465019331723284) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 9002857874867945439268) (lf 2483101701)) (node (lf 127005338427527) (lf 123154966347792) (lf 127005338427527) (lf 127005338427527)) (node (lf 110514274869385) (lf 1135019264605519916) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 107764756766780) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918820095555354756) (lf 3506557) (lf 8117414162626811232298) (lf 918820095555354756)) (node (lf 102816619585683) (lf 900819985864507416) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843418185) (lf 1008923976758116410) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 1062972121699680338) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 102265520603176) (lf 9003074058645175894072) (lf 12282159251)) (node (lf 135802102669491) (lf 1008908581581832220) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961290) (lf 1080987070233444438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067245805) (lf 7453331357280361742344) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221199) (lf 1080966176089964602) (lf 221199) (lf 221199)) (node (lf 95509714830349899919687724) (lf 123157785034792) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1876163) (lf 1004403882979688484) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 7305757411287486660628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 8707836070477622345764) (lf 9597689991)) (node (lf 58827831894059) (lf 1008918476381323280) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 1008906383766503470) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135039063399416012) (lf 14966882384) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 13892706439) (lf 900827137522073616) (lf 846774591849726002) (lf 13892706439)) (node (lf 64324987412517) (lf 123158724673560) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954113218) (lf 981897974504865856) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023607) (lf 882786899952041992) (lf 2023607) (lf 2023607))) (node (node (lf 84628054252200188107210772) (lf 95668450738220) (lf 7969939299124273365052) (lf 84628054252200188107210772)) (node (lf 31339772715033) (lf 1008918477186629660) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 1004393985495842824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345000124) (lf 7969885227341442498568) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826967) (lf 138551552344128) (lf 1826967) (lf 1826967)) (node (lf 1564859) (lf 1080977167783411752) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 860288695038050342) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 9002920916466635718676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852274697) (lf 3408215) (lf 882808892198191142) (lf 40133852274697)) (node (lf 1351139265865949226) (lf 963856087935844376) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 59929625469003) (lf 1135006070465888308) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911023) (lf 108858027147334) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 113260637044760) (lf 7453331383668640809016) (lf 3422724115)) (node (lf 101716973740181) (lf 1135024762163740696) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531274456747098132) (lf 1008919579651063880) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 16443449529) (lf 6272640657369000624136) (lf 16443449529) (lf 16443449529))) (node (node (lf 14698373275) (lf 119857706909740) (lf 120959433146448) (lf 14698373275)) (node (lf 138001394393259) (lf 102258474057768) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733389981) (lf 1062954524547579912) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105583) (lf 6567779561946705330196) (lf 2105583) (lf 2105583))) (node (node (lf 303139) (lf 123159664943190) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 918833285130780716) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892519) (lf 107763548807210) (lf 1892519) (lf 1892519)) (node (lf 3326247) (lf 7305658340891777351716) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 828752496758816804) (lf 1597573)) (node (lf 1026919682161262724) (lf 7526974222785304559632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7896134315035445444742) (lf 119852807749676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 107764488331320) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3457393) (lf 9002812842170206535722) (lf 11476787339)) (node (lf 1966224) (lf 131948911886360) (lf 1966224) (lf 1966224)) (node (lf 131405532684431) (lf 900822184887844922) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255332403) (lf 122610042732624) (lf 8255332403) (lf 8255332403))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 972878680488017976) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 918820090991181852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1135030265090900044) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 8707664918298619166728) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12684894365) (lf 100066497396790) (lf 972892974139195472) (lf 12684894365)) (node (lf 68723570860061) (lf 123157382332456) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890961569) (lf 972858889748545556) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105569) (lf 6789203541226405904404) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 945863684893851684) (lf 11074084997)) (node (lf 1035927981061849222) (lf 7379508356586416799760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270277) (lf 981902372551442476) (lf 14564270277) (lf 14564270277)) (node (lf 110016824881924623630630956) (lf 1004418178241675324) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 112160656195716) (lf 3408255) (lf 972885283060777002) (lf 112160656195716)) (node (lf 8929043885775664726162) (lf 963872580610506776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716465226540220488) (lf 918844280247222336) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16443662517) (lf 1004423677678944344) (lf 16443662517) (lf 16443662517))) (node (node (lf 14429905047) (lf 109962102112296) (lf 972885284268736572) (lf 14429905047)) (node (lf 135801968320663) (lf 918820090991345692) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139091) (lf 1135030266030424154) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 8707709954294892953608) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664369572614215221262) (lf 112163272884288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139100906021021) (lf 15032909864) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 107764958658596) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 8707709960891962720276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 882798996593393702) (lf 11208351879)) (node (lf 102816082649227) (lf 8043744265628499492880) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410282221707) (lf 1008923975952810030) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211051) (lf 118760410701912) (lf 7584211051) (lf 7584211051))) (node (node (lf 1225023080250851336) (lf 1134996725959720976) (lf 972885283597647922) (lf 1225023080250851336)) (node (lf 64325524332597) (lf 963882476215304216) (lf 64325524332597) (lf 64325524332597)) (node (lf 8929206034056095482002) (lf 123159664312384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 9002677715489687502856) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 102265520603180) (lf 8707854098070271393852) (lf 6107144219)) (node (lf 35737953443865) (lf 8043708243428550230044) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241869853) (lf 860290892048072712) (lf 6241869853) (lf 6241869853)) (node (lf 1056891) (lf 8707773004689676255240) (lf 1056891) (lf 1056891))) (node (node (lf 1318945) (lf 981894680869027912) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705601592) (lf 123159932780584) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876133) (lf 107763280371750) (lf 1876133) (lf 1876133)) (node (lf 3359007) (lf 8117513229723985657876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 8707709970787567370278) (lf 79791760605864921497911300)) (node (lf 61026049810471) (lf 100059182333976) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 9298077846437966217268) (lf 130305886871749) (lf 130305886871749)) (node (lf 70926084186193) (lf 990900776048754758) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5570453523) (lf 119857706909720) (lf 8707709980683172020280) (lf 5570453523)) (node (lf 134702322573477) (lf 138553498501144) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 9298122893429356281928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153056760913395896) (lf 747672310303211528) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 51131384569877) (lf 810743601377476654) (lf 990907379896516690) (lf 51131384569877)) (node (lf 138001260109979) (lf 113254932512808) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218653) (lf 1004393986301149204) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 738671708118220820) (lf 2056431) (lf 2056431))) (node (node (lf 1351843) (lf 123159933378650) (lf 1351843) (lf 1351843)) (node (lf 1026930679425286276) (lf 1080962874132037676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 105014769614890) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 8707610890496253411364) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 8707691955289546227748) (lf 1597575)) (node (lf 56628540153895) (lf 1008892088101863440) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 918844280247222316) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 1004418177973239864) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537279627) (lf 3277173) (lf 7969822195638356869162) (lf 10537279627)) (node (lf 92487031319406406334308386) (lf 98960341893144) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071978770998018190) (lf 1080966172667019322) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 129749620613200) (lf 16443662547) (lf 16443662547))) (node (node (lf 98966516703378) (lf 1134996726765027356) (lf 8117513249515194957880) (lf 98966516703378)) (node (lf 65424767508531) (lf 123155771654172) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973286937) (lf 9298122896727891165262) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366109) (lf 7305739390291907379208) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832345237) (lf 123158390030390) (lf 1062970465587003472) (lf 14832345237)) (node (lf 35738221912093) (lf 100059853537320) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564941984) (lf 1062930883168428052) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 9002812830075578630164) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1613957) (lf 3342663) (lf 1098986072224727076) (lf 1613957)) (node (lf 31338833174537) (lf 981863889644290064) (lf 31338833174537) (lf 31338833174537)) (node (lf 972888033719779464) (lf 123159932780588) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057873101) (lf 1099000917242314812) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301985295) (lf 102265520676922) (lf 8707773023381373927466) (lf 5301985295)) (node (lf 33538930286643) (lf 117653516058648) (lf 33538930286643) (lf 33538930286643)) (node (lf 12396716465226540187664) (lf 1080973869248479296) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16443547829) (lf 1062972122370768988) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945329673) (lf 113262784528424) (lf 7969885255928744820796) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 7527172387765978988572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 13154902111) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653501) (lf 107761266982920) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564833) (lf 117660831105088) (lf 1564833) (lf 1564833)) (node (lf 1135011022429913244) (lf 927851479636181032) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925283) (lf 122606553006116) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 945863683820109844) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3342673) (lf 9002812839971183280166) (lf 13356032135)) (node (lf 1053937981793255562) (lf 8855419019271705673744) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058124478226456770) (lf 7896026217641687826484) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449731119) (lf 120959433171036) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187983) (lf 13086588952) (lf 972875381953134642) (lf 1187983)) (node (lf 33538661720085) (lf 1135019264605519896) (lf 33538661720085) (lf 33538661720085)) (node (lf 7852499027) (lf 131956428636224) (lf 7852499027) (lf 7852499027)) (node (lf 16577896633) (lf 882795696045195272) (lf 16577896633) (lf 16577896633))) (node (node (lf 10537361555) (lf 13086752812) (lf 972886384317235270) (lf 10537361555)) (node (lf 1531963) (lf 1008923974744850460) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 891787499385962504) (lf 8389369933) (lf 8389369933)) (node (lf 1007735) (lf 1062924286098538504) (lf 1007735) (lf 1007735))) (node (node (lf 2214797329) (lf 123158993854540) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 1135039055815114792) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 945860936248999974) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 8707854076080038838292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 900799099506311300) (lf 3277149) (lf 945863685028069414) (lf 900799099506311300)) (node (lf 16040452267) (lf 117653515862040) (lf 16040452267) (lf 16040452267)) (node (lf 15906480331) (lf 1008926175378751540) (lf 15906480331) (lf 15906480331)) (node (lf 1657395039200723024) (lf 111057050402890) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 14161191059) (lf 138549404860440) (lf 107764488208440) (lf 14161191059)) (node (lf 134702859493557) (lf 900805692213231644) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 1135030264822464584) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 6789167505832317108232) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478164998020239958042) (lf 900827139535339566) (lf 1062968272469459032) (lf 10478164998020239958042)) (node (lf 9224227824150619963546) (lf 131948911886376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520860) (lf 1004403881905946644) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023647) (lf 6272640663966070390804) (lf 2023647) (lf 2023647))) (node (node (lf 1351717) (lf 131956429316208) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 123157516566572) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892553) (lf 1004403883919212594) (lf 1892553) (lf 1892553)) (node (lf 3391789) (lf 882798996459175972) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155655) (lf 3522863) (lf 882803394505752612) (lf 155655)) (node (lf 88255274378863047984037892) (lf 810727101253746704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486189767) (lf 123157785034796) (lf 127007486189767) (lf 127007486189767)) (node (lf 131956832239816) (lf 972875382422962226) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 2885804043) (lf 3342691) (lf 8707755006783841157158) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 100059182366744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464516) (lf 918834384642506806) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248952557) (lf 990902975072010314) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161436819) (lf 783715955829489692) (lf 1098986073566904376) (lf 14161436819)) (node (lf 134702859460773) (lf 1134992876326158364) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164759) (lf 8043744298613848326220) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315739) (lf 765686708812726280) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 1135002774548742190) (lf 7748542346939895201862) (lf 121506572230805)) (node (lf 35738222026781) (lf 837768490630152232) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 891794096455729172) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 8707610881700160389140) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3408193) (lf 7969840206738331500580) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 123154966315024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477229061188665352) (lf 927853678659469356) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 62129722712109) (lf 1098979471933562936) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13758603409) (lf 3375485) (lf 7453331375972059414570) (lf 13758603409)) (node (lf 133602945179827) (lf 1080962874132037656) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843434569) (lf 9298077849736501100602) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315699) (lf 1004421478253002834) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 107214061027368) (lf 9002983986652628320312) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 1008905283046899740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 1008926177660452950) (lf 15101272265) (lf 15101272265)) (node (lf 114852675792889672658419772) (lf 9002839845076273135624) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270351) (lf 927843788759089210) (lf 9003002015344788996178) (lf 270351)) (node (lf 68723570810909) (lf 1135007169977434152) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 1004393987374891044) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 8707691946493453205524) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 1062939679261327396) (lf 2617319431)) (node (lf 32438747504683) (lf 7600977371862391160848) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 1135039055815114796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9298240007368016167116) (lf 122609104093258) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 882806693980209202) (lf 11745222795)) (node (lf 33538661834773) (lf 927851479636181016) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410953375891) (lf 1080976068271767616) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023667) (lf 6272559592575707807752) (lf 2023667) (lf 2023667))) (node (node (lf 48932092846089) (lf 15033983016) (lf 990895278289190972) (lf 48932092846089)) (node (lf 31339772813337) (lf 9298059818845317169180) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191345281055680184474) (lf 1004392885984198664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104127525053) (lf 1098986070345678856) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826971) (lf 131952334995520) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 1080976068271767592) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 1099000915631702052) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 7748524305053594992660) (lf 3277083) (lf 3277083)))) (node (node (node (lf 22541666164741) (lf 3342675) (lf 8117396146029278461990) (lf 22541666164741)) (node (lf 59927477723179) (lf 85764859985944) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 918833285130879028) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 134153573490804) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 13086752792) (lf 9003074055346641010738) (lf 10805715081)) (node (lf 93091568025198314593222676) (lf 981902372551442456) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7852466197) (lf 8855355999663247949896) (lf 7852466197) (lf 7852466197)) (node (lf 17248985273) (lf 7969732104954111623176) (lf 17248985273) (lf 17248985273))) (node (node (lf 14698111123) (lf 113262784528428) (lf 972888583340490826) (lf 14698111123)) (node (lf 103916399648939) (lf 95660598984744) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218715) (lf 1004421473286946824) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 9002983960264349253640) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15100813457) (lf 123159128334414) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 837768490630152236) (lf 1663171) (lf 1663171)) (node (lf 1958119) (lf 1098983323579875366) (lf 1958119) (lf 1958119)) (node (lf 3162407) (lf 6789149506826970382372) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 882806693040685092) (lf 1138821)) (node (lf 125356406513826) (lf 123154966183952) (lf 125356406513826) (lf 125356406513826)) (node (lf 127008023109831) (lf 112155286831148) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 1099000916571226162) (lf 7181262891) (lf 7181262891))) (node (node (lf 1269899) (lf 3285391) (lf 1098969576328790054) (lf 1269899)) (node (lf 16107552912) (lf 112155286667288) (lf 16107552912) (lf 16107552912)) (node (lf 131405532717255) (lf 7896134305132256542774) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 1099000918181838922) (lf 7852679251) (lf 7852679251))) (node (node (lf 3556974613) (lf 107212853215260) (lf 909828285167910968) (lf 3556974613)) (node (lf 9002857885867424759972) (lf 837755296490553372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 1008926176989364300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846119099) (lf 9002776794681489833992) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805813397) (lf 123157383241780) (lf 972888576092667978) (lf 10805813397)) (node (lf 68723570860085) (lf 927840484519739432) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 122605479264276) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 7969759133148945661972) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 891820489365307428) (lf 2483200005)) (node (lf 819750800901554310) (lf 1080943082922672144) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270279) (lf 123159127375916) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930605) (lf 122608701374524) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112159850840196) (lf 3539325) (lf 8707709972986590625834) (lf 112159850840196)) (node (lf 133603213631667) (lf 918834384642424856) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535388905489) (lf 8855419042361449857082) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389566517) (lf 1098993765584724050) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642899) (lf 107214866432040) (lf 891820490975920188) (lf 14429642899)) (node (lf 101717107859607) (lf 8855274910680699322396) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1135030265761988694) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 846751502105542664) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778267) (lf 1135009371618508858) (lf 778267) (lf 778267)) (node (lf 95509714816837451367415836) (lf 1135009369000722472) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876131) (lf 860290893927120932) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 7453331363877431509012) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 9002983975657512042532) (lf 10134560903)) (node (lf 90068884532267570048622626) (lf 7896134284241535614992) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 129206509478091) (lf 1008908582789791790) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135037413930598604) (lf 115461875818578) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13892968591) (lf 918823943845543952) (lf 8707709977384637136946) (lf 13892968591)) (node (lf 64324987412501) (lf 1080973869248479256) (lf 64324987412501) (lf 64324987412501)) (node (lf 981902380672499858) (lf 123159127375936) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 666607517010395144) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252200188107210760) (lf 95662008287276) (lf 8117540273311982485564) (lf 84628054252200188107210760)) (node (lf 35737953542185) (lf 8855355975473992138780) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 860280996443275272) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 8707754990291166740488) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1564815) (lf 918844286085726280) (lf 1564815) (lf 1564815)) (node (lf 1564855) (lf 981902372551442472) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 828753597277077542) (lf 1941733) (lf 1941733)) (node (lf 3473693) (lf 972858889278717972) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 7453331373773036159014) (lf 40134926016521)) (node (lf 1351139265865949220) (lf 123155771523096) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 59929625501773) (lf 1008916279773954100) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040714415) (lf 1004418178912763974) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 113262784528408) (lf 846777890384609336) (lf 5570207763)) (node (lf 134702591025331) (lf 123159932780568) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106587207) (lf 9298086864632337252424) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105561) (lf 6936723444023752441864) (lf 2105561) (lf 2105561))) (node (node (lf 8043618171440365453450) (lf 15033720876) (lf 129755526299728) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 4295327784) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 1098953083654496264) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 6789140490831622602772) (lf 2105567) (lf 2105567))) (node (node (lf 319523) (lf 123159665205334) (lf 319523) (lf 319523)) (node (lf 1026932878649893058) (lf 927840484519739436) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911047) (lf 122608701227050) (lf 16040911047) (lf 16040911047)) (node (lf 3375401) (lf 747687703466000420) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 7748461263454904713252) (lf 1138823)) (node (lf 1368103) (lf 7600761199080276983824) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 15032909868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 122608701341752) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3482023) (lf 6936804527508742930474) (lf 11476885643)) (node (lf 1466419) (lf 138546786959384) (lf 1466419) (lf 1466419)) (node (lf 1071978770998051014) (lf 918836583665762362) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 120952655151184) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516339626117) (lf 981874339434151964) (lf 990893079265935416) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 927827290380140572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 8043744299713359953998) (lf 5973401673) (lf 5973401673)) (node (lf 68727732019261) (lf 9002812823478508863496) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14832378013) (lf 900827140072210486) (lf 1062964968028782672) (lf 14832378013)) (node (lf 35738221977645) (lf 1080962874132037672) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564942040) (lf 1004421474092253204) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952545) (lf 6936777493816350752788) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 972885282658123812) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1008905282241593360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 123159664312364) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016382146554406048989228) (lf 1004421476776607804) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 3506559) (lf 1062957275608350762) (lf 1171471)) (node (lf 8929061900174174208146) (lf 123157785034776) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12396576851988690042896) (lf 927851479636181056) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139104664576181) (lf 1062968266563772504) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870385950048390) (lf 109964249595944) (lf 1062957276816310332) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 123155771818012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 1135039062526099568) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 9002857859474782650376) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319067) (lf 113260637044800) (lf 1319067) (lf 1319067)) (node (lf 139100905971869) (lf 131948912050216) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892515) (lf 107763146154020) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 9002857866071852417044) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 7969759143044550311974) (lf 13355835527)) (node (lf 129205167055019) (lf 1008923973939544080) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 1008926174976098350) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 118760409915480) (lf 7584211047) (lf 7584211047))) (node (node (lf 1225023081257508878) (lf 89620666875928) (lf 1098986073164251186) (lf 1225023081257508878)) (node (lf 31339638464533) (lf 981896874993221656) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241853523) (lf 1080981565829988416) (lf 6241853523) (lf 6241853523)) (node (lf 16577650871) (lf 6272631650169745866760) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959644171) (lf 102259078152236) (lf 9003002003250161090620) (lf 3959644171)) (node (lf 11511025036863824265240) (lf 1008919576698273820) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605901) (lf 107764958429192) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056887) (lf 945830694042075144) (lf 1056887) (lf 1056887))) (node (node (lf 2214830105) (lf 123158725419080) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 1080983764853276712) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 891817740720455718) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 8117540251321749930004) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869319544422404) (lf 3473755) (lf 891820489499525158) (lf 79791760605869319544422404)) (node (lf 11142328850567594852366) (lf 4295295000) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980293) (lf 1008919578308886580) (lf 13758980293) (lf 13758980293)) (node (lf 1657395039200723052) (lf 1004423676470984774) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10134659219) (lf 15033720856) (lf 9002857885863061717048) (lf 10134659219)) (node (lf 134702322573461) (lf 85764860084252) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215052822) (lf 1008926176720928840) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 7969741112153366380552) (lf 2056315) (lf 2056315))) (node (node (lf 10478020867438799962132) (lf 837765199141748782) (lf 1062964973934575698) (lf 10478020867438799962132)) (node (lf 7010609527555859234970) (lf 117653515894824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053652125) (lf 1004396185324437524) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056415) (lf 7969732111551181389844) (lf 2056415) (lf 2056415))) (node (node (lf 1368227) (lf 1080983768276009050) (lf 1368227) (lf 1368227)) (node (lf 1026932878448541828) (lf 1135006070465789996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 1004418177033715754) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 9002758795676143108132) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3178813) (lf 9002839860469435924516) (lf 1204363)) (node (lf 30239724199943) (lf 79167790317584) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933703852103) (lf 981894675969933356) (lf 48933703852103) (lf 48933703852103)) (node (lf 16846250155) (lf 972882535221231672) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758505099) (lf 3252619) (lf 8117396148228301717546) (lf 13758505099)) (node (lf 92487031301390908245950482) (lf 900818886352863256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092016033906830) (lf 1135009369000771642) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 129757338239056) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966046916740) (lf 10939105320) (lf 8707809059874974351416) (lf 98966046916740)) (node (lf 30239992635415) (lf 1080949679992438812) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549287205854838808) (lf 1008926177123582030) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 68727329366077) (lf 828737103596027912) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730837) (lf 1135007172595253302) (lf 1098999263142838352) (lf 121508719730837)) (node (lf 68723839311917) (lf 900819985864507432) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564909216) (lf 1098983322371915796) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3219847) (lf 6936804515414115024916) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 891802891542118436) (lf 11074183301)) (node (lf 31338833158153) (lf 7527172381168909221904) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 1080983764853276716) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 108864805265478) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731956875) (lf 15033720899) (lf 972870983906623530) (lf 9731956875)) (node (lf 31339638579237) (lf 15032909848) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 1135017065582231616) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 1098999263142862940) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48932092846101) (lf 117660831105064) (lf 8707755018878469062716) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 7600959364060951412764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 120959097626716) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224522429) (lf 945863683014803464) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826977) (lf 119857706909760) (lf 1826977) (lf 1826977)) (node (lf 138551150198940) (lf 123158724673576) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 1004418176631062564) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 972885281584381972) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 6936804525309719674918) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 9298140877041540218896) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8043708269824413548682) (lf 837768491032854580) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194347) (lf 122610312052828) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956873) (lf 95668450738200) (lf 1098976173398556722) (lf 9731956873)) (node (lf 64325524299813) (lf 963883575726948376) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241804309) (lf 138553498501184) (lf 6241804309) (lf 6241804309)) (node (lf 2023641) (lf 7305649318299359805448) (lf 2023641) (lf 2023641))) (node (node (lf 10537361547) (lf 109962102112300) (lf 1062958376864809030) (lf 10537361547)) (node (lf 33539064487979) (lf 8855401011470265925660) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241755165) (lf 74773166686216) (lf 6241755165) (lf 6241755165)) (node (lf 1007727) (lf 1098953083654373384) (lf 1007727) (lf 1007727))) (node (node (lf 4362346521) (lf 1080976071694614604) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 819750793317302316) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 972882534013272102) (lf 16443547813) (lf 16443547813)) (node (lf 3227941) (lf 9003001981259928535060) (lf 3227941) (lf 3227941)))) (node (node (node (lf 109960357789828) (lf 3318163) (lf 972885282792341542) (lf 109960357789828)) (node (lf 11745419407) (lf 15032713240) (lf 11745419407) (lf 11745419407)) (node (lf 130306960629957) (lf 1080987067951743028) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657395039200706640) (lf 122609103142986) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 12013723795) (lf 89620666974236) (lf 945863686236028984) (lf 12013723795)) (node (lf 101716973625493) (lf 918820090991149084) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 7896134317226884448332) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 6936741458422261956616) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164998020038606868) (lf 918829992434565166) (lf 1098997069488488536) (lf 10478164998020038606868)) (node (lf 9224227823600260169882) (lf 138546786959400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763637916) (lf 1004406080929234964) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023615) (lf 6789149498030877360148) (lf 2023615) (lf 2023615))) (node (node (lf 29140078370853) (lf 138553498820732) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 1080963973643681836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974501) (lf 1004406082942500914) (lf 1974501) (lf 1974501)) (node (lf 3457325) (lf 765702101975515172) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p32637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa4267422f83ee08ba20cc3e50831144e2c785128a23163c288450f8b1e143a19bc3cf066d0cee1e7833a857307ec15c42b383f60aca15bc1fb056d09860fc826088370f9420d441787ca105a209c3e5082510561f2841488c30f9c230446387ce118a269c3e909a5142e2c7850a8a1b163c286459b8b16166a8e1c663238515362c6854c8a9316342a445478b1a151a2a5c58d0a9546ee1f391ba8b33162c2cc45978b16165a2cec58b0b394a361f292aaa4ff0fa493f526783f2499a2e1c5c325190c2e2ef830a808707d402151f78b1e47da90ec1fb243948061e79200a3d707dc8f552b3833e04723e0c8a10f814ac62f68234846717dc11952af8c5e3c923ebc7d703694ab67c190828fe322843f848139142204a83ed07d21051e7e2ec879e850b1e1414281d2a55701742fb841aa553032c0638028a54f00542d68210990b16d400e9234973f2e7c26c84e71f792e7e8b984e11f7d2ab66428aad14f20d2c5cf4aad86aa2ab2642cab9190a0d345d844d187d213427c1d07f09ce3e0a83ed07d09c23e0a952c1f50bda202c0068234a547076c1c3815302f54a8627091748fa720c43e9529f82b21bf4260852ea53b1c141bc43f5a06a3dcc26f9038806f00dc1fa46618cc2197c2e24cd799ae130466d529b806601e294cc27b04b5497e1408685051917862f0925ea52f3f148bf84db22f14a563b587730e91134635484d08817163c369840b0a21134608384d0a5271e3c911927d0b894a461f386210b894a3e01c8082a51b16d400e823487ef00f41fb437b879a0dea3fcc8230ff14a2e07e84d2a513005400e8078a50f00cc08d9285803201e2941c76d0c221d3a940c051046949fe2c6858f099949f62fa85f10f090a7e0f9829ea4f70fa407e84d0a4f31c141bd52238f1e488a93bc3e909a12ab65568349157149d62ed82108f5f21fc3d75273927a23bc1aa89b8a4e300cc03f526f87ca10bc2f58416a4db07dc2f68230a4d702e413c437d879a0df2934c3cd0e0a0df2933c6210136097a932c66d0cd217122cfc7970b3d3e2e77e8f8b027a4272931c7870e51474e1ef860f23a608560f8808b04a5084e0fa82148087178402182128f7721fc3dd52618d161a143c242158076085292fc043042149762d885b30e21496e2d485ab0e2147162fb91c4a4b304440bd52578b9e17b405a422d8ef21dd411682868937162c062849a912b225c44a867ca4ab196c1e580b904ed155e3c386f90c5a155c395867b24a722a44558892a4871e241eb430b83ea0c2c92152118b9200b490852518b921c7c31c524f8fe61f6a926c0b50f1a1e12925c3e50b22163c20d52498dc21bc43c2524781160942404c8a310114916922862f0c623452922cc290c5a3112921c03f042549069208feb847e08f47f55241a0c208ec807523fa47e17342e59184a47f40ec2e4903ca47b041c26a432587920c92119c1f700ba0a04119523b8652471291cc09308bd48de0b1815f08bd20062c78651005205740e947cb9166200237fc8ab0f9502d638086ff0b8902c6058800f016948d60fb8232a467024c23051c583ee4712918c61d08c2117401087070b8948be11d90468ea716440678752a45b024c231522b8b9e185432552298baa489e01d8210a44b0f3438692238cbe1e12910c58d079a1c3c3c2521f80820fca90ec6a9020e0ad2643c355069a321a201c5e50096100a90dc207243301d490bc7dd0f5b22943d652158ba64402909c0e300f148460f682df04d2082a907c48b222948363828784a4170684059520991161f7a903c86b11661ef2902c03101c602ba901c1ed05be098c105488b913e222a070c19501c202aa900c6d7026a0cea8ffc017001e01f28fec023001e0fd28fdc19d02350fde24083f68d0f1a1c3408784a3f31734171820aa3ef1b5c09a850ea3eb1b643718784a3e710ec040420f8e061522091c5d5041d047609180110239020e04880aa8103020c0068080a3e3162c2cf51ef8dbe47b63778784a3cb0f9c8f251eb8bda0cbc02c8234a3d3476c08c51e78c1611b431c51e58c42026c23051e3a3c63edc1808f9ea3c70c1c17c8fa8a3c30f8c21a83f4a3bf024413d825ca3bb046400f91db01ca02aa8edc0f901ee074a3a9c66f09350fc61f183f08ea31d443b48752a3b3016c01451bd83f60bdc8de47ed8b22126a3d4c7a90fd920ee43f883aa3af19cc303484191462102419c3e307ed1e6e3cd8832a3a30f8c8e847f391461fca432c01f024120d617f88428f431e84432479f88fe0fda17fc79f106908360fa82ff041947561f183f4a3a7111c3d287f68fd322943f451d18bba0fda424c0fb02411e963d28848842307d410847e791461f9a405c1f50baa08423fac80b113e1fd28e7c1f5042947360fa85d504291ed644b87b48ca304bc09980288c9b19442d4864ca39704c40968028a3931c0c0b18548a38f02e406c51c580ba08d28e1c58d089a126a1ecc3c507b1470617680fb056946fe88084d721fd46f607d869f056946ee0af816308c5081e0f68206a18b46e486291bb205a0afc86851b9a3720b5415e82d1201546ee16182d92009431686291b9a3720b2416f9002a373407c16290caa18b403486282cd21ed46de2538d02a36b12bc2508a52a36712b42518ceca363015402c81d2a35b00f48d651af807204828d6c47707ed) (ReplayFast.packedGroup 6 0xf5a9b9c3cd02c2074a9b8c16106f94dbe0b184530a954db633780cf09390c960958324a5df0e1412392eea6d706448ed53698082047a9b3c36507b24d9640c8826a4d3024493452c5a58a09b2934c61704b91fee1da92688eb3091c1c2826d0ff61ffc3e5882b04ee1d641ec536382c249e292cc1550aaa49629b0c03101554d7e0238226a6bb01b40a7535b8c3e097a9acc6f90e554bce9798180a6974d2c0bd535781f60ac29aac1350a214d4e1f483e70a8d0c963628324a6a311349a85297a52e03629a8c7690eda152c9a7c1c30fd94d36978817ca6971f4440e5349a5e21ca29a3c03901554d160e1854a8f471e8c3fb534383ca4c4a9a0c05324e14cfe8ed811ea67b00cc9118028a67700cc99cd22300f14cde3e0882907b54b5e38192d6a66b3cd483a823b20554cce0b6837aa663177c10950a984ca42a2997c6890c994cb63178678a65715c42ce4179821a05e2994c1e50ae64c4a993c3d902fa4c563e8882ca3f318b48fc52c78f224b1a156c229055a00a2400c0a31001057e0a9931482bb05740af8028a62b0e5498a5325824e053a991c69d24f54c860e98333050d49a60b09268a63f1dac3b9874e8d471a8c3c2531d8cba09da8fcc0b90cb647e298dc153070e05f2971c3a125c54c661229254a62f054c98ac6fb06c94c4e3cb859ca623185c12d530f8bba4752986c78926170f64984c72b260f223c413530582c64b5a1f8c03d07e14c0e3c8857125714c061eb92ff8f8a053a97ed1cb06794bee05e848ca5f31c3c2a652f7821a053297ac03901594bce3e687c102994bc63e988aea5df056437e8364a5db17b40289234a5d706941b252e98bda48d2973c5d907dd4b96094814ea5c71e241ec47bf8f7e052a970c5db04254b7e0b1854aa5bb01bc06c52db8bee1062456c82311594b660538294a5af11342a552d5a41218e295ac44d0ea5224644887cb102e4ad413b52d383ca15cc2ce52d182da1c3c2a5467f821a05ea33cc67f0eb219e2967c1db259b1e2c1ec52cb8ad21672964c7b710594b1e2ba92b6a58b1ffc41552c3904e0f628e1c0c523854b060a9817ca57f024c05952bd8cb20fec24652bb905e226a95cc1e70b391efe37f87bea56f07942ce47c58f8a20b295ac1ad06c94ac6911807ca53f055437c9299898214ba94bc84f0f654a4e32e8278a50317b4940526b81b21ee433e52578df214ba923c1e503421672921c1e523e148c601f91cca447013402781d2a40706d444151f981ae19ec3dcc7b91135477e331849ca3bb005c03c51d3880a14428e3c0bb01b122e608386a9056d04860068019024122de0fb9292916b00e48ee428587a20a12459c1f7256122c65cf92969157161494f48a98e02488a452c08b23a5228e0fb929891430f2c935489f83ee495a44ec3c52485225e3079246910300bc8fc487f8b9a480a070c03101c121e61f39230906307e48ef429b83e60a6a101c1ed04050f6e1e283da84ef0f2c13b424f83e2093a129c1f104a509460f8825088970f7c22543fd83c2471a1e4c3dd07f90c9e1e48326844f07bc113422583de0892111c1ef044509e61e58278888f0f7c223432387920c8a104c1ed041108160f68204841707b410542a183e60a8214ec1f305390f5e1e283d687ab0f141ea43d3878a0f4a1ffc3dd07fd10061ee840089870f8426145318b0a14c2296c5850a5920be418882e900f20c440347b990621ee20dac88103691f4644087d09047220443c47b791021eda3e2c8810f89002e411800a8fcb208c3f247b190461ec2407c823101d1e8e43f87a290b721fc42d4851912e214241fc897107d201644b88048fff225c3ff4869914221a2408c8a1102121be450886e911f22ac4544875915621d2426c8ab1099206645588188ffb22ac3fe47d991661f623d3c8b30f4d21ce459887290d722cc435484f9166213a40bc8b3102d056e447815a910f223c44e487d911e21f2438c88f10e120864478820902b223c40a4857913e215a422c89f1089215645288548b4b228c2d2479991461e6242fc8a310bd1d9e45c8766910b22d43b34883916e1d9a3ecc8b10ecd169644185a48fab221c2d247c7910a16920dac7d903691e9e3ea81b482b71f1c0ad400b8f4e002a3d1c7a300151e763ce800a8f331e6400543c7808220ca1b1c3c706c50d961e383648a5f161429744f58b0e13d2279c58709e513de2c384f6891b162424651b7895a46da222c3df088911261ef844888870f7c221479f87c61e7a94ec3cd253900de1f18036841f1634107459f8b16167a941c77525054a060fb928087ef0f8c1fb529183f24a4293cc3cd24f14a2e1f4928aa47717dc91d42158c1e0852116c0cb045948de1f39236a4730f9c91c523d8d5248f2916c3e72459048e0fa8122a4670f9c919440387ba100a90fc3e3243d4aae2e991e0a39315bc8e4420d807e0832143c3d1050d127e2c8849e84b307e412c425d83f2097212dc1f904b546b61f391ac87e70f8c1f945458b1a15121f7c3e307dd11961f3846488bf0f9c22f445d87ce11728e0c1fb238112662c88498892f164424b449d8b22127219cc3cf06710cf61e7833c867f0f3c19f44cd87d213321bfc3cd06fd0de61e6837886ef0f341bb423583ee08d2118c1f7046108de0fb823684bf07e412f42b183f60ac215ac1fb056913561f484d4899f)) (q (ReplayFast.packedGroup 6 0x222c1df82a10e261d1c1b0824b048e093473087990c6a24140ba895a82e736041e684e71cce13940b98e5a84eb076c993417583b61e2c993417383424f7a089c1131c55056e2e886c0822736d41108113044238041628043079a0f3c1e893b7170e37aa089cd81005e38041628d3d061a0c540ba83ab1cc2172c1348c590fb61f8c3f087df0fe620243dd888b1ada20841a080ed00860f0c1af860d02e60a8414d824f04a61c6c38b8693063e086413a82730112220c08981b503ae056a1d5c0ed005e010c0f783cd079e0f449888deb04c60d7c1d5895717f22f84721821f01161e8c10a41759b020f340de81c50e26480c73093110e8237ac72d81a304c60d7c0ba8b0ea40700bc1628d3d0b9609a462c87db0fc21f7c3f988091042222c0b98d6da76e37aa6abc13d00ed05ce076804307860d7c306824f04a60a841d683af053618d413a827301121a4c34a878b02e60c7c90147d980120a821d5c5d708fa1854327415b86be20841d581df0f120f6c4168825036a1f6407980890df2056a089c2bb079a35b40894c5987a208241058d570515312e1c48be8970f0d7c6258c5904322e1a6e5c47b1b951f56150880f0fa948265f0821916d947ee1d08c0aa3c300e4727c0fd0235088611092291b69379e23380b29b931a243254221a79e0a5c11085cd1c9e372473382f71b02136c3748e549bb7004400f80ae9adb0e845d44d57a76e010c11d83d101c60a346a7868904ca35b2110c221279e393c6c08de709c2034414b8ddb005e010c6e48e6705de384c11c82090fc61ebc8f080e31aad4786023813b00e5376e15d82e31b912e06344829084434f3c02183cd079e46f46ed93570d1a16e415d82ed05e2393c7338e131c5647ec1f082391bd6098c10287db0fc61f843ef87af110e222c8f08d57005a088471582631cce0f4414886730d12482473042218086011c3f383cd079e03440398b8104420d2c5fc83890d61088602181ef079a0f3c5fd8c03044209342d24b8180860f44111834b1701482638f860d0c6947ee1e683d104b5479e01c91fa840711f410151e187a24ee231bd2090c6d111e045860f0916111a41ac835088d379600691d49bc317448f04ddd833602ca6edc3cd079e376607d82b8971318549194b8597122e126ebc00d023d374e017813b047e4e226e8c049027601da6e4c3cd079e399c9d78e009b4b0f341e8862101360982021c42d008535ce30784469a93485c1034449a36a33b42528a42885b0f3c1e8926c840718549164043840635cc6e98043008220cc2e98dd28087374c9148da508ce120c6f285cb2756374402188411112372431c40439ba648a46d28043090637949d581c527a61de423b854b1bb200b46a4800108ce376c6f082031ae6111c224848b0a56375c6ee842d251616ac01b40439ba6010c2418de48087374c9e98de12452369402182bb08ee37646e891e71b934edc1328dc8a3cf172c105920923cd37469e98de1040635cc021871d0e4637429f0c0170159379e1e8828a9ba337441848de6a7474c540bd532f828e01da6efc5d3078d372e299922c8407080c6f384e927a63782101cdcb24523694017804305761de43b881bd038a4e8c9978de109ca374c6ef85dd086e080c3f187bb022615548d6854b0b3a2bba9d9c05308314cbe9ee8dd29b9b1d1c0d083be840735249148da5005e010c15d93e1265e080c11f86eb1b994cbe9148da50b9637949d98dd10e86120c99753e1a452369402182bb041608249d9823f1ba20bf46e653df8e8a0efa9eec5dd07ed4f6e1ca8c02a7b31f8444386b0a7af120c41953d5807a47529d1d3a30dd2377a9d1c13d274635229e9cdd327a3174c1fb4dcb81de03b46ee8dcb279f0f341e793cd820e1aa415c53cb8ba64f2621a83eea78f174c9e2c03d10654f0e344828ca557010495553c1911618e29d5c60d275637229dfc88b0c694ef624183f2a76748a46d2826904c64eca9ddc5df04214ee6071828aa76f0f341e893a4a76b00fc40553b39bca3724988c3cd07a24c429d8c19b07714ebe34f82b2a75b0e1c63153ab879a0f44304860b04c2026c6ec53a9833a46ba9d3cb2516460e24594539d89f249ea9cdc5eb08314e6607e811e9893177421bc437006d010e0218dcb27323122021c0431b4a0f3c9cd8c49879e0f449ce8c49079a31645f282471b924e9604882588087010c6e953a39ba64e8621c93a0a73b0f3c1ad939d171237329d0c5d3006d4e7e34e928a97132e241a4834d15392e26539834b17114e769cc8dcb079e4e746d2939b857e4e6a9ced3991b960f3c9ce8de705864e6a9ced3991b960f3c1858d7305824e6e1ad8dcca7330f341e782b305624d5c2d5869f002235cc8e78de705c636929cbccfb19da12ac52146a38d4e1a8a9cac6fb0e554e4e7d1911b05c64052101c02f04054e460ec817ca71f1e5c95c467d8cb612cc33e538d83ce167a9c5c1c10a994e2603b9217041147660e9810123b14e1e0b6870f0a914e163ca86f4a70702fc0608028a7031e542cd532b8f224caa964d2c907b50d8e0a986fb06c5166e0f2859aa6ff079c8f8537d8d8a04ac19353178752091c98b537ba39600a4152833aa6f33c9409e8fa6a48b4de49228c42a6f3491469b86331a254dde09a85128203041408081d2a4c71be42a99262a6eb077c1cd878906a2) (ReplayFast.packedGroup 6 0x44aaa6dc7e717c1536609a833ca9af006403d54d581223c1aa69c3b50e9d4efe9df87de97c317945f054d190ea209aa67c10109a54d360aa934d26b153360858148a9970d9c189417f82fe06940c0431f8eea1db418f41ab835605eaa64c367077d531e0d083c0a98b016411a4ba595022edc1a58ba4a603077c98054c3890202caa53c08f294d53060d08486a97f22e419f54bd8ad61d22a5dd037297340cc2128edca96f05b41bf54b580ba48d2a52c059294952ce3178631179152c602d8501083152be007801700fd4f3e00693cea95b0d445b754ab86ce5102a54c00d2945529e0c480aaa92b00e4a4a47eb8fd620ec20154a5865e08d2a51c08f031202caa4fcb75293e2dc2a50c4fd03a5527e1fd8b76a93b0fec27b549b821e0532a4cc0fb0569525e0d080b0a92b066c08c9493803e02aa979c1d725e5524608084d498172c841c38c0aa91f10cc0298956a91b11ec919548ba9160e6c1c18c0aa917300c1c78c1aa9132dbc5bf838916d9521e04880aea90b30b46028389181d520e5be8bc70c662f725d4cbb907262ea2a40c053082d51fe5ee839f176d51f634880ed05412bee5dc83a915f5512e5bf8af707422dba6a4c02d1a91503e259944a87c30f84a0742ad83f60ab2a36c6cf28d9092e166824a9ba70b5c6e9545d8bce5172a3dc0e326c150d601794349b9b0f346e652bd894e4af294fc555253d4fde1ce92cea6df157c9fb4363872a0d8a965c1e525954c162b6936ea5c7076c97152d78ad64b5a44bc56d260907c60f88896910307b44405479818a477a8e4c58d239151dea3b9479135e0e1c48e547987120e8448554779342272c1ca890ca8eb07ec0fc947387760f040b0837ea8e300f423b92bea8df14cc231546d8b8216fc3288029081a1442a35c451019212629aac6d726a951a62f385e90f091e762f6879ca8cb15a49a1545fa8ca33da9cbd45f272d519e0b18548a8cb296c2548d1ea8c7016c20a54619e8210848ae545fa8be12a42598d22a8bf294c2538a60a8bb18442e785c4a8b717bc20b54598f061dec2c781330a22515e02b81d2a36b46d452684a91a055156a2a8a61095a2932a2ac4b3095e344aa29ccfd0a3a2bd2060c1e30182074aa28c35904611afe35f82cb05c6437a35fc6bf1fa1352611d8d4900e5513e35182b6a89b164406281d291e7077c0a648f191e223cc2e24f139dce3c4c1628f3085330a64172544b8cb22252a24c6670b894d462b2844d26a216740db81bb0a961dd43f654478c5e1e1c33d5445817612ac32c848ca887026429d8462a883024412f543f8eda1dd43a4543b89b6139ca1d8e6aa637076c98d543d85c60b3c6d4543ba4f2394aa1cc2d716d150de0cd928e8bbf0c24a0e43078bbe0c1c10954238c2e508aa1ac2d7041150cea198da905ba37faa19c2cb058e36caa18c27b04b149fe2c7858d24fe133c2d5942f802247529f6d3dd27d950b60f68881249e225aa15c4a317954fce2ef93f288bb11d422e542989d2139475d542789ca137c7534dd1805637429fec58f0b224ff2a12c3b50e99508e3a18648a843066c9a3541f883a475201ac0350421316640481f30b4a0a843048c58a83b066c08e541b86520ad400c8692a75f0bb49d7541985da03ec01c811ea82f024412e540183365002a0ad415057e0b446ff54159c220b146fe5389808e4e22a09c051277b00c490945d98bb200f49de54118b1a164423b9238a7770d440a687c507ad00ee01d93baa81f03d434b87d4a81b007c007811aa8170aec08e540989164fbaa03c4ef1c31501617d811ca80713bc56f53d3833e162c2c693d2a39b00fc18291cca8030bec1e053ff8c2e097a9fecda7251a36ea9fdc58b0b1e14a29fcd2db1ca54fde2c5858d0aaa343a9fac6170c914fce1808212a7e311ec91c53ef8096179420053d7807a17649eb53ed807a1e7c9f6524b8b1e1634267927f003216cc92553ed8eee1dbc2c5858d090215e42bd93eb83421d2a23fc47f27d317641e353e784e2034414553e58b1a16449f1c09b0c4211929efc69f056d4f4e3a2857ca79f005c055445d8b1a164422f845d001e16a441953b98b1e163490b53af81f6047a98ec0bd26394eae44a83daa6ef1e2c1ea4895912a20aa993d3070e514c2e194835aa5b7163c2c6923ca4f31a7493f523d81fa133a90bc3e92479483617182088b371e442ba859aa4071c3c0b6837c9cb71e2437c930a9cab017496d4e43876649e26e6c78f241936063ca92b898b30d7412f4be1809608925c3c6070cc649224adc5ed0d25255e2f58416929f149c2cf48838e0615123f4c6170c951eee36985c48f471884231479d84f648d238bc7170f331e4c3c2471b82c6153238bc6cb0a511afe1668f9a8d270ca411a46358fd21e721d5c7730ed60c7e35f874a849b1b5c9bb421f803e02ca0f7c3cd1b9905ce053864c822736d411081131c02360401782cb01da05cc72a81ef043e092c3748e66849717343488209053e20243ed421f808608e43798e1283df36d472a82211c02010c18d8e13043e07bc3768e6683df4edc6f5869109d2396c0d084e91cb6173402181ef079a0f441df87471cc209943068881129e1f6c2d2821d16cd087e1108e0100860c6c70993b71bd603b46da82cb005e0e040f783cd0432087c3768e670b9a1a4427482091cb61f6c3ef81a11012))) (q (q (ReplayFast.packedGroup 6 0x2b12657c4a3167e4bcc5634c27a0c6405411d8f1e959f32f45678355184d2bf65dd8bc116e218c457e4ca38cce48b4ac34c27968a339c5678c2319460e449794ae58eda03942ce85670a9e4dfc28a868307e2553406e828d04e209f4334866d0cde0a0491695d32a5a547435b838107661d1491486f30a465594aea91892ab2309c57284ad094e33041aa8ad295cb331c1aa8adb09422b92613d5d92be632bc61384ad094e19d46608ad303563402657ccc703b60f4c41687d102fa4c6c65755f3a1023c9411d901caab340cc85995d72ab208fc77ac2391de9556688d8fa3285a443a8c4d5592bae527c5bb918916f15566aac84ad2be3129c5e15559978e2f34540955916091a0e34195ef0c8a57c4341828cabe319b430355ef8d0657b630895cb8b9e192aa2cc41328b65744ae5853728b157ae140828c95fb2ec45e08bbd17762dc4251867b113620bc9fb8bbf258e2bf2a8ec7830f0252c4a2d951d03a557a60239218abcf011caf2c5cb2431578e7bb813b2031486601692190411578681d95dfa16e57761319136a2a3098c8a855dba2fa461426c9176ab3b07ecace55cba8b6574400c84d28d631a3c35855998d525662ae1c5cb04110c361868745062556beae58b36a9433bf41328ed8a1334264132900ea10b012402390848d6f1dd43b6874b063e1ada66bc7830f021dec294857b19ae5284a8355518c3619c2967d5af2aa12256ae1878b112a4b3aaecd5d9095a129c5a455d9969e12845ac55d7a16645bc1329032ab97326c1c88c1699b7054c13a4cd7838214a42bd85370a2532be0aa8cae99a30ecc1be4cc7998e334466d8cd72b9611047e555d58f061e04adcc101099d2cbeadc8b1f070a2cbaae9c013004202ca238ccc5182e3374256863108e155363ba876d2a9957463bd85ef2a4655f2ae7d1b319f557360ef88f6a99f1e0c3c094ceab972b040868b38a9c732eca718cdcab93040435555c7ab7627f2a74c48b13a121363c583da8cf71e2c33d447199ba3314238884d29d111c65a68b6308e2213633c884d1125571607d811aab8746dc8d98ce4ab6f56dc5968385163957063c58676ab7f04f47cf55bd8d761bd2addc78b0cee4aec96655b9873a0e1c60455b7873a0e1c60355b58f1606aaad9c09f014a472aad8c3e507c610f2ad7c1df03b629baad6d5ad07120e8459655ad99660e1c5b252f18df6054c395d2f10e555636ac682b88d6f1adc93255ab83a600640b755a9aa560c4a025c04b044d19fe2b0867eab4f102c2e2438f871a0e3c59d55a58ad24b7a0c0c10b0301568e2528d22ab430b747e8559f8c22191aaced58d0051566e0ca81e8ab33041c2695597806201eaacac1b70b39564e773842120815646009802101594f8600693e0aaff3d64abf9114aa0f1dd43bd9506ab1f2b342538ae2ab1b1e0c3c080ff29c1562e59b8c9b072a337a191c127064556262f7841aab0f031424c558589462d5a90dc02d2435560e02c956eab0351848b5557f82763f3aabec5ef08255446a909510aaf726c44dc84a1136955e61c1839907362cc2aa8cabf03ae2cda0c0c3992aa24c540c0557799ba333c2518cc4aadf1e0c3ba87810eda55baabac61908c155ce047808d03a555c630d825c812f025c0e9556fa4fa08da8d5d1ab05b24132ab6c183016555ae01285c109a555a600680170165559e09a951f067d559601c95638166007c08d55618aea4e3aaa7d54f0f79557e00b841683570e74086855503554bce086855f25e546462518441232155760eb92f6aab71dd43b6874b090a1d327e3c4c11f8d55662509542a4b30e6492c55578bce181aaaac01b082d554e07d93a8aaa3076c1cc83d6aa9f05543d3554d8aea0edc3a7554b8b6616e433841ab83ae06ac1eb4c119822303c2208c14aa9304340ef83a10ac222740d5c829105a1f043e881aaa66706e4287496b87d20f94126896a85570aac9995547aa8e2c2c1c38be6916f1e0c3ba87810ef6198445b81f903f654f2aa3c39907062c3aaa2c33b067204c491a553daa7a0cfaaa1c10d1f755506291935487c307cc1f0553f8a4e4dfaa9ec1c106fd54ee3088648aa7305841d882a306f554de0fb81fb067106ae0d5814caa6b1dd43b683b70e9522162c3929f0df221d444255338ac24d2e1b1839502a64d2aa98c6110c954af605e92bca89319aca24552f963e0e846234a918a2e2a42a96c015004602ca600c34b180154ae3c1878123b6046aa94c3a71621549e0b683beaa4b00e408d55238a1e142c0998416aa430fa41f2850aaa3f07ec1f486a90b89236e46d88dd0b89547600680172a37062c0595519854e0ceaa8bc2e1209d544e3b6877b2a25545602d833eaa271ad41ac86f48dfb1bf40ac852eaa231944288550f898a15ea8c4c4c1231154360b184d2aa170ed43a554ef8a2253bc2855509812a0972a83c54d0382144aa82c6f902aa1ca4978d2f102f5540e6108c2f094230a2a80c3a1163953fe2b792dea9fb0d9c12d54fb85464802a7cc135067d04ae09584f4a9ef121432647eb8fd62f82a7ac1b70a9153ce26084f4a9e3078ca264c27894e12b461354ef825e134aa76c1c1067d53ae08688f2a5830e4496054e98abe11c2a73c7c511e553962b3854aa9c7129c66754e18206074aa6ec0c529b9537e2538c2ea9bb023c049944d29621262895c7230e3e) (ReplayFast.packedGroup 6 0x10149b6560b8042118ab04c605018a198c3f694790b22078c05380a32c12202c2c886632c1a1e3c34483f12c1558263bf85f32c1e46ec91681d32c124722b07c7730f1e185436c93eb0e9158363c788a90f0a1c0c916560b8ef2044c0ce819b0e9d09be0ff826eac13141402d8418ac0f1b2c288560587624dc2b01c7950a4e165ab00c41d2b0257fe01e95fd8ba64752afdc5b10b72134c00c8416abf3185423255f78be61e12afac1f7050d57ce009801b00f944762b99380882b136488e405780ae1052af5c1e107b157a6994828eabcf0f9c1f185bb0b5a192424355cfab9e125aaaac5b72aa9257e4af89610051576e2d385b10c91576603e804d00a61272aeac4132b9f106402b87ec98972f9c6258bf6ab93184c32454bf826a4d548fb9363297d4d9e2ff85f901694b361c282470f16196c9668277034e06b49b352cd90061f2c40c882506ca069496655c78f2a47c2ad7c613249156b61f295ae95630d541a48ab0ab1756b4ac5553f97aa2f6c2ad8b02aa3333f465d83a1168547860ce91e099a31c1466854e58e06539297dc6d12a310aae38782aa8cbb197497d54ff8f2a54faa6cc70329fd52d636b94d8a6c717dca5a53058e164c128ecc3b526c51f561f291d883e707cc3ea4b878b222e1a990c3d1264147e625891f8ab6f19bc331828c981f0d546074a918d022a42adad07f047240daad7c5ef0b8943ee23590faab57004400c807eab53179c2e98606a57f11ec95f559d89462792121c2430fe220a2ab3d56723ed56362719170a36f46dcaac8d12ab1312b45ec5559a36e1284691554d829e54d63e283d2968b57645a2551d97b250aea158bc48357038c0d5550f8aaa2f52a6dc76d26fd2d1659f8b4509462cf2a67c10d08823f2e2608fcaa8b351644264c8b99120d3455f4ac199160d34560522fa0be3c6411d900ca0d314645e84ff58bce17543034ba194f62ecc1a58ba09dd741a480e8ff51dd541a68348ff504723bea834cf25047641a27fac23f047a3fd2846d08d245e3d72a2dd5b72b5d516695d95c0a5e72ed4581839d16f519ee33d92cca34f01c40a75189821a4a8a33dd2bb0cf535ce0458d72a0d7136c27291a69fab139c27184d91fa9418e7a08f471d9b139c7664cdb965e306266bc4e9220d1e0611f823b20d506ae0d587830eea1e043bd9260995f0c5cae2830e8ce30c5c194831483571aec0d5867119b61dd43b683f70e9106ae3b686710eea32bc35d83b70766336c338906303561db49bf87750ef61d2437a82e905f656c421e9189013e02942b5828d0eda1dd43a480c301ca335c97980250b82134c45852f38f061dd43c0877b005257249325189aba655a4a96843d051a1dd43bd866f24ca5624a8786aaa0c706ac21a86bb23124bcc2b581ab014a029c3388cdb244e107415d925f0a4a0a3406880c301ca54acaea9062a5e719c43ba876d0d761d228c4ccdb278a1aec8c4526f8be248d28c4c6712a6a55940d587750eda19c4a9a87490a4a336c91395691dea107415d80d10de60c342689063984e2ef491f8cbc9deb17c414092348ce3336c91381ab083a0aec3b6877b2a62120c2428671087a1aec37a955b06b20bec8e280d11dea418c832cf73207a13a481c5063a0c645fc8c184e51f89418e2e68bc11f0519c666d9531090a11f424180a5013e029c98186110c4a489c0d5841d0576034432995eb01ca03742f3842f0d761bccac3955b2a5619c41c0831304e2547c831959d008a309c1fa802d2482486403a85cd0f564584a6d9082a0c74b3cae389c49deb3d0c76684e91e8d3526282854c99cf441c27090fe99b7180c0d54cd78f061e0400b801900b655a40e9856b02dd32f65e0907c996b41a41329050984f3b347a384e11e7d2f0611d95e8843f004410f4bbda06a3dcc270903c95fb08ecaf34a918bce173c303468382360c52336c0471a9111c65dd8bc109462ef20d5c7830eea1e043bd926103550c7e7909019047641920d5d22901ca11c4af580a5013e029c341930301ba1dd43b6877b184e19b42f386070d7616ac2d6831f0ba61d241d9856b299e32f4a9186f5068206ac33accf30a322b320d5cbbf183a308467d8b43197633dc56695db0cea06aa336cc2708e2029404f80a70d064c0c07280dd0eea1db43bd8cb507660a3413e866d0502181c35d85ab0b5a174c3a4856b299e32f4a2c95232b022a4457e95d6952314745484cbd8de632f466b805f026614a266bd59d2b51331e2538bca997b1e0c3c0926f296256aa65ac7750eda32be35d874a984f19bc14644718ef611c43ba87830f024982567c38719b52256ae78ce48d6f275c4ee84ad13f511c635b86830eea1db4329877b159e0a3413e866f0d761bd4a9a874b0e920be4ab483810a9e0fc4a2d847119f62d0c44a8cba983b3d64822823b211511c6ac0847115fb109420f8f3888e3575c57e8471112a2c7257ec51d15292b3e35b828d0cd219b43379233159d2b966578c26959f1a0c07280dd0eea1db435d95350e92547466b46b78d06039406e876d26fe2b9414686530a2a1db42ce866f15fa5534a9695d30d6e1d141d98381050219b42b3877b2aca1bcc9148607062616acac6833d024a2b3c60e8caf197a128c65a8355158932f665b8355158d32be6578ef51dc532be11e823f1fdd30766138caf19c62cf460e8cb52b6a)) (q (ReplayFast.packedGroup 6 0x16142918d331a3e113c2bc857b0f1e4faa42fc4e31cb9215ea248497093a024c066802890ab1e542cb48539aca139c6a048439b32139c759480f89c613a46ca47f98c2a17123f5c857106d1f762c485850116183c22547bb8b1216142c38d27080a347a3d6c79126fd171e331849a8a3f1b3c3dd40538ba6014a25ecea909f23aca25bc855108512d600c811a85ff16142b6857319ed014e2d480770b12014c17f84b508ce173c731846b1c8a372c728851f10ce21843f288550f5a17546db87eb097a18c44408d8300724afa25ac5cf05fe01dc02985a90b12398c2e387db10a6222425b84b501a219cc2ea8db710be11ec72288710c16212c40788471c5a06843ee82651bda5104947835d06ce360c7018f9928f91f76438884b0ff222046c1928f1bda1f740f8485f81a2171c44487eb1c8a182ca4b8e2d108f09a492847eb81a216a46e58e510f5a02c22e3c5a91082217c4388e451b96147c7284563801e01e217fc07700a6173c7318e5d08de1c742c4858505fe39142438871108e210c43e88550ac612dc0b880d101610bfe04980770b9e17546db82ff1ab2038c72e8e630e3a48146209361033613a46c142ff80ee39742e78e6308de1374728871d0baa36dc02985a90b0e39e42e382651bda505c41882711baa08ec3f582ff1c7d171e0498e630b5216242e38465186630bc29e87910e91171e2c28587089a171c60f84051869310673185890b0a1d447168269188a30cc9a88c409cf301dc72e85a92466173c731846f09ba394438e85d51b6e014c2e382ff85fe138c72b4e698072360a17fc42f05fd171e2d485c70b12161c71f936d0092505c1ff8ded106e183413293c09c4f13742748e51273a360a6e2c093007202ba6d0c093015d35be0198e4e90bb06749a345a181a216823eec271051d1686339829480a716a42e78e6300a611bc2358e5d1c8a372c72885a10f5b067422845a18b52372c72892bf0072114228fc68f0b0a161c26180e901de479c6c1405380a638fc20f84211cae35641e4c0e323e5014e0298e51079211462708d828793014c72885cf1cc617546db841d0b52171c9a08d59005a0f2402e8dd5047611443ed9211040e08247168265059a37b4a558e0288a300e442088711c8a1374b228e5c879300b434785af0b5a171c01c83c90fb64844716819b08a200a40488ded04ca46bc15d820a88a31a3c2c2858701d203ec2618e0310ce218c166880f108a082c150887104ca0d747228445a4ce37b21e4c5af0b5a16142c3884110be21c42618e4501d2024c0144053883a0bfc72b84251ab2014c1e492711b050f2620e82ff09ce395a17fc5ab0b4e13e420c801924ed01de734807708ce4f1a03bce6900ee4e846b740778a3e389c734845105fe36842c48585005601dc25a86732452371416b823f1d5e20f442583c90f5a1f74a1a95c30b423b0c22196411d190f262e98dd11cf210ac1e440778a3e389c7348077047e17846e2407790ba1ec442988410a3e389c17f8da1027600ac73484510b1216146e880771cf20014215844507e211dc7464eaf8fca1ec401582d7047e570c6e88ec31cf210ac2ec4de7811a024c3f648718b121614305844290b301d43d8885c8a3f0bfc6d08de71ade114442c851f107121666f38d6f1cd211442c485871d7e39a42e98de71ade114417f8da10b120f2433984b510b2147e43885870de63ae409e851e87930f2430385eb1cf1379e9d08e68879316242c383c90bc6181a228ce69083a57fa17fc2ff1d864f5c73442ff9cd2174c2288e8d1bce01042c485850b0e182c221884305fe3abc9d0964b23a93afe21596489d5f39a42e98041283d1146734845108e6377a228ce690082114422ac5d31065114675f8e6900820f8c2c4858708a21154229844d29ea279468c865128da3ae426b8eaf098a57f41f5c3e307d6569aa7ace6900824aac2cb93810b321da472794f488a33afc734804108a251b475c93811c9e135c757546da55639a2228cebf1cd216242c285871a4e347c22892ab00823ae426b8eaf01fa4a2c2d5946d23a959363cb8596ac9710ac6b796499cf2591e02483fe9bcf591c6f38e8cac8f39a423584691d8611fc75f4de788ce39a40498de7033a3afc23793e91d85379e73480411bcd59160ce92beac871a5c14f564188ea48aab1fc4ab18ed11262248ce4ac7b1acc35c9448ac770f3c3668784ac7307fc317901c8f47026c3d1563180ba58c2b1bc5ff0bf217128d8c7970cc616740dd849ca00f004c01080ae846f46c411b4f99a00e0b8c1668f98ac6b28840368a72ac672a7c0358a34ac6317dc20b4a45948a01ac568562f80e201bc50346d38da614429adc36d26b5401e7b982cf200d58b635182b2a06b1a9435087849777137481a42f985f2048a51fcac5147e01ac5dd562b8d361a643c2562983b20ea40be56278e0a0dfab12c1e12c470e7c1ec52dd83c212a496e5621822a045c954529383c20e141ec4e21817a4a4a70fce211c3e074a903c10d0a32053490384f4ac3f05ec37f882707a5587636486c70b8919f6259878b07fa1ee433e561b8c2e5102b0cc3f909ed03660f080d8a4d7078405d878b0cb212ac93556178d96585620291d303921272964c1e100d6036696480d8a6bb07749ae47c58f8a2132b09c75707b558462fe86030169583e3c68748ac1b) (q (ReplayFast.packedGroup 6 0x1dcc3ba84d10de61fb419d8adf16a6332c647834b2a91052e00385270f2a148c00185890b0e16742b2814b15aa2b2456f84ad095e2bac2e38a0a8297000c29185270f2a001c965859d0aca052c2c4858716962d045a984ad095e2d7c2e38a188297014c29380070aca0fbc3ca92cb021a052c08e8d828297014c29380070aca0fbc2a785230006145403b85890b0e052c1c08395074232644dd8cb9199626f466182ab095e512424d8a3a829704343578761035e06a40d8875b0b0e19fc39587cd0f82052c0348ce1060b11ac722406980d201c47228d831c5a11ac4388305109636dc3f295c2800f149c29180030b0a06bc0d4875b0b0e33c457387991a0e001c2b9857116b634ac66983a10cfe1bfc96147078f221c1a41cc4691cb91e662c385850b12345c25684af1a52171c52a47078ace5654a72445988d6398a229c2972695109e24b87ed09f2103c0e182030a990a9ea83849684071c1c38585c481d3198c3f64003854e148c07480532792080c15380e900060f9c02980771cba11642c48d030b0a343c4ee84f9098e131442b87991cd1080e15380e900a601dc2c1845308de4f2c69e8e630c2a080c213845989ba3942229c0e900a64f240018e5c884f13ec29e86870c950a9e074800300ee161c15384531a121164213842f26da10d472e858708de157c2ae84dd1b06398c5ae8d2f1ca249a40cd87fb09a237b47168cad06be380a22cc4530b0e0a9c2c28d2708ae27b4074800307ce014c03b85830b260fbcb0e848f1cba34f437784591c4d1e860358bd088a7149c15380e900060f9c02980770b0a160c2c383ef0f32114c4ed8d0719c2115c3ca86df0b3a4ae40de8a490966342c331963708b31c1c3c244538b0a161c3ca859d257207942298cf1168211642af92f51b31114e2c384af1432157c72e4427886a1e62153c0e9000616242c38cff0b0e162468c87950a4e4ae467484af149d03a6213844d08a6000c15385870b1234642938d8115be33a4527806d01d10a9e2c38589084e11342298d1913c6000c1f387950a4e36049658ce9149e2d4c25985611a360a9c68e44538a46109c22684530006014c03b85890b06279437788391a7e1e8475484e11cba4aac6cc47a187ce1e8241cc589084e11342928ced0dde279422983e700a601dc2c184dd09d2140469e8e510f4314f42628c328f3313a472e44bd89d2138425e8e748923031424e44278006001c2c28523084e336223cc58519ee162468f8d330966296c06286072aae219a213c07700a6000c00385250b0a148c37985891a3e113c67b8aef07ce11e452d80c509221e642138e228f33014c03b84dd09d2140472884f910c1140621b92ab1a82364421084f91b0d124e02091d489231614291852519ee162468f89f528f20a9c280840f1a6a17143578c7d0b0a2bbc28a81b10eb61bcc97d8bd5156201c498087211c4511e600180070a4a16142918cf713ea2bbc1f3851500ee06c43ad80d1096601b469980e9054e34d43909301084f0d545ea42a78f26190c9b3874881d347cc6b440078a2a16242c281a90362161c68b8d27000e34a49c79343236229545ad83f915ce149c678806d021a052c3e1883f084d001e2c285871a4e149c6c08cf109662952001c5850b0e11e400180071a4e15cc2b88b5b1a562b9c08685850b0e349c573852719e214540d481b1179e01c40a587c110524b8c66940078b12161c2b2844d1a31000e23c8491000616242c385271a31000e02984930a664f2472880770922124c217936d08ae014c21d93c9083a0f9c2c285870d1e38fc3cc883d10721ec43d084c309c2000c00380e901ea35646c18e03188201d42fe81fb087635642e282a70de6375411e8e14988303446e242a7846248d41538dd68f3316242c383ff00923562249c49108f216142c385271a4d124623c85890b0a161c24885930926341c68b8cf1095a12bc694947914a9164e2c485871a12346467984ad095e34b4a3c8a56892714ec299849108f2014c03b85890b06161c2ca83ef092633a469e8e3f1ca210842708d591b06488c9384493892214cc02983ef00ee14e42c985690b2a1e642498e5109c2360c01c952a8f33160c24e81cf0dbe1e12248c4790b0a161c3cc8d090922341a3ccc47907ce16242c38c410a72372c2488d1919e6123c7468799095a34b23ccc58713da014c2c1961d0f313a3602993c91a79124629d847900a6160c2ca83ef1cf212442f594b11a7a074a73cc5eb0825372e2d884570825310623c80530b1216142c185871a2e349c2478593245a16c430e8419001a4f2491492bf0dbe0674089878490cf17ac24e4861aaae127223cc47910c211ec91644798a7214cc43083e700a601dc2c4858310ce11cc23c85650ad6113469e8e511cc6279469284e10e3e147c3578d831c5a31dc17886ef0d5630cea3485c490cf148c433487d8026009408d486790fa219c03b80530a664f2472884e11b0634f429c88610b06116429286b700720f9c28f86510a26123c8f6487d90c248ca433c5250a72218402983ef246634f42c186630e2d218630e861910c2114c22b886700a616242c185230a4a33b41f795591a7a1c5a433c5890a46340a430c61510fa218402993c91cc5218643e886710c121f62c48585089e148c68f48678a46161468786311879218630a861d0b12) (ReplayFast.packedGroup 6 0x1a4001847909931e549bf447980d2000c42a806908f2000c02985890b0a160c2b984c923e206f42e3859515c22d5452887070a3a04340368d951ade35922cac6630b29171e0348003099215c42b9847900a6161438386cf15e2171c28e80811ac91c1e8f881bd037216242c285830b0e33c467586cb2c0e16549c2840f0eea2e1a367c0030b0a161c2598a5f14aa28f450d8a0d0d9614749c283412a91171e67c8a5d00da2bc22cac3e9206a12743f684cd09a6103c22780250b8913263ca806888f3000c0dd95c688a712c452040698006014c03b85890b0a161c6938d1f00d233dc2298411081e140c23c8595039e03140648a5b096634cc264801109a6160c3c99034899316144fa85871a4e0fa42c180290992041c07e85c5101e22a44218d350afa06843578c7d10160c522cac4790b0a161c69384530a0601a467b800300a601dc2e38d0f095a34cc2ca86aba5160fbc72b84e71b0516562c186a507de1e4c2ca45c78b12161468f84790fda161c69384530a06103c03489f507d2014c2c1844f0b8a1a9430387930f0a58ec5ea83d10086324c10c8c5688f3161403485890b8e347a229c58500d233dc2c48d1f07d2014c22985010939114e2c289f50b12347c2c38d270006014c0e480c50da6144452d877b0d9e12bc24b85c5089e343a034c5850b12347c3dd936d18ae000c2c38d2726aa324c029807700d2343c2298d330962296cac380c5093a1dec30c851108c6560c007883317aa08646ea44538b12161468f85871a4e198cb0b40698b0a162468f87bb26da315c2c38d2726aa324c4fa83e928d601a40e48651026612741f6956f087a00cc5ea82ab84323e0a034c6d323a61dec3678497000f113c2e240038b1216142c38003000e01a46938d1f0ea60aac27c84972b0e198c14742ab8006001c2c4858500d2347c3a982ab0fda0314145445188a23942155c585000e01a400185871a4e162468f814b0f76198c02984788297125c24c877b0392144a034c003055601a40a5842f084f125c24c8775038615320a5c2ab0006109c24b80030556109c25e958707d2001c0298663029615ac15384c5289227ec46884b113b90a9e2c382a71a59109e2178068854f161cac384bd14ae15ac2588d0882970fa403482ab000e000c02980770b0e14944f68d2f28921abc63d842f0b0e1d4cac3849914ae0724066858715d23154379843b25f62f449378c9100d608646a540698556001c00180530b0e01a415383e9084e114c69789ff0295114e1558003000e01a415384270cc60fa40298453097a15ac2c986b70295114e00182ab000e01a415384270cc619ac029858709f233cc20c8d2d001a12b48ea8d090ad62a4424344278b0e1fb424b81c3018a13e452b8d2f19e612bc96b8d08854f01a415580070006014c22982a707ca1aac3f68427038627fc381854c8d570aac2e3c0530a03198caab4453886e161c6978cf30e0615ac2a68d09038612b43f686631a5901a600385290006171c0d8807700a6001c15585010d5e145415383e508a61fb421380c50026275c4c789ab11a2475425788f713ba01a42b6891888a7000c15585c7054e13fc1f281b1000e014c0d487750e36114c4eb8b43194251243558acd052e0434a99445380a6001c1558077000614042a785c703620a9c1f284ff0eea1c6c22987130b02153420886af0a2a12cc38387990026263c4d5891923aa01a447b479982ce05ac1f280a50051114e3318775035227ec6588b632892114c57947078eea06a44688a1d1472512450784538d56043422945c780a6000c00382ab07d214a427c84c5092e561c331944913ae234425989fa8a8b125cac3866314ae12cc6964501886e12f427c8528897b125c24c8775268910de2a285470eea4d3a155c0070006014c2c485871a3227944f386cb0b8e0aac2a28547040607042f58512855701dc02985870b12001c68c82ab1a4a14942e38ae319da1abc0018515097e131438384370a0213a425e84211ad11c1e2c492d1195233b463b89e713ca01a45ab92df0e1658dc8db80a7272d01a62b080688b8f162400385871a3201dc1558d2515c6149467686af18ee279c4f280030a2a014c2c1854f0e0e131429a87990b8e15b45ab806919520f3438b86ef28d2181a38bc6610e2d171e00385890b0e34642928ced0d96279c4f280530b06340caac87930b8d01a608680688f331c1c25f8589000e161c68c8ae30a4a33b402983ef0ada2d5c08685008e0f153c2c480070b0e346403b82ab1a4a2b8c2928ced0d5e31dc001851500a61c1c2b68b57021a06c465483f700d106c60b692f880d306bc0d481b10eb60e54978817b00d21efa383c0070b12161c68c82ab0a4a33b44f389e50006014c2c08d032ab21c6c2fc82028557001c001805329b21c0c155856b0e0e15349e481670e5716245ab8ae3021a54946c147078b12001c0298003055615aca6c8b570e06161c68c84fb098a1c1c21a8ae3021a47846c147078b12340c4f389e50b0633b41f795590f1e171e33085959a7a1e12155c7030a8a152c0e285870b12346426284fb0e06279c4f285830dde1d24a2e878482971314a2440078006148c293800702961c1c2c4858719ea34749a88d0d095a12bc69885c714b1052e3ca80072596148c00185150b12161c0a581b7037206ec2ca854b0a8e))))) (q (q (q (ReplayFast.packedGroup 6 0xfa402980770b06073c24a82a724f61a8401f8c7b0d5e4934697403f854e110c0648587006e05ac20289ed02ce0fa420480fd005200fc24a8583039e04240298069080e080c03b8003086e1efc0e1854b0a9e13440d781a9022e2d74574924917a20c3c66a83550702587a153c053000601a401b844302ce0fa4062859302d6101403b84330b0e214c3d08ae882d7059c1f4844300ee000c03484370f7e1d4c01b80530b06161c21e84bd092e126429b877b0f06198c0dd81c90192474c15389ed18aa34bca2486af099631ec99e951317a24a041558c9082cf01dc0018069086e1efc221842700ee000c03484370f7e110c228803700a6161c1f284050812101c4f682030a9a05ac0b38039005110de21b807700a6000c03484430a120f8c01b842b092e561c24c877b0b26072406480cd23a6110c33183e3006e01a4029858713da512469684cb005212c41f68d088b27161c4688a57080a1314383443780ee014c0018069088614241fb84368a1311344198041101e210c299845b88b6139c2708ea488b7365426c8d90888700dc034800300a616242c38d190a121f342218593081607041fb854a8887142401b842b0b12014c00180690b0e34644f289e708b61f3420e858504061f3c26285c50c121eec7388d651d0601241ff8837108a110c3ee846b1bf2185c75b47bb8b12279c4f280530b0e34640348077000600dc28487cd08b6080c3e784e3107e214c3dd8d68907f1624029800300d200dc2c38d1913ca279c28487cd00ee138c10187cf098a1714304842b083a161441f8e871cea210c02483ff008220dc419884508ce110a41fc05307ee14223ddc5870b12346426383c7008215ac3dd8d248f9f15340e0842b0a191f3602991ad0a1301a400180770a121efe72b84e309b239742998e508a13162401b87650352142469286051a462f2c57187bf0682333ca2c862f185d1efe2c48ccf06aa38523ddc5890c0a348c5e587650b1206a4571811b0ada340c667862d06aa5162395c3a9185d14262c385891a3201a428484c729b21caa284c58900a6000c034845b006e10f42f585871a3227944f382030a9a0704229445b80ee014c0018069006e10e42c489e713ca161c68c8583291e164c284850d0a1611440e081b9039604bc28f854d08b64cf2284c0310a11164e2c489e713ca17f410145098b0e162468c89e713ca1424328813300d200dc21c84c700f202742c48ae316ae046c0868d828a13000c2c385892c0e346217fc56d1c9d00de00180530b120bfc67685090dfe00dc2c9841f084a35722c9ce7108423592284c5eb0b120bfc2848cec8a8b1b2ca914509882e0034a40800300a6475438d42ff80d2000c02987650b0606a43ad850907d21514262859313ae51243838503081e080c2e284570ea61fb462881c3039e03142a5878514861e4c67d84b119ca0bfc96b8cbb2a3256ecaf58625104a188c3e593188e0f512424b849d08ae072436985c48b2714240348545098a0fa400180530b261bfc1f791d5089a004ca2484968dff395c20f8e3e8b271424034800300a601dc2c9844d0a660fbc42f8e568b27014c9ea8545081e1424281806907d2014c37f87070a021fb406286071a7a160c2c946ff8006395a2c9c7930f0a57cc101454580d2000c2c38cf30b2611342a286ff0f3317ac9d9871a8dff161c67980690b26113437f85458b0e151237fc0530bd6379420c45938b0e164c679450980d2161c2848cf30dfe11342c9c5930bd6000c0298419276600341f9871b9cae1c1e2128d588dff01a402986ff0a9a070c28087ec8dff01a42c3850913da27bc0298775040617ac24b450980d2000c0bc85090ef616563ba848f2716143a284c00302f2103c1f2806900a616540e487ed089a1424101801313ae23dc1f9851d1cad142600181790b2a1424207858303961e1402987930c0d1656001845282f3143428581c90ef61272034c17900d2000c02980770b0a161c69386cb0a162bbc3dd8cf70a3a3a942708e57092636520bcc0030b0a161c0bc86ff0b2a34aa37fc06900061b3eae386cb26650f5e98483d68d574c541eb45c7ac1617120bcc00300d24b1c3c8859726fe47c42a78571037205e4229c6cb0a1d05e60dd81b700d2000c03b85890b0a06bc0d4875b0b0e345c6698b5b14aa341c57384af096233c4694817923be198c37f87ed104e1e8c229811d19a230d49498caa88a710ac5cf4069800616142c3806908a6171c69592c70f22133c2cb937f0022007c2b880ac8b8f000c03484530b2b1e54276c5870b0a334c9218b5b074213b437f882725c513b62c2858715ce06bc0d4867e88a7000c03484530b1216140d781a908f210142818ccd09da3484ae38795270a07942cb8ae106822d542a7810d0742587a276c5850b12114c001806908f2101466684bf035e06a40d9875b258e1e445aa859726fe153c5288ae1021a05e43e687cf0dfe21a43da882709da034c0a383da88f3571c0dc960688a701a400184790f2a490c229857f0b2d114e2c28479000601a426484530f2a47c40de83e90b12160c2c3859519e233ac4ea86cb0cc64d9c3c245958b0a11e403b800300d21324229879523e206f402985950b12161468084af14a116562c18663206a1aaa229c59519f2114c67145958b2a29742568a4a8b2b12bc2598d1088f3) (ReplayFast.packedGroup 6 0x10ca029c1670b12001c2c28d1f015215b4681856f00a6279c4f2858302f246cc6918d3d036616e438587168367001ca4683050c9e398a0bcc589000e161c2928d1882cf02a49ee80028153000c00385890b0a347c2c38d1913ca279c02980a902ce4c140e7803d014219448ea852507d5059e0548053278902a600180070b12161468f81cf02c6014c0b38c2f01521894243817904ca09a422285890b0a347c0e78e2d076a0ec43604179a44e36da054c589000e000c2c28d1f039e058c054816780a6162400389e713ca161468f80031a0605e441c81670b6248cc72241678406059c2a540a98006001c2c485851a3e073c0b1805313ce27942c38d19035206cc98280a1015217146178e6308fa4b7c2a392d1098e32a412f8029045a333c3ac8c52886f5154221440783ce1662003c00700061dc43b687690b0647d20e7c69b0d3a519a03bc16d0e1e0dea003c077000e161c574800700ee16142c38d270006073c5ae840718f6043c22c8d2f23924c8c69c843688b3161c03b80070006101c63d8459074a30da22cc7130b0e01dc0038003080e31ec08781cf16ba161469380530d821a6c34e8459112e519c331959f1a1234b43168d9d033e38ea22cc5830d361a74b1594671a72067c69d44078b0e073c5ae89ed13de161469386ad0ec206a43ad86bd0d761ad4697944919aa116420388af105e227422dc35517a1101e4f689ef0e521c9c2a7855d0c4a34242268897092e121c101803d080e475222cc5871a5e0e7c61b41cf8b0e073c66a44378b0e27b44f785851a4e160c381963d2c761e1464886dd068e35ea0e7c10d02e2161c4f689ef0b0a349c3b08583035e06a43ad81cf1a5e1c0cb1e86bb18f604741a88d391af61b743c24077800e000c2c281a90eb6161c03b85270b2e490c9bf854f086e13b45738cd316b634ac35d8c7903030d440c044378a9e001c00186ad0ec206bc3ad858726a2159c21b845914da2af450583a126924e4222cc00700061d840d781a90eb6161c0e78b4b143212c43028b5e886f161c6868a590962181469841cf8d5a072c1d083a9182501de003800300ee4d440b586e92596000c3568761035e06a43ad85870b2e159c0e78cb916822b2467a840f8742072a0e7c7990dfd01de00385850b0e33c4573851d006e490c9bf8b5b14aa04340368d95250e3592003c007037607240e780c500ee103c00185850b06296c21b8cf7096634cc331962b0dd210dc36580030a1e134c008930f0cc6576438d44378d9614948e94077800e06ec03b840f8a4647c203bc437000e01dc365840e8887339452184b119f5103e06281cf0392160c3c2845907ca103c20280030886174410144598a2614f424b444393ba275c25788d080ef10dc2268497081e10141f2800726a2073c2c180032c56033406281c90d961e1438580770dd2143c29a84870bae565c2e2871b13ad10de00381c900061dec24a86e90a2105e60bc8e5c854f289c2588bd8839715849a4867e82f311bc731416b8bba0fba03bc5dd23aa004c2e24007800e00de3748002800f000c2c28587006e001c3bd86670cde01dc346869f0d3a05e42878405091e06e48f88cf715de14747418ea51c0e03d42618863108a1f74a0b8df880ef1deca908667000653bc202841100ee17748ea80132b5901de001816b0ba25122003c0370006160c3f6849d00ee10142078411000e05ac2e88003000e0f9c2c185c50c3a113c0e591f1037a47d20e5c58519ee343c38d84af01c6296a0b5c585002627544fa871b26fe01ea003c3e70bba47541f78013000d059e1f385d70ff101deb15869d02cd00de01b805300ed059e34c81cb0a1d01de3f6844d093a10141f785831a7a395c03b8e510a0614f43c240778b0634f426b8e5d0a7201a6365878480a7174400140378006174400180530d3a1deca9086670cd600dc2e240538ef616540bc40378cce19ac3bd81f72ace00dc233805326fe490cac8405383ee19bc0018983133623dc3758945069a08646e740378eea00dc0e081b923e227742268d49093100de00986630ef6474c8ea803726a2275c4fd84b30e36038c468403793ba277c4e7937f0966233a001c07700a6000c034803702d60a9c8f881bb086e059c3f68499080a140221bc03700060a9c8f881b902d6581c2218053000601a401b82a702d60f9422c803700060a9c8f881bd00d2165c2b2816b00a6160c36586cf0a6a1144343843688b347c40de85970aca16242c189d90d961b3c29a84c50cc21e12221c03700060a9c8f881bd037201a42cb85670aca4dfc0b580530b061b2cb03948f0d9e14d43c2959f08a210dc221445188560fba221c58915a6291c5e1806b1ab110de03b8053000601a401b82a70b2e159421385330f7e0f1c22d44338dfe523c38d42ab8eda1dacb0a42a78f2a00da0b5c0370f2a000c01b80690b12161c2cb937f0aca05ac5278cff096212bc68d860519d105ae01b800323e206ec03485970ace1594921805300ee05ac15387bf0fda199c33186470556109e22c8e44855706bc0d4858719862d2c56a83a125c64c5433f42a787de1424215849882d700dc00180690b2e159c2b2937f0b0e296468684b1095e34c43028cf482cf14243df403780d2000c03b8443086e1efc01b95b70fd900fea6c811c806f161c221803702d610144f6840702ce)) (q (ReplayFast.packedGroup 6 0xb84805453d8f0a14f438b48978be61b2c9d943c39f320f0a433c351068e2e72431c6110c261e12430c6d72acd217e34e86c090af0b64168915290a706749c0484388d640c241fc10723ed20e63ca924288a704bc229480f8d661ae42e247f9a26a1f767d584e722710e9e1d38c9e8fb343fc26c91068f9f3f142718fc08f9b11f45c440bf818a02fc23047bf8f2215c42cb47bb86be1f6412947a1a9fe01e23ccc0c501d11d963ca852326fd1d863b08765143e01c4502476580de01b4538476196e228ac0358a8c8eb71b5ca7c43c3878640f23acc5332b311d0620284908e57011c395453b8a7605ba395c23d265d14e630e853908c51c962ff961c8e37026c310825c8e2f40d426947078a66134a37fc2cd05be0b8c7cb46998d320b2c16e90d08d333edc1628f9c8c9f156c9a646478b5216e4360463986964c92288c0f10ba600f48ea86050a21178e9ee81a28bbf4e9cabc838f165516666318c6d070a2fda2cac26917ed0f1e24083c68b27474418a45838d460ae22b7c4ab0cf515b613f92348ac70da415c449b83ce024c24d876d0f0619aca6e937e8a9b078c0d141a7880a10f423b958681b7182c235863881ab03540d380da8a230f44146450995e62b642518ae28a071e240aa855b04e913d60f080bb252e511204bc5a70b661b0204ac259012a025a276c5350999132e6738fa0898f566412644c5936a26cc01444c383be4cda25ec0f52c85092e07a824a892b56dc248448f8b7a16bc327445988b230b41c48c0488b30e7c1c28ca6888b18bc72d4443aa42143c0e980fd27050f0e0fe8f9921ae0b2c7e243618b7616b4323429f83f257d2139d35526c652d2110c3cf025a53840f7c6cd067503c60f780f108b248a41e6822102264edc7008deb06be11120f7c459245236d43b881bd079e0f442218e2b02264edc2478deb04ca091c73081ef0b3a3132078c2bb08b248a46da8d3d00860f0c1e783d10442380424a8bdf17f6044c9db81091bd60d7c1b082731c560bec184819b1c26399c58682390b9a1a440ed820502ee1f6c3e488090f4e03c414f44958442380491480430636384c24a8e2b05f6044a24ac45906be35b222cd2290226116402183cd07a24824247c043079a110c7158221033638041dc831b05f6384a22cd22902260f3c1e68bf9088638ac9148db50086116417d8e1304722e6a22cc3cf079a2fe42218445a76238aa221d2291b6a09a41318e61262237aa219c3cd079e0bb41584427a2fa3f0c26d9176881f077c0f08a0e81df397c07785e11b8503be72f83eb01de39da1f5c58f0b2210ac73c40ef9cbe50447448e99091603bc2c58591185d0f7e00b856281df397c07785dd07be10749ea43df9d3203bc2ee803d07be39dc21591d487bf03bc9eb8ebd04d238e41328dfb01220f7ca088e890b96122c1f585df1b35102e184811c87d735ac02492791d56374c71283eb0dda3ad21f5c58f0b2204f4a0143dfa4f23aac624947b1d6a066c26d8d9a81df03bc6fd82651d7a4f5c72f422d81c60a52077cec107d60b8c07793e51d120f7c11685cd0122397c2078e0b084e202462c82a10bc6102c1ae94311bc5109e171802f0b9a1f6c1048433084e20c46f144338b9a0b8c01787db0412103c0e6877d0b62109c6f1827b04620cec27386f31d69109e11d93a11ad5103e9dc84e11d55102e2c785910bca39dc215841287d70fac30b85cf0d12192c2418e5e87d73b041f58d9b27ca024401c819b0166121c96d92ab1d56136475a43eb8eee1dbc71c874d04d23af4182c617041f173c344864881df03bc076820e845b1a44347820f9c164ee475541cf88ee00f405641cb82c607942b481a2835f154c45541a98d96142a0bcc7570eaa130427a852f00a721d44364037aa9e0532003c2f32401000e01b8003000e4f740e5400780a6001c00186ad0ec216242c281af03521d6c0bc8ccd0396083c69081cf2b8d083e0298007000616242c285710e82340491c8426839f2b840f2840f16a9072e42a805282f3000c2e8805307d605e400385890b0e072cae381b9039e2d4c2058b3e839f014c107800700061ab43b08589035e06a43ad81cf081633bc65b840f158d073e029820f000e000c35687610b1206bc0d4875b0b0e0c120e5c05307d6083c00380030ec216240d781a90eb6161c0e581cf199608b45a943eb8ad24e02116cd1d0d5a08b20e7c0030d321a7434d85b9000e143c0e0854d291a15220e5c053041e001c00186ad0ec216240d781a90eb6571c0f281cb13d2244c476840f136d072e2c3875b035206bc2c487610006001c02981cb07d2083c10181cf0b89083e3c885670b2d073e2c3875b035206bc2c487610006001c02981cb2b8e06f435685830f2a165c2998565039e083c21386110f0a1b2c182cccb1a3a08b62078ade841f3304682840f15a5073e029879503ca079c0de80070b12160c2c38b53142e2d2436584b10f0a197c5ac41cbab8e07940db86ad03961b3c6658d1d15be103c5a941cb8ace083a029c007000616240298ae30b122d5c3568761035e06a43ad810d0dd62f2c0e58d250d7631dc08e83531af5072e39581ca836747540b3c00d12ad02a6020811a80a7001c2c4816700a605e467685851a3e02a42b68d030ade34942a780030d5a1d943b0875b199e1814691862d0e4a494cae04179800e) (ReplayFast.packedGroup 6 0x1fc1f183e51e710f9e053857886c3098420e888284c301ec056801d002a098447485270f42170a130c8f900f701ec2ab94ff04c224dc1aa814a84c3155c03d94ff0b5a16d4303855700f60d8444c83e7004616ec144826102960d54497867f124e1e9c123892280f74a2405685c300f6149c2abc14b06aa251a03dc28b003a005403d83e5093e155c1a5835524e6166c462893709520fec0368f488f931dd43a647a787c60f9485843e782960d2c1aa892b02960d441aa892907ce052c1aa835d0f4e1fd21f3c3e507d209340a5835507ce06c405680d10f9212244a1893f2512170c4a38527126e19fc03684c11e951f260a5835106aa0d743e487f512511f2624f893c8f4f231414485ad0b6a181ca7f89468b0b1b3419e41778f4e1f240bb40378b0a043401b47f5990a24bc15187f4922b06742be45598ee61d320d7c1550ab20e7413a40538256014c0d748ed83be2132095c4c10255232e15183108b370f941f4893f049a24aa056c515143a02b22b7c6590add02b605685150b3627bc9c0859b122a16ec2da85ad0b7e23c4056802707c600541f4811b021a3f0426b8fbc8b3702b428a885511d902b6465859b11da02b2465c59b119602b2487c3a10a05166e28a8a1c815b052c48780ad13e627bc2b8859a815b27bc48a83a10f1216ec2da85ad0b7e23c40ef854f0a2a009c01183e3002a0fa408d810d173e1474a8289d313d653fc2b280ac8b3714542cd952c92671a5c07a465d87f61972465c8cb0a32145c47448cb8a2a53fc465490f8a2a20e44f748ed8a3223e2473d3a32bd5232e1f183e5251210f2452c78907a922160e387849097170c07192888feb0d0410ac6cd067103d607a835f05421fd410a444b82c20dda005c00b1096112a43bc2891909214616f82dd1fb51f5e4dd88ec8fa7432416691268dff0f8c1f3916707ca45748b5848b12ce127c1b08893051d18de01685cb0c6e081a33fc93f07f624f22e1c3e307ca5604ad885ad0cfe265c2e192270b5a56c42da86070d121bfc49b8027003a008c2dd801511d201ac466828912be25f412e821920ae3fc413290908cff19fc37fc3e71ea60f947a695b10b5a16d4303889329d23d6233fc67f254e0d64ad886ff126e0f941f3911122120c7c642849f241e274237fc9370b5a16d41f283e7047e410c8208607208a224ca74467fab620f8c4c6867f206e24dc0ff89608cff16b400a91ce89e31dcc3b486f4898b1e34ade404b8bca012a0a5c14b13890d861f283e72b0d052e1b0814b139a009c00a83e507ce0fa498187910dfe26d44e084c513624dfc2909587258e239c08d89bd1372533c48744c58296273437f89c106c24c0c4da83e507ce1074ac389b908821f4a1b0c5570526052c4e6801d002a009c01184f1098a0d842b889c486c3052c4e6801d002a009c01184f1098a190c1b044f1938a119c50b814b938a13c44878713029615cc4f1436187c60f9c243414b829613c44878a0d13821c4c4da867f139218b41b089c90f0e155c4bd83e507ce561c8fc88ca86c30d844e489b507ce46444dc467f89e2243c4da8a0d138207943eb414b89e2243c50689c103ca19fc4da814b0faf224c4dc8441129e1f4a0a5c4f1121e19fc4da8a0d13821c4c1f283e707d227241b0862d232226e40a59587137a232c26084b1232d19fe47381dd014e232a278c9c51266155c4bd83e507ce25744e48899137a19fc4e084f1253e232c43b94ff10a226c4ac392bd137119fe3ca856513d913c60aa858503b2155c4bd80b90cb61e1c499846707960f941f383e9253e1304442887710ea19fc3eb880510a20e542789255288a461c1d488a492bb24cc50c88e7112626e40b88027002a0f941f4938f271a53fc2b285231362046c4e089bd021a0fec7e3493382e254b2449c3e507ce279a2abc8930aae27344f489a31266272424f89b90b5a16ec1f283e712ba0efc324862f227e450c245914893d3268c4498557139a24cc4e48787121e0f9c1f481b11382156c4ae862f269a075c47349a38aae224c4e6890f07522572499c2891265224e2ab890f093e26e44998027002a0f9c1f489c526061e444da86ff138211043e9937f0a42239c08d89bd021a3f2a3e9c3e307ce55ec8b146ff8ace1f4a2abc933051224cc4ae86ff139a272424f89b90b5a16ec32483e707d2155c0d889c1014e26d431783e72321155e4ae89cd13921e1c32c89a30726029c4da84a3288e155c44989c1111e27a42a78a2a8dff24cc1f394d91382257424f89b90512272437f80a7136a18c48c846ff8b5a16ec053864a8d331bfc34c4a39866208d24cec3e507d2049c094899d049a27ba515c62f2729220e2d685b50c0d1f4e1f383e9110519fe43d87d30cfe239a50bca17139928763659520926724cc0118015015d24ce4998a191389286e151830e94334ca401180150155285e0118015258e02b2506c56913d1282e29387be91331b2c291952081ab22643db80d492674a2446589331392127c4dc84ab07c63cf224fc66f07ca0f9c067849e9267232c473806b126528161f283e70cc6127a4f6d59526a527a60b1935293cf198c24b49e3a652579a4edce430e0a0bdc3a649d9854607ba4eac6a50999273ea65831693770e842ef48ed8bbe55e49d648cf8ac22d32457c8af05be1a62457c8af1ef60b247b648af858e))) (q (q (ReplayFast.packedGroup 6 0x26ac1c283d306820d2419b899a8b7f16ec14f828907d223422b5c5bb053e0a241f488d10b760a7c1f485bf13ca12a430289d6888b589c1dc42e78f12589214fc5bb05ce224444188cd0b7a16bc14a80c3053e192c22280e32ba615ac0d086eb287e1e82466c2e707d22772448c3e913ba0fa44fd83e90b7616fcace488385ce16f42dd8295088a030c14f87750eda16bc32583e90dd61d2c07192450ad707d40fb908c888b07d40fb80e315c90b9e14a83e90b5e16f422282e70c9227ec2dd83e90ad625bc1f4862f13fd15ae441856b014e2242441c07d0dff029c1df456b83ea07dc81590750476038c79a42e7888a01f42dd80c3053e1dd43b683e9035615ac05383b90e9a1ab44e185bb01860a7c3bd83e903f607dc4fd82e706820d3c1a4833913110b9e2dd889107d24ddc41488110dfe25bc4c781ff05cd1bfe1f48919131e042c47b467fab824aec9bb44458b760fa405388910cfe11144e1467f93ea155448c444587d227ec1f4878b13ea234c48c43e98b7616bc2de83e90cfe220c98181e70186192414f876d25724b4c8f8854f0aca224422280e30dfe23344e389590c5e272a466c8cd1236280428189f6919b1e2c466891d13f2234e0aa8274919b18bc462c9030a0625b2222c8ff129224c448f894b1282076c222402383c21e2c0114891870222444608959121a0e444d048c19182240c1c3895491830e141ce890a91330784426489392b2272c1c989a0912307ec0fc837706f2070c3ba829e91070fa42dd867f052921de2d785b70c0d212e00985af23a919fe010801305124ca405543e98b760fa433f47f58f2a16723e2c1c9050d15be0f0856e87d30fa480347a7871257aa1f4c5bd0b7e008423085af0512030c14f864b0eda1dd4ae980e32b4a4b1c9bf83e90dfe1e863d089710c6628023d0c6310c5a25ca37fc1f503ee1bcc77543e98b7a00842308949127625041f491908cff16ec2d785bd200e0a2406189b313be0a7c32589390eda1dd44b181f503ee07e4ae980e3248e4b1c9b889e108b218bc99a45c386aa4b222dfc0cf0cde0a7a029c6c500a516ee14685bf0b76574c0d09343130516fe2e185bb0c9e19fc2df807d077d19fe00980210c9e19fc055464f814e0a2a2e1c97903be237a2dfc987130225e42e1894d0b7e18bc4c287a10a06241a2dfc9790f12170c3278907014e57a44c145bb8b7e2e042df85af0b7a37244c189790dfe241c0ed85bf0c4a170c2d785bd0b764c0c4c386491cb64e3c2b289808dff16fc2de86ff0b5e192424787a1a652260a37fd2c7130516fe14585bf0b8607d437f902b129a16f4053902512fe18c4319846f08d626144c3902920465824a4645bfaba6004c01080ab120e16fc33f89868b7f170c4bc87890a06260403e89770b7e260a37fc28b03ee170c4a687a104ca41d407186ff1e691e8614585c303f207dc82980e31dfe1bfe11d89248b8725344bc8385073e0e5c4bb89870b8625d2372c7870c5e1c9a36dc787145501f60b6807c8cff4c0c4c145c383f607e41d9929c8b7f0e1c0a982750b774c0c2b089868b6b19a414345ad848e196c44886768b4700549b39260853b0fec427886b091a1d8ca4e4227844e168c14e459b86f60ddc30f94168aaf09ec1464513954e18bc554449f8db61b943c243e992722524316894a87ab1e2499383d487c70f8cac043e5802a1c24386963687c70f8c79c841f1e790f8e211842522b1098626c9174849b138c26b9178829715542b08d34815b0e54636407d83f607e4387837e80f71e2c9d54023a81e213200ec5130a51005613080230a4e00744ce801500f602b41f183e900fa1ba4673814b00ff077c3e288f280fb1bcc1304027a022404c2459014804716b42da91d70029007613080150ce616b42da88f90a4e181a00ac07d0c0a008c00e801500fe009a03ec88300fa234ca7f89fc80fb0344944807d0c0a01f405685570b8501f60118015003a034403e8027815a170c03d83e30de63c6a011c0ad00c2170c01185270c0a27f2011c24d07ca127c44180230f4201ec1f1842121f9008e00e85b5046a0a2403d8027004616ec00a8937132e25f410c92a712be09747f386891969127e05680610b350f961f288d90fea23a2126c49f002a02b400e824d00fe166e37985c287cb0f94466806b126d0f96038806d11890936302849f02960d641f283e9049a01ec05688fb13e226440ef81290aae170c37f8061072e553224fc261093e220c2abc52713f9127e3d385570b0a321424f928907ca0fa412686050b3616fc33f80710feb01bc46045bf8fea23a22abd28907ca0fa4126807b0b7e16b42dd85b503922814302859b0fea23c446088ef11d201bc2ab47f58cfe01c403588cc8cff01ec1f18f1a8b374a2403d83e511b2231449b867f0b351e9e3d383e528f201ec00e801511ba25ac49189670c0a01fc4b080710aad1e9e30283e507d2093400a801d00fe4a9ca3c807b004616ec1f182890d12097464283610f4e490449b47a787c61e84920867e8f4301ec1f183e521f1166e0368f1c8aaf0fec78e4361a9423c92130c0ad109504ae362812a80f7098403d85bf0b5a16ec2da83e5254e0d8446c88f91132224c47888ef07f6155c11e806f047e230443b8fec8aaf09842dd85b500f616b42df88f9113223c41b0889311de0fec20e8015003a) (ReplayFast.packedGroup 6 0xe043c488e882af002c1c080b704da09bc123898f076226aa079c00b12de034e0d0934280f302dc03c88f12ac2034c123896e81a723c4ab081fb23b226aa03cc0b704e20a2c0fd91d900160edcab09609131e002c1c080b71356270c4f2834f263a200c3e58819104a23a41e9875525d5002e05b801b002605ec03c88df02ae091c00580d30b761e82005c0f300164b1c4a2407991be07ec0fc800b253a25540d688c702f6006c009892d00f2238c03585be835b03cc05381fb03f2002c94e81ad135a26940bd85af0b7a2554325863111b106b60fd81f900164a740799561135505ee0ab80f300164b1c0fd81f9253a05ec4d5415781e6055c005417b870a270a0afc0c50fd9055e963896e81e703cc00588c52606574a079c96f01e607ec0fc800b253a02dc12389aa81e725bc0fd81f900164a7407989a1118223140fc81fb00164a74069892c81e724641c888c5128a034e0fc88ee801702dc138828b001609d42a78379118605ec05b80d3271e03cc1238561121503ce2d785bd02f6192400583790896230c0fc90af0c5e26b448d89c702be4d9497140d386f205ec05b89c31356091c07988c3001609d4449815706f2112c069817a82af002cae940f38896230c0bd85af0b7a07e432490af0c5e27ea069c0b70f1223a441287cb102e4c748e189a7262e244a005c5bd041e0d8c05b8271014e0a4499489c3016e05ec281824703f2112c1b18271014e42bc1489329118609d438c862903f6424c37d8883088220b441287b70f96205c98e92ef06ca06b40d280f302ae07e40fa8ffb03d627d445f88d113ca034c226802d008e002c8534363816e05ec2818247089607e424790af06c6401a281c27506f2230c281855d1349140e05b837904e2029c1489329135509d61bc88c302f602dc13882750a0614c4319864f134914c61bc850304ea112c0fd81f5002614c4247902b219e45540ce8fb50596262c2c991368a630de42818275089616f4298820f22a914c62b989aa8a0709d4225817b016e16f40fc82470a06083c8574503816e09c4145836382f6112c05b8247118618cc07180a70ad616ec49c427586f2112c461817b016e008400982751216091c05580e30ad616ec47f427586f2112c461817b016e07e413a89a1048e054c98b90ad103a206c40b87d1100a229cb1486db1192271c1b1850284eb09d41bc844b118605ec05b81f525c6209441387cb102e1ff498b853111220994ae990290aca26aa448c021002602ac0bd8379089623642de820e86c7004c1b1453186f2112c0bd80b703f242b498e89a704da0de4461817b0042004c31789ad01560d8e95f879884eb05ec461844b06f209d405b890d122e242c37c824725de0564966881d1036205c48d8823100a2094298931d06c610fc3cc891284eb0de44618275137e26a43c48ace84eb0de422588c302f602dc37c815504ea26841239317103a206c40b87d11046201445396290a621b6c464843f138e1e64281d31d136d09d60aa844b11861e2413a43798896230c0fd81f900fa0ddc466816111220de44cc850312110de646a81fb03f20de43b4837702c201f446188dd0a9e4ae4449c893123123760fd81f906ee05840bd80b71122230c3c4815106f21bdc22581f503ee09d447c88ff0432237247cd30d03be235a46ac1fb03f20ddc0b088c58042004c05548938ab627d2448c1f9119a2654225817b03ea07dc4498891016e0864498489383f607e41bb81612ba606dc1bc8769090a16744e1444b918605ec0fd81f9073e0ea4449844b1219230e0bd81fb03f2272c4618385073a26bc225891c9187230c46a817b016e07e44a588c50432267c46689af048e23be2dd80e31dfd23160bd81f50b7a07dc0fc8fe920a60994107907491874f9c05b4441abd623421b1c7892bd64b8c461417b91e20d8c462844102e251dc4b988df12b225544b7878925c6076c37d8153271e20b4413854f0aca1f44411888f0e5205ec4b684e10a5d11061b180b704e20a34481932912dd0d8e4778363087e02dc13888f1051a258c4b6879908822592478c0b704e20a2a477c95906c6231405b827112e6247c4aa828b091e258c3c4838911de11a42358acf22aa25bc2b4890291df07d40fb9071204a08ec0718f2e86c725bc1b188c512b225cc4818955071207ec0fb80b7123e23bc10c89530eb625a4138828d002a170401285af0b7a16dc3cb93292596134c2e3896d09824502477c015016e09c42e085af0b7a07dc2db906f051a4ca4a3285c691d357341ec436392de25cc462817128ee02dc13881fb03ea25644aa878925c61bec4168825104e1f4440b888f06c6237c145938f0a9e4a8c3948109059e1ab418a895091bf02dc138828c918b25cc0fd81f906ee058448188c507422562462c1fb03f20ddc0b0807d118a256246ed05304ca3fa246cc0b703ea07dc0fc9075205642bc07182471e6a08ec49648cd83f607dc0fc837906ee1dcca764891a0a63fa41329074910702dc0fb81f9048e0e4c82947a180f216fe0fa81f91dfe3b6c13286891e6916ee0fa81f703f2414c11d8ffa8ad702dc0fc8393048e3bfa1f4c23d1fe10b9e1ac829f83f607dc10a40d781a20a5205bc0b707d2251205bc3e90b7607ec0fb81f9053e199414380b7038607242b585bf12de270c0f080d70f6a20ac17389ff2c4e)) (q (ReplayFast.packedGroup 6 0x163466c48db91b2153c0df81c703464b6c74848d991a2153c0df81c703464b6c46c8e3511b6162c2c68c3d1a6a0e7c66c48db88d2162c2c885531a4a311446d8e81091639bc46e84831ca52376234854f07d6121a46dc59127ca1f346fb82671d5923662c5858f0b1a164446c8d1f0982346246cc8d108d2029c46b858b0b1a16442a98a5b28be12ac3028d3291af162c2c7858d1a5e130469a48d1838e153c23481bf03464b6c3bb876f0e9e120c4688e590a9e1ddc3b786e90e9903d613180f491a3135c72948cb9afa1bcc6cb4469919611a42c5858d11a2343a465c8cb0a9e11a43bb876f0b1630a466288d718e60edc35d874c91af162c56c81df0b1e34241cb87a691a3154c68a48cd9d620b8c6df446d88da368c6b882cd1af111b6a1e8e0f0596371a234c8cd08da11a472693d711a111b672393d708d9235634786911ca64ee470248d1919a11b6468846f08da39fa468ce8b08d23a7a466c58d0b2248e2465c58b0b1a4dbc5a6855116c123262b392b8918f1dec3b6866b0cce190646086f4800f0bf4003463d8c7a190403e48c58c7e191432748c380624ce2460c6bd0d6a01f245fc86126c64d5245ec60519d922ee0ca8082916f11eca4b48af964e156c63e48a785c63e52452c7032979227e36586f4912b04a49dd48938f2a4b4a448c06912712216034891e9107173c324485b9526146461b482b80b6515a40ec6030bfa01f240dd02d059e401240cc0cd0051205e9638bd0901f0ec4465480da6c61d4cb1848058956289a401c5d3007a11dc21583f2900311dc91985a923591ffe2ff83e5040605ba3f7c08f2ad906c69c3948d03611e9e08783510a3204a4a7383d28f4301049cc47558bda07dc2e886e323ea58ac30f807c8e4b00ac6ab45ef8bde57da00ac015101d1c6600a872484070054101451f802a147a367c0151001057600a815c8cc30054b084651802a4d9a327c0152c39192e00a96208b8f005497e45c5802a58da26ac0152b6512ee00a944885cf0054a2e42ad802a4e0a150c01526f5086e00a92648403005415641f5802a19820f9c015113d03ce00a924c816b005405a40ed802a472a059c0150ca100a600a802880fb00542e24013804a004c08f4069816e09c414581f3004217042d785bd0b6e01a41a688da80f310bc3034069804202cc076807d03e6010c0058381016e09c4146895900f203cc481878f0356076c1e98829104a204c3e5937d1c4225a44b2858f0f3207d4381806883eb00542e085af0b7a16dc2e3930312dd01f600583b1076601f4481897312da243c4ac40ed83e600840058381016e09c44a88345051a0a2c4ac80790772240c03e81db12da0f4c076882c83e700840fd81f712a607cc3aa821483e70084173895281e7002c03c83be81db1f4407940b3816e0864010895301661d5414f40b3804207dc0fd80b70432254c10a8021016e08641ac8952804323c40768755016e09c4005802100260a3403c868907720f04059821b2606193c325899a81db02dc13881f503f207cc146828b040203b410c84bb05421bcc80044bb8a2a0b9c9c6899a854302dc12380ed04320804138828d051601e415083590016264c1d9899e8543002c38983bf00fa0b9c4ca84d5121103b6005820105fa0bec1a080b704e20a2c068828d00f219cc0f982bb03f607d401081f703f2004c1208fe31fca3fbc7b58ff70fde091c07686910f960a8471080b3101a119c42d84ba840307cc3d081f503ee08047f3829f0c9e192c1aa88e0840302dc138828b051a01e43d0800b043208041d9807d0436193c484899f09ab243c4cc421b816e09c40fd81f70b6e07e43674201816e08640f987a103f607dc10a80b703ea07e4327899311c2091c1aa8ff883e702dc138828b04021e8415d80b704e2002c0fd802103ee07e400980e30f4e0bec17e828d00f202cc38c87ff1e2a3da477d8f0d1da61354348821b0432092412380ed0eb622ec0f947ff83f209947638f0f09d23c042408f0a89ab02dc2e081fb004a07dc0fc8f151ed23bec7868ed30d22086c124824701da07cc1f088bd1ec201f426a471980160bf417d80b703ee08ec3ff824704ca1c647c3813d0de642423ffc1f703f23df482d84e70de6415a3d3c1f503ee07e477582650f4e08ec11f8cb48f4f07dc0fc8efd04723bb23d0c0b704e24f0a3aac0b704e20a2c05b82710eaa01e41464755802a02dc138800b051a17040fd85af03ee0d6c1dc83c10d9a22dc19f81cd1b991c66005838111c6235c47283b300fa076c47e88f50ab6396a36dc1df2a991b3e19b954503821dcc1bf464b816e07d40fb81f904320d24325464f816e07d40fb81f9132a239410c834d0c9732d47f341c5838a2212314c1e107b516fe3c487a68b770e7c452426189c609822c9c381115d13d625584f4889346d4224457381764b722b5c5252c2d158ea3a800a8a630d644ec44ed8d4a13b2281c1030ac5073e04981ce88a3174c228448f8a461b3a225c09126b510ce07d84328007000c6c644418006392a1c7c0031abd0e0e0018e9686f3000c74e4365800639f21b1c0031d4109d60018e6c84df000c749426d802a09c405b92a883d746dc44a41ad994612420c0c1df030105ee273906a82af0e0c1c740f383b6496203cc0f300f2002c0d080a7271e27744ff863302ae1ffc41589c30016) (q (ReplayFast.packedGroup 6 0xb0415d80a901de4acc11288cd0806117408c88e109de1d1415e846d0c120f74124848b07fe011402482c284930af405480ef0b1a164412482e31aea362c3d4895a84931d1405480ef0b1a16441248e8f0f53005c239845e8c131d1473582e31b090f7646e8d8e8587256c3e642498e8a0af41618e0f12b637a2112c2c1057602a407792b3119a238408c874508da089426d8da2844b0b0415e82bb05c617343478d43044a4c2c6ba4225809200b441e87e50f5220ec0f683dd0bca08ec3e38225040e1824138824929fa35da470c8cd08ba1d146e384d91b7d233616182bb015203bc70488e12aa6365a08cc2c105860aec05480ef119a238c7048d9701f6067c08c48e3919a1d14376869709b2368a376c6ed05812336470874508ba136c46648dd8e8a2372470c7451d760b8c6e048dd9d460b8c6de42c185821d1637582bc85830b0416182bb015203bc3a28dc71c1e38f416e95531b45205e37982bc8e8b0af440b87450de638da3a2c4d90e89205e16082df1b720b7c1708d71058636a407d82bb26d11d16160845d1b7e3ac416f8e3488bb12fc93c92db0d2d0af615e82bb08ba38a43a28e1105be0b846d692311af91d1615e845d1c520b046d682e30dda35f212fc01f04bd117615e858d0b1e0b0c6fe92171c3a11746be81c703a207340df88e088bb0af416187451bf90b0e15e82c305920b1c16288170dd611746be4817902e368a161c29705760b0c46e81232865237616182cf057a07440e681bf038e237471492791c3a238637484db1c3d237616182f902120a5c46e42c3852e0af416186ed1afa0be446ec6eb08d9205e714820d1b8d1bb605480ef033e502a161c2bd1c2235fc16186ed041a36ca161c2bd0dd6384215ec2bd05830aec09142bd85860af437482c111b90af61618341057602a407781cd0efa0af4aa9833a858302a407782c324f20b041a081cd0b1e1df42c888e111c6205c47282d1057a4f4c71a833d09de4a3471848e5858649e447082c111c6205c16b858f0b2223949468d9309de3622471c591047a08e46df8d4709de523c6dd48e185820d3c1a9858f1579205e6df84ef27f90b0616082c391d20b0c3a2c0fb057602a49d480ee85870b0c4708e0e85831ba405480ef06820aec0e6877d05820cec34f88170212238c3a2815a902f0d043be81cd05820cec05480ef0576205caa98d70902f163c2c883410efa0734160833d251a0cec34f82bb05a2056c05480ef24f20aec2c7874511c638dc7188e3509de205c08e42c1858249e42c78591057a2394946928111de365c6c98d891a8613bc0a38a7c91df0b0415e88e525020d0493c858f05ae37046df93fd085213bc53e48e59aea0b5c6d342c186820aec05480ef11ca238c474874505820b5c15f88ef1af10b061a088e511c602a407788e90e8a0aec6b882c11b5223be34f815a91d323a46e382db1ae123a616b82d91b4523961a0877d039a085c19e82bd11ca4aac6dc82d91cd523961a0877d039a085c19e82bd0ede1bd215ec341015203bc8de93d3282a36a415e8db291c7238c4728d7d05a235fa472c2d705ba3842471cdad1ae20b4c6d948e185b236a2161c2c3057e371a46fc8df06a60d3c55c48df94f20d445d848dd9b820b5c6cb411980660462376c6ed1c7a0b1470748db8bda181a468c423083e3582465c58f0b2239e23e6cd671a9a358c201c4ef08051bb616682df1bfd1a5e2c6858f08da485c4668d9288eb13bc67944698b1e16442178e7888bb0c2c6d64429827a04fc6a9440b84ae0ee207ac43527f502a622e88df1196153c3bb876f01521d3c07a84df09ae1ba42058d9681eb117493c8e5308ba49e446f88cb01ea1ddc3b7854f01521d3c2058d9281eb11742ee88cb11ba49e423494271d2211dc01e8e8123aa122c2148e6e8153232c46e845d24f211a40548e5308ea3a04748848b07d639ba054c46911be18fc22e8743119623743bb81c709be135c3e680a90022007c468830b01f60dec12f88db1c5e391c72c8db91c0a37bc37694150d2e03d246dc3eb1bc23a1474a848b1ce502a626f87cd1196237446d83eb0152363c6c5848b1b11236e26f88df08ba1d0c465854f0ede162c0e38e2f1b0a46bc4ed945a8f9b16443e6445d91be153c3bb876f0b1e16342c8874911b657e422e801f099e39ac26e8e5291bf232c2c5858d0296237c2a98b6491bf16342c5814b16c1236e46584690b16163446d88df11c2052c3218d3291c3162c2c68b6091bf154c2aa8b650c862d8a46ec8df0aaa162c2c685911a3d236e46e858b0b1a164446d85551a3e129c67b88e30916238426e84d71cf63aec2148e6a91c711a42418e4691b72374465858b0b1e163446f84a716ba2d845a184c111c2122c7478e8125b6236a470c8e109c6236c96d8ea71cde10a472948e19d62492c73d48df8b1616445ab48dd91ba3a4496d8ea311b713a446d48dd89ba3a8a46dc8df11b5234626e84d71b46365c6f08d8491972344465927911ba509c6cb84d71b25237637488cb9196234446f84e909be3ac446e8e6a91bf368c26e8d931b0a237621a927e91b7138c6cb48cb91b20d0446894291196138c6d148d98ede1df437a48d7801e007c08f48d18336234244ac1df1129234646c88db11ae234471948d78b16163c2c68c37098230f2468c8d111b6235c1cf85530b16) (ReplayFast.packedGroup 6 0x3fc1bf45af8b7a16bc32449a994460d1c5014973802e25ca4d3d2011ca9269637692769347011420c49a1918608ba1b5c77306d60cfa39fc7350e7d267e3b9836b0675267602a823493370efc0d583b89333407c80182cf1edd265e051815c932b18c4a4149938f1a1a1a4c8c66504e202dc1e887930c9e09224c6c34b174d262e214823493130cc412449878e1201f24c2ca33140e0d2c5184983957e146466a49818e1a01f24aac9551da604fc7b2497f8dda25f608092768e7f1cfc124497ba6da4f8a4bcccd722051b5627384e523051b4636a86d100f925de30e824892eb230418946e78dba1b9c1244973803e04da4b8c58d238125b6399873d049125ae353871092d344c47948421225d259e00580b51295259609f8eca92a3051c4a849638b060c424b0c1ab2a75257e59c8391193925762fa8a3892b324dc3244955828e04ec7ec49539e62254609d8fb2929f3c64adf90f0811f023ca8d494d8dae04d43a282a0846f085c02181d301da08da4a5c6bb128f1e343a5415d846a057407681d28a9b05742a641a3838606ec0d14933928e24cc5994947873e0e745a347b1832e062c0e947258f621c924a1c91f1ee9250657d839d073e2c1a49fc7eb097124f609b81d2927343dc1718f9e921b24348a549378c9e03ca499c3a9197d24c616d902c815f1d14057492f81f600a2496c0e501ba074a42fc5dd10bd24ae9ef82b3025a1612494c78d016a1d22493c20308c9246e48d8a2c813302640e94925835603ca491c0ff026d247e16b82db2091247639187212341246e61084a9185d24662e6802f2419245e2e585cd1fc124566348aa306963172489c0b30a191dfe04f80288ee31dfc3b886f4921b0b8c7d8490b85c6454a484c58d05691ffe00c801b002e17e43ff4907894e34da47fc4a716ad23f66378c77094e31fa47dc6852aad119630e84648a8315040e248f9a32a437485f91451266463a47ac54308c923be88b90ef0e464462474c2190f120d24472c24307b5152e101854a838f080c0e348e3879a0f9412448e186de074a0b4c16902ca00a246eca2709522f2a46cd0fd027e3eea2bcc1e30af1206e34c881b1ee1226603581dd06aa4bfc44c48d597b22efc2538a2709222f2a468c1550f0e0ea42ad88ada6b222b492b48cd84da0a1a465c27b0e35230e02c805503a522d60e192372376199c24e437186e2074a454d4b509a1218e2518c2e8a933f047de84dd1f8911860ed83512999117e230845f0c3a152242cc5cf03e6572240bc817105720ac0a3813d1edd20ae76c813f1d89205eaf18ee68fab172c1024045808a20aa3e6c04511851d5602287548bdf01142f745a3808a168a24fc045093d1f1e022962c8f530114431453d808a14f238bc0450e2d1e16022933e8efb01148f74095808a0252221c0450885160e0228582844301141104777808a56e23b7c045289d1d1602295728ddb011481a46ab808a58aa11bc045046d1a8e02292b08d2f0114ad74687808a58ea060c0450181182602294688b230114930458f808a37322c6c0450d45162e022936a8af301149b94101808a0402236c045267511a6022932088bb01149114285808a0a1222dc045115110a6022927c8807011492440f3808a03ca1ffc04523e90fbe022868687d7011491243dd808a47a21bdc04523b50b0e02288b4849301143c241d3808a074a112c1db070e1aac95141c7808a40d4a4841bfa0d229fa08cc4210916012442c84b8817f0114415841681370114933871b0c42026c0fc803d08ee48b4a38948723ca02fc9c3816d03c61f549b640f589160ffa022c225008902a68ee80ae808b011405483c91cb103be2d985ab0c0d02a612482250dd203d46c282251cb202a407792791ca61644022948f1c8213bc9e98e2f0dd6385c05480ef27a61ddc2c781c7037e046455e82f70d760dec5768389156906fe2c5858f08b6335207ac2250dd250ec72c4045815203bc0228d5b27ba0f749fd8045086a356a022c045083a4fec1f7404587de03d49e5858d0b1603d405480ef0af21c4c1f581bf058608fc01680451cd623542e682c1a7b2082207ac0a901de12140df82c3047e011423380f5005a0fac73585cd04121f7c44587e30f5e0fbc05480ef1cca0b04723860b08d2211c7208e2f009237440d092191b0a5034068885c81eb03d41f7c77d037e0d043b786f507d702a407793dd07d61ba472c43eb87d602a4077927927ba394c26d8d8487d714540df8147068202a4077858b0efa163408c84c512290f760df834111b10b0e91480a901de4fb46dc42c1815203bc2c6859127e106fe0df86f30582089472c42c1837e1bac11282499cd650ec26c93f91b09089605493ed01dd074624083f0839b12041f741bf83a207340df81c71aa6089420e93fb1c3e108c4658e18844b06fc0e6822503a2163c0e3824927f6387c46c842924f22b2470e88cb280d092611281d1039a06fc0e38e17086a387c12484db1c3909263b7877d24f21bd2112c1d1039a06fc0e382250492387a15ec02d04764e22124cd7d2556385a112c76f0efa145437a8e1701524f740774119808a162c5524045857a0b0417c88170e8a23343768697008a13646e340458dda011422e874502320fac45841198e8a36241718e7a808b1d1416082bb015203bc02292b30d2d0116466811911a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8a08cc68504b6091c40180f1245217e42ff81190512091c9b1825b10061e4c07183e70c0a008438d84b90ee61874101922d014e2704aef44b98c0a12e21f3c0e501c60a2412d871b048e200c08c89b507ce03c485b80252bb9096e12385ff0c0a1e644ab800d23aa0a24123879904b6046407280f10c0a17e420986cb12ae02fc2c887ff0312577a1f3c0e50c0a17e420986cb2aaa255ca4785ff136a1ba427c852301e246148bb80bf0b2203cc26e82030ffe0f9c8c0425b8c0a255c00b87932ae2096a123c605048e183c07892290232038c3428605048e183c50b85f9012651e42ff8021124e0a243c9868724da12e63be8403271a3bac5df424781ca1a1406e8119127627e407182890c0a1e4c33980d1143a00844e4803d07e2119c053809f139624fc50684b904762e0c1238bab11c60f944d649cb8bf21e4c50149c98c0a287401080e50d0a037408c89f9051217e43c990b704c6272c93692e90d9a1a1c006801700b244dc4e482369397287408c89f901c63d1485b860500421a141448793210208ec5c18247177e2eac4e5938c943b27e451e4a03a4da4ba411b87ff0d0d27e649d8119051218143c99229276e0244ab8941712e6038c30f938d0d0e100c9368eeb136e2efa49dc1190c0a24ec307916e9277046430280d10512462c0718685127628e451e80211d3617fc3c9916f07e2029c4e08773135b188c38c493b9eba012474d87932452505c4b9861f23321a1c1ff8403084649b48d08eeb2232173450141198512046450e8803127603c440182650e36038c072868526c609a43029229135a288c82a90a313f208ec012938d177d288e40190a3004a3c0421290b492770a2450e871b0232200c49d4025812617fc2fc86050f261b7c3be94b1289a0dbc0c48543138200940b74a1d82320a242ff86050f32255c00689ad23aa03c24d6c7930d0a096c07286050bf2104c3658957001a09a413285ff008a16443ff80a703120fcc8514119851217fc2fc9479023226b404981f7042e49b449380430d9a164250bca31126926b630281190c1e03c406892290c0a51e407181190c1e0a2438d8935012617fc2fc89ad0d0a008449383ff0806293a4d6c2890e36181404982650bfe17e49148a170d0a0084493877d08064e34a508239177d24ee13290b28c1f11dc1f8411984ca038c13485ff0bf218143c9867301a20374144868501ca183c08c81f724da4ba43668687001a005c02c88c311c61ffc9d280a707e626b2307c043276e37c46f98df51a9e108451141198d0a0994071947904d217fc3028793245219cc06881190dd21b7c37989730c1e24ec5258021149e0fc423380a713822872527c5cb04ca415484c90b905b22f02525c68512e628f607185ff0c0a48a49ea8934927751e413482650bfe18143c9922929423c0451e8eff142e08e41f8893b014e2702307c2652bfe42ca08cc68504ca038c13485ff0c0a48a433980d1271a292c5278a51005a183c9ea905520da41dc83c844b08d60464201924094a303449ea8f3b1de2288c79c4a4f949e183c9ea907a949f4f5479e4a4b81c617fc30293d507c52926795841f1e61290677b841f1de528f6782848b1e0528ee8a890c29473430413191488973421c84484b7891612e425b8d72927f3bec7a7893f1ea928ce7ff8267204926b60fb89ad038a27248514a3185121c6a515cff12082022c8214a2388d624fa50ec80120a6429449f90a69433139c81e4a1781c63bb249fd409091624fa506c02d20b242ec85e823b0231183e11d8bbe8117183c04549ff883227fc2094a079ff22816133900c906b3f8c1338fe88117022c24588352811280e16c92189403428413190f493ff55a423d879893fb08fc16c95e49393085c02189c929460dbc243873f077d27ee78382651dc524d6aeb893513f210848178265216127e678082651db924d67a2842122bd0086010893493ef07e4343861f13ed26de4db918d084a3d3a4dbc41f136d27a6ac98425083e3b7a12dc1f90bf2181412d84130d96238a4f3c9e713d22cac1c98b3a917f1b5c45f83eb297d27de1e7807d0da21634aa249f58c3e09224f9cf65047e41324f8cf5d047e411a3f5c0271fce404425c87eb27dd27be4ab94a9017d25ce36f879303f24edc471877d0c3e510204ac25912e602524f6c3cf026a0dc490049eb845200a24f4c385073e2cc222cc459192e0e4c66449e7873a0ea41c88c9e84b7096c12c85b12abd278e4f18cbf072632524f2c78f0e95278e1cf838519492786355858d0629277e1cb83a3074a2cea4eec6a7061d250e5688ab914d2243c565491f9286247c16c8fd093b75034a1049d98b1a17124ebcc27084245847dc84e122b5274e47183ba93a30beca4a49cd86ce0acc2dc944093630f044d883be93971b7c47149c983c6062405180c102b91c3638687091039271e2e789ae938b17b4461815c938726f41e049c18bf2238c07983be93030dfc3848980937f185c9fa94230c9e1cf437a47ef80721fba4dec2a3077d071e0e3824891a318bc46849bb8ef61db437a483f907e48024dcc5eb0da5261e1e6824907d6261a4dbc4211ec926d68be8f45084a45ba4d9c42521f926b63b989ac93630ba41bf49af8f521922367c09d0d9d26b631186d0933f1c3ca5b4645933e1a1a2dec6450c7e1b420b2c16503a6) (ReplayFast.packedGroup 6 0x27e2098c0e30de64e343028095004204c4610816b0bc2202c0b3896882d7008414486050de64e340988c210bf2514407185ff0d120254068816b0366096c19b89b71492172c21280710cda41ca19bcf2f228a108c89d416b81c61bcc342809501e225a42018021110a17fc2fc82030c0a1a143c989570826006438b8544826348a43cc86050c1e00844428799018a17e42ff80950dd61a1407884030c3a04c42e280a70d4e0c5407280a50fd504c6101861d245902560b5802116de02545b48a7106a2077c1e988250f9604c43c7833707e60494093858516d50fce5b4835103be0f4c41487c1293504c6010828902622d9a19bc0210a2a4e345bd4259888a0f020b5c0950f1e048c071816b01cf010c073823d047235120b5c6850f260254010888502d61b342d189d282d7038c2fc8095024618142ff86850f1e0084442828924da2b940b583370ca24c0c49b80f30efa1c2c3658c210826096219bc09502461e3c0718ae502d60c3605383c084b3096c20f8307116905ae2fc86050bfe1a143448021110a05ac328893701e60ffc3be9295271a540c22b96090af505ae2fc86050d0a1e4c010888507820eec0f1816107ca238c3be86cb271a268c19b4131842e4d8c710947916e9044e26a833c81cf010c6a8823b1b5503069208f1a812b1e3c010888505121e4c34285ff0bf202541e786870d9a19444e080a703c61b341e78885026216140608834812b181434286890f1e0084442816b07660edc35d86512c1e039c04a877d03a203c204ac6bb0d12008444286512c1e17e430285ff0d0a0a2426287710e321b2c04a91d508e6003c12c862281cf05ac01088850ca20edc342878f01ce1df49e592292aca044a073c6bb0d12008444286512c1e0edc1d985f90c0a17fc3428793098a1dc438c86cb061a02569c682890d0a1a240108c21012a039a186c5e107e6487c00885830619039e4ff83e281bf4efc105409581ce037ca5795ab012a117429d862282d71a143c98021110a05ac9c686df11c6491c1df416b8d0a1e4c010888502d61b7c47183bf014e1e4c3428021110a05ac36f88e3077e0a2493685f90c0a17fc3c783f116f6038c2a194792a06489c5724543a96248a40cd811313950cdea3c950282d705ac19b86850f26008444286cb11c61bfa19bc16b0bf218142ff86850f2600844428337077e150c3858413112d26b65b78a7106962daa45ad109063e527a20fc25b16f62b94212841f148208e478e48979842216c44b93a12c01225e07183e28e17113c3cc4337814e05aa183c23f04723bda0b5c5f90c0a1a143c9878f0042221418386cb0dea238c35a88c102d60efc0f180f104921874385879913de53ba183c28924da18143c78021066e0c1c0b5885b220256d45bd4337851217e430286850d121e4c3c78021110a1dc437a84f1066e1c6222bc4570f310cde1f88c21066e038c1f1956908310cde0f183b1012a188c44b833707c5225e0f180df112e56ac45a845c933f4e1c268899e8853010c214478f93d21e3c4d649f9a6c617aca8a84188f1f1e3c010888513c60d6c0d585ff0dc214444e049e9935a0edc010888506b6278e1e786cd0b45272e0c4892c939317bc4d149ad9392029c4d6490f984a3034589890f183d26b64d6860507e126b6010888513961bcc0f187930042221406e940105f2062404e80a30226074c07680b306b60bf434285ff0dc217e44d649cb93860efa4e4c3bf004222144e1c7930d0a1b8447149ad838e22c249fc1df0f4d20d60e48834927b1e24393930726e9249e91a8017124d24ee4ef8b25073e2ca21c8c391164920d604e80a310690dde1518376926b134445848f586ea040c15c4843870a0e745914835879e03b401481d302060cfa401cbb9069a323219bc33708311ffe53f8bb506962e8a3f5c37b02350dbe1b783bf02c6496a22ec45d12791b5e5e2855f16050cde00694a300890abe36b8135240254dc03e92fb055e0eea098d235001a528c46140c1879e003409894a3066e03044e140218d1200822a1c64f11c513e61e681d28973002c00a874a896f20d4132826920a50fd684b900d04ca43d21bfc3bf07820a8c1bf43e787ce3b5c1338eda87cf09941348efe848f11ac25b411986f65492012c18906d20efa010c685023248a412383e7100636d43c98605004a00842ff85f907ea1dcc30e820307ca194491689e3014e270481043f58c0a1e4c25c43e78c0a091c2ff879912ae00348ea87930c0a009401082470bf21e6420986cb11c6255c0729229023217fc6da80bf0b2203cc3ff89e303124082012c79301ca038c12381190bf2181491483e71006024c6da94bb0dd21b7ca58877d125a18742a188f5245a0094053847b00161d4447189e720410f9e12385ff0c0a1e644ab800d23aa181412387990bf2104c365895701ca038c08c92291b6a52ec05f859109f21ffc0c1818b07e9091e9148119048e17fc30293d52075091e3428119245218141f3860f1b6a024ca3c85ff0bf21e4c07182470042249c25cc68708062ab480743e78d0a17fc30293d50f2618141f3802102320a242ff92290ce603446da84b910861fac3b983e50ca2278c81089c1014e491c67247eb90861a1c201926d155a1faa25cd22920650f9e07185ff0c0a48a49ea824684b727a481f904508463b8a123c93512e6)) (q (ReplayFast.packedGroup 6 0x31da52ed171059a434a52dc5cf0bfa2562045cf8d1f023eb40458fae94b3181414a4a5780420a3252ac32b06d2074a40dc6bb135d164e26c91328333164c40d418d833206340e94a498f2a07442ce466789321244333944292bf002c0cd887c815300c40544579974a18bc2bc474f832a06240e9464181fe19022a4cb2f12be336a29dc53b0a9213a43a7434394ea0d0c53b486786a6219a2ebc5d70f521cb432444f9949213e2383d46f0b721c1a2a0c541097129465f48a8506aa2da227ccaa106aa319a159c10301fe13e4159446392ee118a527c353069e2a2a526c353069e0d1455546198c3218742014a4b8aca3602524c353069e2aea4bbc61912ed21e6aba88789483563c5794a3d89761242518d5f1178d28ae63f963f146d1e66a568a708e171c2c46f879918c9288e343898a943b03cc4b6800a942f0ea41ce8c6c941b146463d43cf879e1b343d4498d931a1c6a250c4ad09422f32501c75f261927fe32784c493f316a4ae54247848e30323a6c78d0e9921e643c824893ef49dc458457b8c22572a2bcc5790af526b65478c0f16e5014e02989ac93df30644f4ca9506aa2df22d4c5b10b52181a2bac57515b127965df898306aa2b322cdc59b0ffd27668c284e71f85274e97d881c93831424abb83552a3926de4c18ab1037d26369b691e480a7014c5fd834d151525a618b89bd0625259e57985191a5925865268d030956344a4abca950a3230e247fcb4311fe2d8a49bc59b1741249e2d58648900b2f644028bca923f12ec24e48f58da2171a474c0112509239e8a98fb309d2453a471c79311c5026e6d2809a8d2f075c34b48439086551a098c9df0261210e1cb8842919300844b048b58f22232231ec8b50c7922fe35388f4916b00844784429842e10a20ecc1d911cd1a5e09492068c23184434b42a1aa6e0a821bfd52706fd08ae900822b2a3d1f3e16e82df1f511b5645a86d50f9d22d68bd917f09d23efa455d091232646348cc808b21851c6638c9102912f40045159044906b247c9c948038626140c18b457f840615fa2cdcc870b351fae1a98c6a8f4f1e9c1a8834f14fd1e9e552835517291e661aa8a9e8f1f0ceca9b80ec8e9f137c8bc4719a1fa11bc882470b91be2e2a2e3d5370b8d143e376850e8dff24dc00a87708c83040c0e9460f8bf21e4c38c86408b372aec1a48aae8af7200c5614579931a2a0a1ebc78907ad15d628d8d08874f29bc28e8b42815b02b462f415782ae0e9a2a1c65113c914ee8c192a10a9112e6080871688b7116c00a44738ca2100a0a7cbf7029e2fa2222d48b189504c609895291835107e20f8c1687e700e46ee43eb86260ecc15c43958c0201f21c3c71f1ebd0a2604e80a3005102f61e085790775025609986ce80a70d541a48a86806f2a4c28e8c20804300dc010805316de025405e8b7f05122bdc1c3839916da2da438281ab13250a260298021017a2dfcab08b7a817b00dc010805316de0a2404a838107360e841c48b6915ee2db40b082a30b3500de029802116d60a245b383cb16de025453881df0696049c1ca938f271a1e5c28a83eb16fe23242ba8b7915ee0e1c1cc8037021a2db45b480bd11e606ac5ba87bd0b1e51e443584ff02562dda1f5d38d0a2a1e5c010805316de0d2c0ef8095110a0e843c4838915ee0f6c5b692cb10520f340b08b7910de04ac5bb80a3013a02cc496439580a600845bd423783b60f6a0b3c38723f5053e1d08b0a80a702541c08021110a1a2434284730042053c1f58c1b271a14549c7868b0d0a025401088850bfe17e436f852311c6304c601839516224ca496593cb182a130402980f117f61df40b384ed10f230448b2414f8d0a1a2404a83810042221423983eb271a14543458685012a008444294ff0dbe148c471844506aa077c11b824707e601c4094814e846f008404a868b0d0a22141f5938d0dbe238c22283550de617e4a7f81e7271e0a2499483f101c60374914809d0146062c11b80c087d700841f58c1688e719444f2845d8a220ffa1f5c68b0d1202541c08021110a117429d8473070217e432889e509721b641f5945a8a770d541a785ff0bf2259c542447388ba58243458689012a0e04302868500422214328874f13ca15dc37583ff2a06386a22ec6050d161a1404a8021110a0a2422e81df17c630846228071071223a46038bfd07ca1a1a22ec0211525115e3ba874e888b2a5c1c48a88883f540462243f396320e8461d4337822a045c014414f829e1f0441483db0f12302a123cc2507422c4a098c39b07322c8204ac021026217e42ff86850d121e4c5b78095110a29c40ef8b7b271e4e34291854f0dbe2ddc47187a716da2da44b38b7f0f120f6441687d1104622ac5bc92cb23122bda098c0e30c0a17fc04a8289066e178409882471bca4ba2123c3f3047e08f47f4413181c617e42ff86850d121e4c098809500422214144867301a243bc8068f1921ea08ec82f926d26c61a1c4fb947921d6249c84b8421048e43b219bc0e30c0a04c404a8021051248a4874833712d24d8c92083f39db608e47774337981a0d5454641b39d963e0411d8f7082d7010c6aa823b1b5d04c63c9809500420a242ff86050de61b842fc938d01c604c41ad88bf02ce104c610833714921094210913c82cf1e4c3428687079e1814010888505121e64a3c861d13b2) (ReplayFast.packedGroup 6 0xe5c959900c88b747dc8e2850b0a1a17d4a624103a0321a6c892403f807e116c49581030ba24cc442f803f16e2116c30385ed115d00fe42f845b02064cc401f8bbf025e07fc637412f8042144c76c403fa662175c37185d12aae03bc30385ed177e039c46f860906fa2b342f59011105600fc9918475202d00fe2f586d90dc617444dc81a9025e4e7c360853d007d0df61be826504d208ec828844b20bd0df6312837d122b112c1b0485f90be116c48a892b80421d8401b8f20922b040c2e8885f08b64cc430385ed16f622be01b831e90bf040c22d86d290af1b2c0df46d3a662175c1a39331040322bc0ff82008baf1b6437185d10a22406447d83ff0d36449434485d68d370994134909d089643c2280c0f30d56056a22dc10308b61404295d33110ae2454478852a8a031c2c01b8501115d14ae295869b0ca2056a295c6d901ce1642280c1030db21b8c2e8845b10ae23c499880e706a607fc36985f90a020ffc35580f3040617144bb94bb1256217c57284251dd23b84772852b15dd24ae406825a8a0317440fa85010d3a574412d4857a662008448a88570e1524564958915060d24ae773823d1fe224562e888da90af1e6442b88ae91bf039c2e886e30db2555c30382490bda175c77548af8a3a2a9242bd33103fe0084369c5d10c0e17ac12d445b8e162e5408186d30b3629fc36c88f10a224cc442b85f908b6174428886c10d36164242bc5d10a22555c077860707fe1b042f6872f0e0a24ac789821500da26a2369c70b0b36040c01085d10c0e17acb00456386a22ed2117c273045e4d8c11881330da5144e566806b1485080642b8ed882c33d9c16c82db1dce48c47684103820626ec3b88563040205848938f212246048c80c89bb09e2040cb0791250e3a144c01087930ec21a1c132909d139a1f4c48a4513a42a181c2f6831f17b505863b889bb0206158c100812309e2583c0b088df0a2625944c28a35153e31c403588ae930b58bc7938f231e4a1c7464048df8ec23c9c7918f250e3a30945bf88df152d2596278960f0a2607fc80f8ed92036407438e8a4510af109480a4513977e13c4b078a7f144e2f6c03688ae82c313c4b0782010206215c6378bf3172a00843b884f112ca144c0b0496580e231fc9578c8090af215c01b48df80e23114457cf271e461c7479248578402166c278960f024607fc80f901b203a1c74a2946498ba618f62f586068b372efc1a3c51d14fd08063b889bb0206158c1a3820109e2048cb07859b172a27cc31e823f2c5e413c825871d18e118f67b18f670e3a2aa41aa8c6c8b3713c4b07834704021e6409191ab0b3607fc1a98ee7209e412c38e8a1100de2b422cdc4f10ee20a542c886cd0ffd158e3448562868f08044574345868e0d4c1a28a86868f29c41a38b6a87d30fa477342018f3213c408189bb0ee200842b1960f040200845ca81610a2615d61aa8c6a82c30eec1e0816103c600840918eeb0bda230c11a92e9018602f4199855728e5158e2d485cf0c92181c2f4896c840313c4b0781030ac60f04053828b018602f41e0812311be00841f8809d01462654076859a820708042ba812310ae2af408182950f2617e437a86c70c7a0df448acc6f2c5e2e521beced91e3209a47924103824613c43b889bb218a0a5414587930bfe2644343858d0f8e0ad412b810306f9215e100857510ae24524a9c34d17c9245609189bb09e21e643858915052a1e4c2fc86f50d0e1b1c4c28b850c7a01bc7b28f3104d23b9a48ac70b137613c414a87930dea1a1c365891490af048c42b8201115f22bc49cc793052922be4dd84f10dea1a1c36589b690af215c81382d5209d08062ba84f102461d3410080a5014e22bc5f990c502622124477c939201922be2ba80a7014a080401085a909e21d3444181230ee2039406e828b07ba254c4b28c8111de22bc95a88fc92cb406c87982692251254e52889df106a3c644a7900d084a07fc53c4201804216a4278874d110603bc09187710aea1e6438580a5014e027c100896501ca03741ee95fd136a52ec289826912a525963858b95014e02943cc80210b52220c09180e501ba0a2c1ee89650ba611dc30387530bda23f45724965804252e44da823f04d225942894201a18a039406e828b149e190415a86cd0402171a528d01921e20b7c8934a4f8c820ada2bac1230aea1e6455e80210b52572c3cc83f113db1c64614479994a2293c3cc457587e226ec2788123158e15d46ed82950f261bd434386c7056a431463986890e3115d61f88123004216a4ae587190aea40648788269224915d663980210b5203bc1f88771218a039406e86410e320ad415b8575296a4d544f6880d240648b2563c771137613c40918ac700421e4c6ed86f50d0e24243658aad126e43144c28b85095e01bc7ac8915922a146c5524ac78b52572c1f8870b0ea249144da4995a97626d40ff8994958752cca4145758aea339255ec7611db23c6479382df17e5295e25d84968517295c1454ab9a4ce1d4a468c4c111a129f653e8ab581c60202557c6f30991249e2dc8926955732ec1ea8cfc954f290408588fe954743341658fb095430b7cad0490d921a4092545c03128262332544c4b12b4509b613685b494fb18141164a778c860a5253ac6cb03561e34330824894db14949aa4a6996ba14645374a5f8946))) (q (q (ReplayFast.packedGroup 6 0xa9e2718414827b035401f84c50d961b3409e834d0a32324209ec03f098a1b2c4b387730d76069cb07894b0a9e0edc1d989830f16089409e84e71e4d089628c8a69044a32b20d3c03f098a1b3436586c70ee61aec30180d5034e01a440e863f244e0c5c1db821f07d5069e35d927b0fb21aec020879f27d21d3431f83b710fa2072078d10d09de448206aca7f01aa14745df40d581e229fc0a38bd9034e2f1431882c317b218c451382a701aa19e2161c60314fe051c4a282c30c9a572ca98861313261ffa161c03f1eba5474161839a834f03c453f8147028a251401f81a7144e06fc36584c517b60d0c463856a86872f644028bcb238e1ee499641a781e229fc0a28bd9007e06fc36581a7098a2f2c5ed86590c5e1e1c33b889b105e588c5da40f18b36035c07842c3880a06fa078cbd9128a29fc01f8a2701e22f1431882c308560e6ca158f1f027a0d0a1cdc8c709210d0e88c93e91f450b0e5ec803f087a06fc3658405098a50ac326911881e3289c4a282c301e23c6a161c42b07da06fc3658299813e5442078c603244e00fc078900e836309c414540f1887a29fc0a18a27128a107415d80f103622f2c32c829920c2471402e928d01ca02944a6429995fa51645da41b1834e06fa05ec0dd058500fe05e8b95017a142c01f416190ce0d0a01fc1b102c200fc2fe86050c06048c05e8b9520320a64371878d224e294417183c103363e9214cd0190a220a6436c8103135e1ea43a1800b0029040e80c8511020644941ff8265213a0dfe04882e584fa55c214cc51109e226ec23a41b1817a06c42858b94836302f40d88b9484e7426c88c8265202906c613986d90d5a058401f85fd0c0a180c05e8a7f128a2f645da839703be2134414881106fe2f6c35981bf021e0b9414b920117460a645d683cd03610dfe0ef83970c5e24f43af945884e702f453f80bd172a02f4139878d10ae1bd2139c161007e181405e8bb517b22f6c1cb81df109a18bc4139459111e1d7c35786e482c302f45bd415ba08a08fc7ac40e7949a039c54e83491535039e1aa834d18b502f6073815b007e058405e4201a002099c81341618f4e1fac55f40bd8bfa181430181230a220c7c80c81f702c222cc93694c500aa0a0413d909d04c60994878912514b61d3c9e795690c7e02f20b0c1f702464064366816124be1b8c28880f307fe26bc081416189e226ec4c9828b052a155c13f909d0402098c878415b84e6056c139803f0bfa1814301812301ce144418f81f724da0d1c140821302c10d16542806b145105868939019182e310c3c5816084e700fc073879904e50c1e18383e884e71814091831f04e61b34a9b85fd0c06144492f83ff01e61c341dd844521e109ce27889bb13260a2c14a855704fe08045288bf282c32fcc5498c17186e0b7c171889482b70d144a98a8481cf05845f9837f0db2058409180e7007e17f4301896f02b61acc0d8c50d01e5056e0b0803f0c0a310c3cc8c171526077c4268827111e20a4408827317fa25bc1bf86ad0246039c2fe8603188a0e6c0ad864704261a740879263053230f4adb81b1180d0dfe0b08bf302c20dfc3c686f50d96216a1bfc27302c21e6401f85fd0246216c1a38c450d5e3c9c15bc781203d09ce0b0812301ce00fc139850110b50a7e25d815e84e709cc14f812301ce00fc30185fd0d9a26ec07984f102c2181452d93f5124e193442d9201107e47dc15b959924064c141bf4273853e048c073803f0c0617f436689bb01e613c40b0879910b609cca5a920114da47dc215822b1172566412b920306fe188c982875913d90d3e46192e8840351cc19980bc82c305841a7820102c1144e1a3823b1efd1406301829f296a09cc900883f23ee08ac9ef866908171c341ff416188164cc40738161007e31ac2898c810b76209c44785010c0a31fa289c98f0d661ae433083ff0a1b086c14545018f161ab4640862f073e1c9c3af867e881705842058aa50f1a1bd43658a0c88170584552803f0c0a0a5401f8605137605846358c7f1902077c3178a0d28b21d0432c8c76868f4714a62960682c300fc30281ff02c24cc403480e7007e17f430193310516084c3ba827d0cd2086c7fc801511061a7c80e94731409084e37186d90a01058614a8123007e17f430181610516030c0ff8069137613c455f8af3072e4ddc8068829104e1fc43fe8241042e0a1c12289bf04d658e43188af515b21bfcb0785770815058614a81ff0426048c14580c310561dc40b0421383fe4cc40348ed900d620ac073803f0c061b6437185fd04260a3c1a386b3043603ca1a3ca61135e58e4531421382c2030c1454161823a078c1bd80a3023d00fe01f8b7b007e2fcc01f8347042600843b08f210a560582109c347007e1e6490a821311b60c7a1a3c037007f0d1c5ca803f068e142e2b18a7e868f00fc1a3834f8aea2a921a3c03f04030d4c1a78abe807f080490a8213068e143401f86d3172a4854109850b14a21e34a63450da0324854790831f03fe17b4b1780210c0d0d1e100921504260d1c5df450ba42a084c80c851111f6175c2788475a24e1f4c34382e30b1a0ad407d8fa4868f406490a8f21063e07fc2f68a9f0c0e01ac0108a34840308041a38474840311d4091820088eb2efc23a8c6e87af51643af83d688eb2b3409181ff007e20ac0ff81231976) (ReplayFast.packedGroup 6 0x9a413290aa8403080482640cf819e0a1a013c03d083a23c428882bb28e24f3c04180b108ce225c455802704ca172c7c790571e1204ec15e42c3801a4f3ca438487032e062c02240ff8076163407f426d84d244d20fac287051505d613d828a825f121c049846480770c4c08b830e804f00e407c8115014200a2003c007004223c401f803b0d7a1ad401386d90c1e18149ea85f90f26008447885110b2225dc101828b0ea604bc2a295fb29dd04be4f28e7907c500ee00387930dea1b2c4dd84f10d0e26dc013c007004e00ec2f087930dea202c9da86c70d9600444fb4027800e0084478803f04da1af435a81f50d761ab428887930c0a1b6430783ff28a625dc3d4822506fa1bdc1b08bbf27aa04bc16181750c66203451f8497090e22f42a7802704d22aaa097c007007e0084478860f0a2209b435e860527aa0df45df85f90d6a07d41ff82030dee1aec356838105e604bc90089d5237e2aaa1bec6d90c0a1e4c3d4822506c24f544d9412f8db217e430287930042144412487a9044a0d841548eeb15ca0df4212812e855308d4a62823104fe1d3c9e7426d800e1e4c01088f1007e1dc427889bb0dea17e430786870d8e0aa418b830f01f60ae41f5803904d90fae11883ed04ae5812154c0070c0a1e4c37a86cb0d8e26ec2788687007e0084478860f0bfe1dc408b803f000e0fac18982a907620ae400891d512690aa618982a9007a24d21f5c021076e045c1f5840f8022524a205cbbf14fe146c5e842a9877e0aa41df83ed04db0a2c12b826c87db00849e7898a87d3003425a40ff8626200c15c8011003e03fc49680aa86731b4419c415382a60c5a153c28d0c0e0a9692f840b077d00969148313137613c42f682a5051a0a9c02c93cf004a24b21ebc3d71dd208e477c43d7847e08f47f943aba38a0bfa1d3c26704d23fe21a6c5d10db21b8c40d43438b5227fc441430b93760bfe145829501ba0a1a146c28d032a062414a827f014602744e242a792d222ca152c4c513260a5436394c50a0624b2112c61b0c3e0ffa0eac8a9279906a60fc89be834f29b41a34175896e08ec5034153807232ba0a2c51101f35494a0680f901ee24b49a341439402407209fc94b0ee6131209ec511022f066c01c89db02360374072837a81e34b6465740d5808257f2003c0d5027a001c5798af50c5e050c0788acd027e26d2078c143000e03c409e8af515e618bc47b80d50a2200fc08b81a9084e051455f8ab102ea2adc0d38153042a52d417a8934834f2afc5588af30c5e14447758153834e1bec317839f0f0e16b454c855d261a075420780c30202054a108c23f207506a657a87870c5e23dc01f85e108563bac0d48abf15620e7c0ba8ab70df616b454c822926da2b8c32c856f2b76283c0ea80c304420a220d4c14515e9045e579862f11ee00fc0a28117022a2afc4058ab11dd605d455b8153034f4b6456c41538aba054a0bac70d2a71054e1cf87870c5e23dc37d85ad261a2a6420782290511050e003813d15ea2bcc317864d25b2050a0a2c62f028729bc1d48561157e4b3c50195ba827f17842e988db1dd503c609e800715ea2bcc3178511007e03c4792813f11ee144430185fd02861b6437186b5118225dc88991050856442c52b911909162b8a0a1d105225a139c26c8fa7223e01040d38dde81e32bd4579862f0b9e572449388832a7616a41ff80f10ad62b8c32c8abf073e19fa078c5cf15d203c49eb84cb126a49dc108831281e349ec3ec842b08fe0a9c078413f959a108c88286492215001e09e80d5007e001c2d48883027e0d540a3834d02e904fe09e800728a6050c31785a9110603549bc813f0616237a09fc1430c5e04fa0a1c51d19f504fe792912d00e2050c67d8cbb09c60e7c1eb4007827a035401f800706aa05140a3813f069a054c0bac17519be3374644862f24020a8c4aa82f119360e4c79a417586aa260a0a9c64d124e220c66f89831912480415282a323ee0a5c64d953309a64c1459b40078bfa04f406a803f02a605d435686d906864de403492450352089496c82ff0c5e2d8c1d4810d129e478c76480070a26205a1a1c03f02ea1ad436c81530bfa04f406a851106160c2417b800b11820b0c92281a924020d1c060842b00825444a77930528190b0e80e8eeb21ea098c850861b0ea905d60a9813d01aa05d49bc8069248a06a43658225052a029c1a182c316c50d0e9bc862f05ff2d94161c10d1f4108962f0842b07da205c1328f8b012254420d4c9670c5e1464697417582a604f40ba87d9220a03f414a9245014e54920bac1530c0604f42158041106605d40d481a7a5b2393a0bac9670a3234bc317912d09c61364894911f05fe48f20a9c603027a1444ae4953b07fe0b0a09ec03f098a1b2c09e8ae902a6145c5664153827a00fc26286cd01aa054c5588abe82a700fc262813d15e61dcc35d81a72c1e252c2a78381076e0ecc5378ab7157e054c0ba42118022084209ec03f098a1b3436586c90ee61aec09e89670c0e173c1d5960f076e0ecc2a783a7136e260c3c5810d04490b0e09e88830c2a180c2fe82c327ea4f5ca9d864d007e0d0c14a828b0186132c21e80a7050e14148e292010a6226f4ac587dc86874fd49eb953b124e16bc14a828b053e030c21e828700ba106a161c13d1106249c32693d70fb203f494593052a49)) (q (ReplayFast.packedGroup 6 0x306a0c4ca6706962c3208bd12b225a1c8489440cf86e6045a05fc6e9000d007600386df0d0a1e4c01088f10a220924145801d042a16142c681c1037207242e2861f08d100762ff802111e217e434287930d12001c36f851101e6238c374801d02b6048c1dd87c7218a2fcc4b98142803b001c36f85ff004223c434285f90a2203cc47187930dd2092418383bf0516181491489732b36066c0c480cf050e0c4c05f81c9279a0072183c16110164ed4008896282c327740b042f5833a4bd2179c9791f410b0e9db89f528810aa63318de6854f12bc51342a591ba2efa14fc70507710a664918370851b1164a4240ff81f203fa136d0992209050e0a183a707e9095e10a815a847b26e403e851f0a1d08be37684cc8447431c80782cd220d05861878dd9062d056e07381611709017e9df82068077441487d90fc800f001c01d815b00bd00ee0038795035200ec0038021044500ee00387950352001c88e828b02b600ec01085f92c9a1d84ae387bf0aca06e478d805303de1614114959908b610641f1890e84572df45bf862d16e500ee003803b0f2a1a240d4d37f052900ee01d815b000e017e0e888548077001c26495c7037606e441c803b00be0a542fc828b04e202dc28883c1077e183c2988257055216d201dc1a9276a048c1458511000e1324ae38295037206ec2fc803b270a0c443658934807709c405b803b05ea07bc95241a9800e06a42648223907202c20d4c00709920a542fc868510aa1594ae381bb0f7e4474288815b08f64f3c07c87ed082e0f8c4998943129e2554385895105e60f9a0adc605000e53fc14a41178c3e1c4204dc50712f9019eb18841280bf017c2b880b080bf593414a403f84520a2a013c40d00bd00962f589a2800f001c9eb803f004a06a400340258d12001e013809b004a001c4428067007e045c1cd85eb0c0e48545498b7b06aa305a08bc295013700940038885004e019c288803f0d161a1404d85e10ba6183c2dc8b7b051a045c48f936d00aa4ba208bc05d14461874406409b80421d847a04067800e019c010809b0bc2174c30385ed022d026e0ad8007044644547ac957f276a411411f8b7107c658c404d8e788447001c6108b7b28c201c4b188e7901363c820adc00700ce00845388a8d148244547ac823f047a411484585e12c620f8a033c76112363d62013d229000e2dec012802702b64452013c03f04462964013842b000e22141cd8605004a2a4c1158c1710c60d5480c817505763c848929109213a019c2e5820b0fb621044008447222108ae0038c42804f088c3028027000e2214012803f087a44049469363238a1d4c36684c5052a27bc11589ad16f627cc3168a9706aa306a115c4d5089e274a09fd36d0515009e0038885004a144430285fd0c0604fc0ba81a7045e0d1c22d8233004e4802112c54103a5088e012813f800e045e1468b7a8207127406692e8806f02943bf4025800e00dc0128007110a216c302842b0ba61b2c14a803d053220ca078cfa109ce441a01dc8c1044a16d2012d229000e00dc012803b000e216c04dd4b500a500ee003802501822dea012c43d046647149b181750c0617f40128007110a144442d920108b6009e09a822b2b32080c31182950a7e24b2012c0070c0a00da003c22327ae088c2f082c3000e144401f85d3004e07dc0ba85ed0402181c01286bb022d009e00382230bc20a342e982c3007a009c27889bb007616a40e883f10c0e583c2db85eb052a034404f88d511ea44542bc91988077009c4dd800704461784146809b058610ac17f84f1044600f401f80910076583c1db94c28077088c01e82c3000e144401f803b290e2634ac383ec8077178496c94c90075009e00382230bc20a3404d803d0ba60b0c288803f05761aec0818309235a4f54419841d08564b64233802717b2034407883eb115503c60fc826c8137088c01e85d30bc20b0c0038511007e002c145813f040209b418b83c701361d4c1f685e101e10a36183831e84db174c35a8225103a4f52111c223007e0b0c0d4c511069a26ec2e79229035207dc1a18a5b052a16e430a80dd01ca0a7c21e928d238a01743678a75129a00e44b441a98a220d344dd85cf04da06a417f426d869a26ec2e7800b05fe0d0c30b8a5a8447001c01f822302ea17b40fb82c30a2248a410080250d761af41534117851a0a92012c1f7022e0092111c03f000e0b0c8808511245209b4213841d0b5210541118f6504ca3c242259417288209f41ff83670075088e01f82c3000e09b48809229084e105420e85a9060e0aec01689b504ca570c85a87db20fe505ca2087e7008e09c41b3822306364352213cf41057640dc8be907f0b9609940238afd216a374c068809128423efa20dc19b016109b6914826c882b48a4a5d426d84da40da209d4b50826518c2f9833c87d718bc1f5881715050fb6561951d23310fae132905715fa3c22136c26d22f90df633780ce85871e4c01088f1000e144401f86050bf217fc30786850d1248a416181750516080415486cd13c6238c4bb83bf0ea64f540d08487089245aa161c6050bfe4f549148689007e0084478860f0bfe17e43028793000e1444880830706fa0f8ca5d89b504ca42d42dc822525221bd416186cb08310df63028bbe85e71a1401088f10c1e18143c9861f0d0e2ab2100c2011476) (q (ReplayFast.packedGroup 6 0x1ac032863526bd10fe1aa8af6837b06f45098b1103be008c58c812915ee0d541558b130a364d743de87c30f8221ac3da88290ae60f6c58b87572c324db2155c1bd14262bdc5888023163204a414888990c0a2c7a148c0230a322c620decb110313077c0118b1900422c7c57b835511da20a43e0815929fe2c4a0acc1290a36469a011c159163e008c58994ff142603e41488b17095602ec588878b0555008e01187651425008e20e8159163e148c365879501f2034403695c70b2e123c0dd81bd1622153c25f824900461bdc29a8b1716361fb421f852d10f620bc47683410bb5008e27a802307f255040c44159920603e40108a130a461b2c3ca95c70b2e123c0de8b110a9e12fc12486f70a6a2c6c4718b0f02b214bc2d1887b164220bc2df42ab8b862bda148c521080a0aac234849c81f30a4458987830eda03e458e8a6708f22c5c331866b163e12cc2568a13162a079c9bf8765257203149818a4b0c8e145458c854f16422c6c24c812909820fe44d184f302a221b443a925688f312a4253863c81f32c743c18a67091a148c37486f308f2079c07185df245203e441a90fd16160c4c26880ff184d11e65338b1d091a148c58c81290a2a0a445898a1300da077423c8b17053b02ec8e3829d0f6511e623c866f051d12365338479163e0a44589848d142601b4324866f161219f4588464994262c7c3248b16891b536c58e4479963a0a4458986530042198c3328a13162e2c2405d8a6700da07748e387b3109e19742468b1907f2148c23c42918c0a2c7c32a8291162d19565338af7163a53fc509806b0c9349ac5884291963a198c33794ff0521191e33786630eda11ec95c82908c7b2c7c0108a1288a74e64229811e8c67067407c425d84ba0922316c61112b1188e01089c088274d6c20944f989f22ecc53d8351171918562e793f4840b173410244578eda115a2edc081000d0c0634492e124ea003c9ff85db27ea1c143f48301090a1d32118c331046108ae561822a865f0cbc470853c8beb15dc3a845f3814e03e212ec61f04b916ee2dd8c208bdf008455345dfa9fe29222ddc5bb1851175e65e8c268b7712b46214391807a023c496405b80b604da1c6d52f18310e2e421838b071a0e4227ec4fd12f9033e2c680cf049116de9ed8c1a88cb229423287488b6b1db43ba874a8b5f1984b0744198bde10622d6c5fd2aa2100a1f5c3eb047e0ffa2a9c55317891696265907d04722ef22cdcab907d9131e26392008b2710d4aff4581988a158458e4579a13e406c13291288aeb1774249456f814a160229ec2811311053eac28b62826304c429e814e8ad725a41e0456384e202da1c6cc03071a2c422adce55050e0df4abe438b87160e422accc7314be31fa2a9d589177d152e2358d72858b30a44318c4282af0b1480481572049151e4c382468a8b48841968076870b0e141cf8bae8a830994851453f87ce3cd20cbc0b1032e02ba29eca17127514ae1cf930c88eb11d4484451f8aba311222fc45f0a8d0e6e1cd8bda8a272ac464543a5874a522a141c61b050507ee0fd892e8a1f23c401089488a1b078c4cb450b83ee27120aec1f702b9141e32a86570b4914166228c3d0ab62c72281c2e509e10b2616485ab24f5102626c88492189032620480c88747107ca9d438b8746210c1c58b2a8a03003c432441385ca09221d2c39707160e9464f42b181f6526420982b089e3097c12444b1896230a21c8c84318be0e445f4428385065422258ca2d0962310a26cc4f109b214044988f708a030b541698f7a89e323bc170c7cf203e0b847b744d985ae0b4416c8fb687d70fac7a144bb89762144a8b8f76899b1374271914c89773ecc4859026819b1d4c9b180cc896f3f5c8d484e123450b2691e8163059112d607e891289470044a6b422589fa13ec11240c98192127223fca5d206511d61e682b0840b4f641024469837647c2167c79125710b1655182dd058a3e6a163c2c71f62452c16790cc88b7133445844598b2644e2227c11d0ff1033624c8497019a49ba164d27b247a16cc2a542c7858e3e6c17090de858f0b1c1648fd0884f109c4b0444791ae047c07680fb067d0716195832d06ea07140e94157858e3dd2056c0ad0bbe1f5c0ab40ad8fae02b42ef44279512294c2518a608193032440c441f8eda1f2220bc76b0ab1064e2e7863c830f064c0c381d2882b40cc83d823b1e790f562e693d904150e261c483d488271a9c9b8437583a60dd4527440d81da0cfa1ffc3ff2071098613085610abe2f22130cb070aba2bfa126c24d04c10ffe5dd903c87d73cfc26e8f46849b09341f5824d22fd09868bd826123050fd65b2855316c10ad681e8f470476420a159c2b305690fb69b691c506f90fae26e9172874f2434550904905c23dd21b9c61d2465097e30f837304be160a1cdc56116050dc61538bc4869b107c1a68cdf07522cda1a6c39f073a2d921a1c8cf1a2902d605a874a860f1d149a3424781f61dba07fc13b1f75031e4998246803b001c063801d24521a14145897301fe0a1c0ad81c90b09031e2fc802111e217fc00386df0a221644101801d0a46275414586850dd21e5c4b982870376031c2ce885d099503fe36f85110b220084478868511c61ba43cb8973050e06ec0e4859d0b0a0c1c0d080fe858749dc26541f5858607d218fca971802) (ReplayFast.packedGroup 6 0x7e413e85cf27ea193c4b6454b8a960c141ad80068a97150c0fc86150b7a1354145931104fa09ec19f878d13261c149ff801f0edd150e30b95ca860b586c182828b04fa0f44382877c8a5f185c0fc820f26221cb439b8609002914862e785210d12572ca9886130a221df4296c22d000d148634484ff8a2215ea27ed4df1885120e2418cfc895f331c0108bd8891f17bc47e4483920e3492230c1df073254d423042ab805a00bc767427782f612da0e7c313139e4f3206bcfc51b3e0ff42418fe107fa09dc53e8ed52bfe10ac7e48049083a073c2f08f7b122e0aac06b921a87fb57fc1c8c43514fa001a13bca7d2bfe10d40038a7d1daa17847bd823b04ee3e2217cc0d126fe2352155c26509fa3e4a0e7cfc5039e17847bd41cf8042073c7c9803d290e1a240488fe108ce0aac23b8fcd0c1629f476a86730c6e09a47db935b0156529c45d8fd126520b946cf868b0b220be47e4828309162f2a17cc609085657541fe86e1113d073e7e882ab0d123f843068a7d1daa008433985e11ef6099431b8a1f08d612bc7e68b7b16e2073c3cb84ff24850aae53e8ed505f23ea411f82aa85f329f476a82771f1208ec155d2291ef509de53e8ed503ee0a2c13d82771f261a247e88fe124523dec016839113860aaa13bc27706ba29f476a8d9f04f60a047c9852d01ea0d7c7db832f1fc20be47bd802d07223f42197c5ed03ee123a13bcd9f04ee3f842e7828b0502148415542778516189453e8ed51b3e09c413d828104fe0aac7c9860d24523dec016891704ca093c3f987db04160aec290827703320a54072835b0de20cba290c5ed03ee181c3868402855709ec7c9827f050247ac2f682711b3e14b49148f7b0a423edc18a86990555148653e8ed524523dec01680b71b3e1d3c24783b91fc2245c15d860d04ca082c927824e8723099430691eb1b3e0d74145828104fe14b407a835f1f6e14843a7846708de02c47ef83911f8914b6194895b00321bc42c145218b96367c7db874f07720efc15d871325aa082a27fc4351f8913f66cf82691f6e02449ad82e5080513d6465883104f6033430f85ac89e71df4201800689df085c02193e100aa01643d844bf946e12a463b40579caa0df402b855a806b00d400e44b3a20e440c26e90fe894b06743a84457a63e115c0794445852a0a2c3328286822f045c87b90f30e3a43d21d6c7870f160eb21d2c7830eda1dec34089c687270e942cc8713088a0e4c1cf8c5e892f30a451684a5185d0a0e24b82830931129e37786df138d07162c681c4813307dc3208333013200a223ac10d021e2be21c2c385291110a62ea88da84631dcc3b5842904610cb63b5832d08e9124e00586bb0a85090e03881df0f16090c0324451861e00e40ce95c487e717749ea42eb85d6048a125c31904950f1e8f5892d065249b445f8281080509462e6802d05b208fc10440f584a2435c07a83f321b103d6914900b14fa3c5c01680f520ba08ec1e380d1008e437c12890d72556438c21280750f561e6c2e98492878f0f1c22890d8878f094486b92ab21c6174c53e8f1721be1084914900b005a03d482e83c721961cac3d5879b092750248d690da878f174c12883c71c1a120c87390e501ea4174914900b14fa3c5c11d825113a243443a882690e462dfa241c4830d1215ea228d0d704a20fce2e9842b092509461288f172742435a128d0d704a20fcc24090e487e73e74272859321c509467ce825121b6435c2e983f1106610d4007801121c6139426d90e50e0e4382128d0d701ea41740239229201608ec7ce90df07e2114420e843521b250248718725107903d607a94131e2d03d6145827b212a48a48058e0d03ee0a042f683f3091e439c13280f5004218143b040f59c1a07dc14582810bda0fcc24790e704f64254914900b04ca09c407a86190b52436c0f887f70f4a435c21590df21b2122c2a540f581ea174c86b40f587e61bcc8718e0d05160a0420186f10dc207dc2f6848f21ce09ec84a860d2452402c13291eb04e201f41018607047a1bb487080f50fee07c412890db010a118c23d859710b503d620e828b050209fc41d84a721b61fb494690d9009213bc07a90de894f383404984a708c5123e34485cf0c590fce145827b212a0a041388e0d28263c5c00383f321ce1a2442c877c87e748a480590cb047e123c01685cb04ca183410387db0fe607c412890db010a129c1f98f9d062650e2253c47721ad123e914900b21a20c3c862826316d103862f0801c806300c4a5391ff01c21a8a246c8b90eb511e646188b288b753bc22d446980da289202fc5cb00bd10fe38294d287fb13fc4e443cb8ba6236a160c4fd03a5025600580948567173416c82c08557098c5f3409b8136074a148d277049907160e282b284ef16ac2d3941a837b008447886e108e6238c1dd41b58ea24d6cb07418982aa4a6207cc19d023103ae29a84b881730084040402394ce008c58e406586aa0f6a031c6e90bb5008e0de8b0900462c6409480f916220624509843f00c60a441558b1300da4d743de87c30f8221ac3da882909ee52741fe862907f22c5c2578789093a2c5459081bb2655018e21f81bd1612008c58c8189142602e40ef83cb0252161c48289010eae1d8c36186c50c5220a441688250f8206d43e588a104ee022428c81df025223cc97280eb00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1444067453d8a2214f22a3c5110a8d140e288850289e3144427842258a2208920c3c511030d08f6288823c845f144411745b78a221ec2057c511015d084e28882128b5b14444d245a38a22293a012c5110049118e28884628b331444320418d8a220632183c511060d164628886188b1b14444be458b8a221d3a2c1c511124915ee28888788adb14444bb455b8a2228722a5c51114450dd628883748973144425c44738a2211ca2a2c51112d9150e28889e08a8314444e4452f8a22272a28bc5110e7d142e288850a838f14440e343ff8a220ffa27ac5110dcd13ce28889a089bf1444461415d8a220572262c5111259130e28887cc87df14441f744a18a22168a24fc511093d122e28887a88913144438b44718a221e12236c5110ef9110e288844288d714442c144498a221dda216c5110e89100e28886ec8803144435543f58a2218421f0c51129b90f76288860887a314442c843cd8a222e1a1e2c5110b190dee288858a82031444080436b8a2211b21a9c511080503ce28880f2869f14441ee432d8a220dea124c5110491074e28881d2865719d428e851715d10c9e288897e8583144416040458a22060c19b818f0089052e0a583f4864b49dc18ac5112a961bb2141c2d901ad059e4f3816684bb077c31c41678046059c2db42478a2213ca0f5c1eb00421122118c01306b5083628880fb05da0cb4378837f046213c42018247041a0cac1b5420d8a221bc41768403048e1c1428882ed01f60cb41e682470a8a033a0edc1db157500c62888030836748a418a4103a6da1c6c14140838cc64db408140499f56174c9ea8fab1f6206cc7d78083009210e421a842b1d963eb424580cd041a120442a8a53179601ac571420d9f5606cc0418fb1064a3ed47d7846b08723b2c066842b1f5a122c0248bc3148e01ac56941b39f56174c8d640839f5600f40248083011711dc6d040839f564e8410681b31f6200f41928fb500923ebc235825d083a10d42158fad0116122ca438083050644745e5425dabfe3eaa030c061000d08c6288879d04f6005c118825c85f3174c2f5842b0c0d01267d88fab05f2038c76592291ee200b420e80d1086a10ac7d98fad00920d3c7c081b30bca01d43d5879b08025024193434f8a220be491484351f6610ac7b880e300420c947da85ed000e53fc0d384f510b609947c64327891220047d742f981c63eac01080d1064a3ed476582f90ba61bcc46d8f9f1f02011c2f086071ee21ba42f580d71f5a10844fe42f98042174c46d85d300421784aab8607000e06cc37885eb05f10c969eb8faa82930524238411194ca04445394323898623ca15ec5cb05790c86010801d0c0a0202155c42d069d08de3c58236852f0144071929a824f049caf0406f947e01bc0388a0884ef0084540426b8b360a2a133cf311ece1c7c7b24243a2fa1c7c8bf417b84ee05ec27484df2349065e47384e709ca455a047c08f125a065a120d2670e3601dc4bd421d8f4601dc93342198fe6202434887ba841b17847d5416b83d64b1c5a24149894228c2093c12704d21502093cffd04ce4082085ca39208d00ae1558f7500563b8a05ac3e30ce901fe04e818301da24b2021cab7165a010c03f82bb02162eb40ff8353023a048c7b7407f80862cb4a2d807f004232c464d93f710521f0455b8bad06aa038c0038f19016a01c40948ca10a4a32b205ac3550a2a53aa03fcc6100862adc59681d728b600846588c9b077e4fdc35d878d10521f0403f8ca1016a320c093834b25ee145428d889f195902d636684c50a2a2eb41aa807104861b6c10b81250b0901fe0108cb1156e038c00385150a4a32b4086812900fe0d545d64043956e2cb40eb945b004232c44d5834119362134414882710261ff42978c6106b2320c5d68127016a266c1df816b1942052402182170432087411d8c4f07a2030c1438a75048a32b413586c5064a189c31583e10d2d010e4d5804326fa29d46564149956e075c0108cb1109a20a43e0814882d72adc6418127175a075c0108cb1109a20a43e08071029304340a440b598c229f41ac8ab703ae0d040108cb11936213441487c102d602d410693f30bc21f74641812706825572106c10d1ee102d655b83591906049c5d68341004232c464d884d10521fc43e0882f0f160f14084820d05da0c0c0a48db1200a40b4038828b1942166c654865904820c843b3867f0de2180c2fe87150c4a02d4659416b956e31841ac8c83024e2eb40eb8341004232c4426882910261f044d581fd02d60a5c084814900e208ec650937d064e32b43b18a750cfe18bc659429783fa31841ac8c83175a0d043758315052e0c8c10b810d036514be5d682bb07722adc596810b28b607fc091811d1ee1108e2409496858b0b1401084968803012421184008867024490543cd886625c20c4c5110c6501960ef806482cb15540c440c9879a059200dc01b01910c163bc83048a1b079c2ef432d8ef60cb2223c0550ad9003e010800e87ff07dc2864299879a0a62109c5d104250dd63028a5a8027004c223430783c61b3a064c00d01910c1635383748603144418340b5801602d20d3c525034d070e0e1866684bf2ef407c83fe801f038c2e793110a5e0c149fa854b1192156c2a1835908061e34382825f27fe0c04053800f003e1a0a182c305000d156e14586172622) (ReplayFast.packedGroup 6 0x1344968935505710e0e048844486cb2964aff408b807a022a1a4c38517525222188d149055f1c748a34257900e0e3a10dc3fd1f41061e2c9800682bb038c940868925da216414089390d0d04ee1b380f480f317ac03c40e98dba0e0c35986b90435038627e8c20819f17dc02e815c80cf467438f919e80af001c21a801c806b1a2c34285f9076e008447888e30bfe00d430286890682176c09186e905160d0401085db11e20924101805701020d941dd815b0e160e4c3cc80670a7e111c06783c50a8e168c26c804903ca58bc09d8a7e819f1c2c0ad851506820d248629201296258bc5c8936d171e29cc06c8a2080af09241b28341019e187c4518256806b0d041b280210d161a142ff83b711e217e41248203006a015c03386050bb61ba4070833306224ed418740e18c0a0d0401085db0dd217e41b2868b0d0a17fc1db88f10492080c01a805700ce111c97d85c50c3a20342639229062e14a40c392b680cf08542c280cf0392111202bc035004223c42fc85ff0d0a1a2c1db824904060d941a0828b00ae08542c280cf0f89015e3028341006a17e42ff86850d160edc124836500ae48a4033405782ea111c145868b01d2020c2b682af00ad019e30280210bb61ba447885f90bfe080c3458067098e03840f783130372067c16bc59d0a5103862fc84470666162a01ac685004223c41db88e30bf20d941a0803501c22674a62826e81c31a1401083b7068200d430285db0dd217fc3458081003a0384955942f05ad058628987fe806b008430280630d0a008447888e30d1609242ff81610bc24a9401a43b78042181404086850ee6091a1b2c017004223c41b284a10d9a056a1b2c3b70d12124a11ec12929e5005e00b823d017e0d0430185fd05160a5413880e3016e001c33086df048e160caf6943f007e056a00bc341052a0d941db80e3000e21dc0ad86df001a005a1b2c00b052a08f405f878d0b5227e41b287510e9616d42208429007e0d040b0815a8883510417f423d847a029c53b423d8aee02fc053878d0e9223c43288294807f062c051809d01da131200bc52f025a0a22006c00d002e00fc2e340d982520774036829c817706ac2484065969a29ac0328021142a181459e806d08822d4411e8b49095202ec57f8b350f120d5406c423d88be181459e8a6b0f2a167c33181b903762cd4074849d07f224442ff8aff06aa12dc5a586cb0ada08f222fca6b004228543028b3d00da077428a8523169604a414e8b490de60fc41908e55010511065358021142a181459e806d03ba244422085150a462d2c094829d1692198c22bc65108d90a76254829c8883181459e8a6b0a3a008450a806d12222cd457f808106aa3c840acc68508e501965a68b4f15fe0a5459a878b14d6019441487c106aa077ca7f8b3d02b21d945a5443f8c5e14aa1f9c4d1296a4872117c4cf242e08bc00c812d24de0cfa16bc313076211aa141c2d705050fbe25f8c6e829f053c5a642e5803211aa05fc6b9017e1cb43a1800b05ca18ec32783ee85cb02fc396845d017e1acc35c82e5051e029ca9840bf8d661ae41f980bf0e5e11721f9c28b05cb09c405b821a817f1ba43c680bf087e15dc3fd87050122481417284f5000d04e60718006817f1bac09c818f030602fc071836a827304e4a0981a38dd602fa09cc6eb017e04e407183f30aee068c22243f381c64814046844482731bac00586b30d724e94a208091043616c4380849f08ae001c2bb92048007000c09c438f80061d9a1c1c7390e5e09220fdc1fb0f1d0de6382942486cb1c14a85431b89be08d213ac19b094909be2c583be838b07140cc400384de1104001831b27ba13941c14003800609d4279831a84eb0d9413a40fd81fa00e4727895f0306063c14482ad0266074a1b2c44106ca0fcc18d4365883a10e401e831b0bba0e3c22f93d723a246b441b837908ce12b41b2426f84de1ba418d44f3888210ac2ba44ad908a21c222fc5890b0e591a18dc31b08810d8e01e8481033a558a18dd3d107060d8c18d84412556138c13742c18a6e0b0219dc89f24f50c6e2748002857f148c3ca889e844f0c6c15f8226860b1dcc182833a860f0314183434983de056a059c0e300d20d04051809d01660d240768584869348a405980a706822b941a48937095a2ab4a7f851281670d04003809d0146029c06e806903c6142ca51819b0342162c0ba84df01da02cc09b892307fe13cc08085a70be20fb422f922701ce0c4c1db83b124ba127a285c341000e027405180a701ba078c40585ed0a160ffc3f785110dd20c5a288c03f01cd0d260108ac100420d541a48ab2832f065c02444f78eea14e43f644b783be04a40ac851b0f7a1f0443588292c2613da166c6eb000d0a7e2b88791096e0fcc166417b8ea20a7c3a4417782ee05ec7ea80d6896f10d42cb42cd896e4c0c47885710f22190c328874881eb266416680d7059603d2166c2cd114d12de981829482ef05ec25b80d709ba3f4a09cc139027605da03fc51100fd097e288825e811f1444047432f8a220cba2e1c51129e102662888098894f144425344578a22115a07cc51101f1026e288809a81d7144407543c78a220f1a0dec511037916fe28885f288f3144423c44138a22104a04ac511012902f628880bc8833144420c41c58a2207122dec51114a904662888118819f)) (q (ReplayFast.packedGroup 6 0x167461f81b902aa04342aa817906460764050854881ef311c54a80b51872008c60c838d022a30fc9a88a4b01ed04563c48a9503ae0f644168823105221bc05a8095187103de51780d91861030e3b4876d045a091a05acc430eca0a52050c34b0a622ffa04dc281037a0a5204bc467012e0284963854f0aa22ed45ea870302c6472405a802103c62f6453f8b7b051618c40ef80c301361e3405f82490e9a194cadb83812a3a19ea05aca590e064b1c0bb8bbf144e119c53f808100da02fcb0792e71e79028604b81950142153c19a40a188ce0a9c2a7809703c61fd204bc46704c2157c58185511602119c45a80b0812b05943ae8132811b0b9c236405b858e0bac1d3404587720b841e0403b8622452a009c03b0de6066c0c1818f00721b840468045031e060c1c7803b0de6067401c8013039203dc2388359020e016c21e80ef0521004e3708039008a063c0c1803b0de606740e980950026063c0c181d30336002c01c81150c960ab414940958b6617f493d80d50499023614a800b012a110a022c18f00720c0c05f80970dba11c4009c35b088e004a01dc6f3007200ec22986f300760284010819b0016060c0c780390d9611e404680452a21023604683828143066c005818f26aa04d42168044807700e401d93990de6067430280d50dd6093201dc0210306063c1b58039275e1bcc18180a10d12214c0c1818f007618141f88025016900ee13a82bb004248a4429819b0016067401c820104820114049809100760b2447c42418042580413340a1822a0c0c0c1818f00724ebc0cd800b033a028419b804509be0902133c26705af041c21e4267984a1d8413342418d12041c243824105ae0a2a1b9c10b16d10dc613f9362866b4d0c14a43338ed61672190c01f09690b8694a858e85af199446642a1801a0a8211ec399072e008a099c5190479036628d80d8804f04cc01340eb8ed203aa04ac1b90129035e06b82e0825b00f409642d58c0a2ad200bc021002d006e00c801a85a702741ff422586a21182075c77501d502560e4809483c30894193409b8d42026a09dc13b09b1076e54884a70dbe15120d2c371177d05661fb9633171501be56c806f15b6056456e8a8f0c5e069403283a90ac22aec0ed95bb0ebe10fa0d2cabb03ca056456e8a8f073e01bc56d862f0f0e1e542ce91f12596153c2918ad715aa130472d81a511590566547806f15b62aec3c58ad9258e1e44032839d02b2079c45a859d15ae153c469415980de2b6c2d08a0880df181456c8abb11d617fc2fc806f0dbe0b4c56b820307a101be01088eb00de05642ed406f8bf217fc3cb83f1004201bc5628a7b14122aec0f088eb15ba1e2416a83db11ca20b410b87b7064215cc56983cd10aa490c2bf42d58f121e5c1a0803509f224dc032860f0d9a0e8497185610cbe4e1441382490d5a223c37b872885a70084302806f010229ec50481e111d6148c3798ad507e2007410b82d315ba1e2437c88e5006a01940b294d125c50b4e36f84a0859f07ac2488436859b47f49ad410b821628cc13490a8858717342e591a08553038c0584201a90e106c100429d81ea0b3a025d07b0096456214bc9a7042909ce30d861f06a508d62fd839481e303c4030422393b245f2109c78d118a09220eec17b0781071e0108031059a024c0109421116e022c36a41918d9a171a096c481086501460289212824b17ac0c840f58272008439884852bda11b206bc2d505a6035a030c0611e424e84880406b88fa48aa01dc497055212c2014c02900b247ac0e481b90bda07dc01d92e9046a199409a833500d603d42ea85e10d16071c37484ca81eb17b403581910a2a016401d8235066604d40dc91eb004200a407a81c1024a1e743448083025a1ba418982130ec22a145148bf117d62fbc0ee829c84270084139814307de09640d09312825b17b402c803b046a0cd4345806b026a06e48f592e90cca00a410d81c903ee180421a81c70dd2339a035c03b004247ac0dc81c10986001a01dd1eb0a5a00ec42c805925d20a04236403b8792016401d85d51166178409a833525d20a0437786e923d600a410d81c9037217b40fb81c719cd00ee02c879d0bda064401480f500b247ac0e081f70dd2088c9b68281046a091c09a812d06660c4c01d814304e6084c5158527079603bc161403b950a2fd45b48bef00d628a426a93cb06e600ec5f6406b80d612ac78f422380b24ba2109c28904b100a602c92e9050217b411a829723d6001c9558213048e2164377819101ee06e40fb936d00720624014859d0126121c87e842700fe0512109c0590bda08d409a829723d6001c0dc868b0c0a062416b4191885e52c207ac5ed00b208d419992e9057647ac14081910426048c07a4213857601649748281032217b411a833323d607240dc923108e2010411141918bda07dc1094185830a06440e9406f947e01bc2348a7a87fb145c4b443f7ac5e58d21e2c02105f10e3e07184c285730274076858a820b0414a8641c58576071426c42a7978a06562ae8bda815f14bc0ca80ae82ef0a9c5df416d9282512a083c3650ba64f14053809f07ee46b4aff8439086a10ac01e85fd000e1b8437885bf01ca03741458271016e0ae42c1810702ee0efc1748413089205b44c043859f223de41328fdc85731b84a884107836605dc08395990d52) (q (ReplayFast.packedGroup 6 0x9443f08887005a001404b82d90b9a173c34484a70dde1b7c389848b05661ac434891692a3e434a002c04d22e200048b785cf000644c409590fd245240cc00287130e7a1ccc1ee86cd079e54dc37a807d07921a3479e802d047e0aca002c00122de1a24061819c8007000c0268381000245bc0058005083e1a24122874d03e60bfa002c6890e2645c409590fd245240cc39d8731045a3cf4016823f05661a34347808d22d20cec0ca4003809a00048b786890c9a12148b68689094e56348b54001a45240cc018805100063cf4002913101c6002487e82d10282183413285cb0e3e00cc3f982530002021410587e10fbe208444583af108e05c423392f480671c7c40f8889075e211c0b88467055100260018f3d00a2004c0194005827a0142001c05100621834914903304ca172c724802d01fe43f411f82070fb61f8c3f987af04a60014042808701120024898819b2842008c068800300e50026914903304ca00c401685cb01fe43f411f82070fb61fcc02f860d049e196c3f0882110121f9c0288e4905a20eb400490d301f643f4914903305a200b42e5823f040e1f84410804d22e206c438f83af02e246ba004c2d104a6021c0048005049e1eec14d8227063a1a5412b8278836343f4914903305a20e0401685cb047e081c3f0882122e21c7c1d78171041d03fe9149033005a014430682650b96037c89880ff05760bb4181820b21a645c410c87da81ff050402880df2262004c01c9229206600b4306887f05be1f6c0e5884921a5037e17d813480bf48a4819802d00a21834132805f047e43f40269171245240cc07f80df057604d207fc7130e3e5004898405fa45240cc01680510062183413285cb040e017c31b87db08ce1fcc129808501fe008403640ff88360bd4898872322d901467dd80310c1a48a48198265009a45c444087db0fe606c41274031a45240cc132835d03ae013410090fd00a208948b488b9279a00c411f804b84723cf4a09907a80630c649148317206645c47dd88810fc220543ed87e721fa0b641ab88d901fe07648b580e3006210c40254225a2e213847dd4097a45240cc11f82391e7a4a0483d40518072080487e92292066025c11f82391e7a014483d420f807245c491484511c9e45b426e9168812f48a48198265009a45c410090fd05b21f543ef888b03ae183410782f12262494404b845122d9083e914903304ca01348b8820121fa0b645b4420183ae50647dd804d22e2075c1ae84e122d222e41ac93cc83b3504c07f41d7809a48a481990d303ae3eec017826505960d7c898835d22e21a44274916d03420efc38983d483af0d7c09e9130828301348b840038282000a0e9ca191ee505ce01081728397098c10c41a586ce0752019c03307d2484a0cad16b22e2139c7dd4179868a2da207bc013235d02a613e84f080c7419c89482bd2035013e7ae8ee304ca5352026c1950dd61ba401086890d161a14478840100c608d40bc80070152013431088e915160a2a026c02107be121c9de804f009a03da054c6e90dd6001c01080a882f305e4031c0210dd6018a0cec3cf041d065637486eb0a5905e6375839081bf172c06f40ff81fe3cf2088c021022105de01a802882d30084478845682cb57fc1f14157a742001a0a6c00702571a240958294826b004c08e413387161c14098412b82560084007832f05fd04ae00a8a90825306940108552822b0a0c81e82db1ee5044647883b70941043e16a800681ef16dc9b040d98a6a0f42064d4b50d9a0cf429481b90fe902560ab837280db0a545db8bd900da03642918bd303ce03243ca851504ee167428680f7012a2c1496381a128fe43a207bc0d929fe032429181e70a1a1e542ce827706a22e945cb86cd01ee2f1c04f80a5054103de13b850f08ce037401f800d028a2c14aa18149273656dc24e40d9819204e204ac12903be0434aa4814d17ba1ef42b3886b10e602545eb40c9955e2f6205dc68507ca091a05ac02111e21b8447140a180264d1a035c4592269009e0b383770261005e23a8110802b0054375801507ea083c9eb8017002a0084379874709fe029ca0286d4802f0054375801500420fd4441801500420fd400584ff2ab60dd200ac017014203d400a841f0016148431f8374802b028400b800b01ea1cdc39683dd08ba4a0c00a4017802e028407a802100d64b443a193d7076a02d4a0e87330e7a038c00780e501ba032429d956b099e12e4acc925f2bde096401380a502d1005e0508743016a507407a93d70772005c17940b5814206ac2e780e30bfa091c3b9855a81430e9401080e30b9e5724123406d852a02d461c8a9500da05c460c80a117ea310c28c94ff18462df41aa84b72a920fe41fd8c47017630c2050c23d127d01b660c89e9152a077c011806d185602d461c812901b2311c3c480a107b6310c414886912ae15741918109021e2fd407b8c090762072c61f84c109d503de37d838881b3008c9638c4281431ab454a81df004602d461c81290f120f6c414882d10de208c62180a112ae153c2b486af064630fc5fa810909c21bf40958c0917fe0d6440740a1804607943fa406d988601b461180a1188e224cb018023071a30642b28115187d02860368a0b184501b605a8c39152a04a428d8893004603dc98187910ae228bc60c80d900da30c4112935117ea) (ReplayFast.packedGroup 6 0x1478f80010bc200bc02780d9007a05d40198191155900ce0008005072100be000800507222dc2004c0ab000100160958f5d0002178477180051d9e00240198f2f04d22dfc02e8303017e0472002c28b04e202dc0958f5d00420014797802f1ebe0bf4074830d045500be0028f2f025600042f0802f01b204b42748f5a805f00042f08ee312321f6c17180051e5e04ac7ae85cb068207b4065892116de29c45b481df05d23c44348850700f5001600085e11dc604ac7ae838104d22dbc017800516fe01545bd402f81961784771812b1eba09a4538834111da20a43e0802f0b960b7410487db10122da41c082ef1e2203ac7ab84bd09b60972075ca7102121a74086802303c604142f140e780fe047206cc9fb1eb9032e010800300d9023604681308187028c15c40c1882e107c00580f30bda0bfa056c0ad27a240a2056c593204e138c026902c815700542ec409b83d6015a016c02d1731015e0108365000100ee00e80572bfd00b6016803a80bb00c40198b7e803f004c0a240198ba610d4166846c802329f406092ad002217b422388b10daa007c378805d06624d5406182811dea08bc00c853309320c9202ec6f1116249b445982810032030c36585ac803f1a2c34286e10185004606590630256088c45886d500ba17dc9b1923b238a2574a5283c30466111c05680210d160f4429a84890022026c3fc826902f1004600f80110daa0084338818d015502b637885f7088e08cca52805d12ba471491d906303ee22c436a82490a6a03ac05686710a2e06340d4857c815b0f0c06c80ad032903660728158815b22c436a84ed0cc2101438680ad03c6079451540ad815a0ef43fc40c391621b5420182490a6a116a060c21701ce08ec06086f314fa3d0476682b48183085c26580f105e6020405d80c301821a1434584a301b1039e80786f3019502e6040801d0042169405c8239019610ec25190650d0a1a2c06cc5ad091213ec06c40cb83a640da05cc081003a02e421d92ac817302e400e40818b4a035406580811fd62ad476e82391de102062d280d5019602ec04080c08197032c06140d5a96a134410a40cb8b4a032c18980e681970fcc26881cf0a4a0c2a061c0f10876030205dc0e30181025e0368b6917262e445cc88d115f102361c08133128d022e1dc8735011616f429e953c81170954209408996f618bc5ed408786a2086a042c2c109a501f6026923e80cf0fac2594045995e0472018c001001201140184055853e4f2c3d64045808a0d8c3a8404582560e42019c031000210d401980010006002402a804500ce055c039c3030269019e01682af229501560958156808b1c4c8a49199005a015417b8045273e01dc1a44045a33201148ce4055a33a1e84022c4d7232d00ce1b1800080630354000402d923a019a004c00101aa00040018009255610e4003802d00b201540c282fb024100b601892ab239a411421c8f59005a00cc17d86eb12b61e84459919b21ba092c8ca4033a55610e40034031806214540ab403180820bec28a81f7280a047c018837b06e2145419081be8063067c9c040098002002418481068013002437080410461000e001800100121bac083813500134e849558006800b3d741c38f2e800700042f0800127420a2c000802b00622b94001827b000a013400488350066011484d823f1e0d01162e485d304e2099410587db0fe607c4022823f235a3d42022c21b221e139c23b93cb00c100ce026810715ca09ec80a80050066042c3cc403395ca0a0413880b700660f2c05d82470ca20eea019cf75000610d4019403180623dd4026904909ce1bcc822403389ce4112018c001051600cc018804d0de63074022823b09ce3d7a022c4e7211d00ce3798341005217b413f828104f6174c0958271016e00cc46d82f90dc203cc1a981a70e1a0114137810a80bf0ca41728692808b013414a84c9008a216c7e74045808a216c8cd404585c6041c5f94033868200a413f828104f6013409582710042011430287611d9e00cc7af4051809a012e010810701350116010804d0216041c2c58423008900ce7ae8f0704ca50b40458f508007013400140319d9e3dd411d8f84801327c488c40058ba61a240a6843511b5000e8248f5f047e446a000c001216607e400180050b9e4fd43f492692c3609f43828212800b00048598005245240cc8b7800904d244c41bf844b08da00c409c9436806300048599229206645bc004837f04d244c4225846d009a0652004d16f000a43f400090b30006155c026917100121a4434790d322d200c438f81a5226100c6acc81d509a20fcc387836729f6252c18f4009809a45c49149033000a43f416c800907aa0814016804a80130004859809106fe001487e9229206601348b885cd0e3e1c74898916d02ea112c0d0907b08da51ec8b58f3d028e19b40ca80d1286d000e00282d500060072002c001216607e4139800513865102002c6f322d604ac8b78001216609cc0029229206620c483d8a7d1e7a105401680472b861f8c3d7829501a2579428e8072800b01348b88001216648a481982e308fe08347dd4003800205d48594001800245bc00191310d120024095804d048a00140ae80e307920a3c4dd828701964ef2004c5e90bce1514aed4005800245bc0958f3d000e00048b7812b21fa48a4819804d22e2)))) (q (q (ReplayFast.packedGroup 6 0x1ba40078021128e1c142da80050012000416784910bea23fc07094e300ce4b3c1e9882d00861f44960400f81c6001c01084a701ea003a002c0e3000e1ba400480210a9e013c1c08065000a00542e78193074600f2002c04f01c6001c37483810a9e1d44002800900ca0d340008021014e02cca8e400580ca0014059805c800b038c00386e9009e0e042a78751245202340b3828b0dbe1bbc1878a1b0009019602783810a9e038c00386e900420194033806f094e1c143a6406f80ca013c1c0922901c6001c37481530119019e004945a80cb013c1c080e3000e1bbc36f80652452153c3748021014e4f2c033806f002a27e2037c3810ea21c641464067813a029c1bc8173022e1c6463a8c2d061e0a8c281814280cb48a41c0800b01c6001c37482bb01ae46e405e803901ce4d5ca4c82b10e120dfc123404f809e153c0328009000201cc162809f00ce0e4424380e3000e1ba403786ef08c901be027806e80e7038c0038065085e1244033854f0dd250fc037c0090b02147c0538c2880cb019c2a780e3000e1ba40048001004221dc2d480e10b76031401f80a70b4e174c2ea8487013e1134282943f2c1e1c14248812501ca0194262816f0b320cb44ba8bf280cf038c00380090002008400a85cf10ee00fc070404f8a9e038c003800f01ba013c02e800100120084a8e80a7160629fc072804d00020024010951d013e0294072804480bb038c003805d085e125202ed5ff00120104071800700421b7c0008553013e0294053854f0dd203442438065172a1134a9f943f036a235402e82a1238901060208bbe80cb038c00386ef014a029c91486e905760774204404f809e153c02c405d86fa0a2a02cc0dd01ca038c00386ef24521ba400495ff0a52019c07e81e105e6497c05c40558bda037491482d30166029c0518059015e050a027d229072201542a780e300d2013c053809f090e0174032922f1196050a02ec39124520154027809f014e01a4071805d005601962a780e3000e1ba400485250dbe1bbc2fe86031252104c0a5899f077d01761c8922900aa013c11f80a701c6001c1c892290a9e1ba40a2906480ab153c00080e308de1c641088f44809f01a407283912452153c07180070dd2013c02a809d00ba149436f86ef0bfa180c2bd806705920bca02ec0e3000e10bc91486e9035a040c9b6816302860d84155819b056e016e274821a80ab01a4027806f01ca03740268064809f153c07180070dd2002405985af0685003e3748021002a003c0ed84a70b9e0302026c10d0232086a022c28b04e202dc00487ff044227ac0c84041895e000201ec001004200f42488a40807f00840778079147900f6000802101a22354248803386aa538a004d229001100c606e80a3007e0ae42a64017806212ca004c28b0992079c3fa80e30012005c223850d01f21d94a7f8e550f2a07dc000802105020c9c37480ef0dbe275c0178aad0e1600fc1fe8670802f17b4004c0170012079c020841d007a037400a807d009e00cc0268044806703744af8032809f52d42c684d10b7216ac2e08338808b038c068825f184e41f41418bc08013010400b94b503ce161402781c103920024026802500fa571c06480d50312097c14180448083005c01e94ff009a16140e4804101920354018403d802e079c01e81392796027c24083330b8d013e00b884b0b0a13541f8404782321124265404183ce101c07c80f080630624265402f81e20bcc26581010109005e01780311496079c3fa80a72606013c286876529fe062406e807d0892010473c801705760134022c00101c6034412f89d70bad005e0108017012e086c02681148083079c01887f508f61d4c145403183ce1fd43b294ff0f2a00040108149018a126c27b80310ad2062c2a081ac806355a410f81370832070c262400983ce00840049303094e571a017c02103ce53fc077802f01ba163402687f503a203e42d2402f809a0afa016c32d01ed00ae794802b0bc23b6a015cf2903fa00f49eb8f35005a0f9c048804d1e6e00c4a4384811e6600bc01580a11e3100c69e3804d020e3cdc24080a71e6602f4017c4e9009100b601e85d31e5e013479b88330b96120423b8f331e5a1c7406d888d0fca1ab4440810700924aac3d084cc805701041a0802b009a0112015c04108aa00d496c400581520fb2001c00100422904001808711f9000e0008021091d0006001800501c648a40178001005600b406f8031002605b48124001851609c49148005005e038c0238fef00021bcc02a94ba808f09c405b827b2452001401780e30dd617b41e386f3208a13240238359068e471416b840a808f48a4017812b011604d404a4001800a038c771802101a2011c03a87ab0fce2f8481f82f900010156002802f01c6008417c86f304b500b6071802f00e600aa002c0550006174c01786eb078a04ac16180d1007a041c09a802d039a1204047841d23d60014842921900b6068403f402d805e1bac02a8107026a000c095828b04e202dc045805d0ea200b2045c02f01ba0d6c061807f805e039406e86eb02560a2c1ad83c10d9a01ee3c6808b02f5017601780e501ba1bac15d805b0d7e0d6c2de80c307710156017801f005e1bcc3758194809f008407a94f6806700e4196807f023500be00080e3030d0026010829d0c99001600180e30012) (ReplayFast.packedGroup 6 0x25a426c80010029005e4499343034200dc974827b245200d434480430286005a00ac3c10029010e78d804303463c9c79180452556138c030404580863c9c02d8f2280874f4478d403f82462ad4087868502d20e4c1dd802b09b200fc637402f8a0200ba00fc01f07924aac00e86df028a00e42f6818f030605dc18d842d09be07ea020c005051601043328605037a02d404d83590b35010600280d3001100060008158807f00041fb403d80020fba01bc00109dd00be017840c80670004207403180020c02014c0010549008e00093ce804300bc4e1401b8002246a00cc02f11c5005e0008760801b00bc101400b805e1712004c001016100160008294800707a4000c01b08ce00140f180030002008400580a3013a037400486b703d656dc24a80cf05fe057c014827323760092005d4ff0036119c00280030682000401080132452003400580232a39002e00d8467002e002c00c4017a9fe006c23380050006000401092290146004c04e852f051609c405b80ed00320d6c00b951c805f158c145401b8012006a014c00508220c1a00dc0030de60014053801b000a000c1a0800100420fc400992290aa61bac008401b8036029c002401b80061bcc00180052452004c00d8001004254741a080238dd64f1c008401b9122006600281e3013a000c00980a3018a0a2cadb875326da006c067828900620df42cc835b0b360ec410e4005800a000c09580e501ba0a2c034801906b61b3401183c101d201ea011c003003204d414580052452002409586eb0de602342279471015a1d4c0118481032d008e00080210ab207fc1624019800648a40028145002f0d0437586f3020e0042002c00900321b5c0028017004201b40048bb514fe2c0c5ed878b03022b3c5ca83b317590016000800900322decab480212a3a0314094806d00462ed453f8b030f1606bc0c08acf01ca0a2c5ea8b95175a5834002402380122f1400cc02100da00240018341003229fc58192f3051609c405b85bf021a01245da8237105a1f440bf854f01d2002453f8b03003204342df8b7b000648a404f812b0f1a06d4452950f070900660048bdb002f0024389839b00124b3c00b82450e2600840368003068205b43898bb516f60224962889c802f1c4c004800306824b3c5da8b030742227441687d1263605f45d6815102aa2f5438789b124050056098802a801f0d04008400d8de6000a004caaf00050016901807705460a62001d2290006038c003842f027e003400485bf000a17b40fb800d0012038c06e80a701ca001c374800f062e0c4c2cc803709be0da400180e3000e0efc36f86030b05003e00281f7001a002407280dd01c6497c0ad824709aa0c12002c00d0012027c05280dd01ca011400680e3000e000c1c880050dd20f5c0c480b8801300243118000801b00240008021002a547400b8557002a000401080092a3a005c28480e5001e003406e8055009a053a00bc003072202ea00ac0e5001e0374001841d000a038c05380a50032005400b834f03120aec0ba80631e45005e004801914fe038c06e80a701ca000c1c880070dd2008436f86ef0a4a00bc00b808105e6011c2768315005214dc142401981ba029c072804d01c6037405380e50006001c08c83910dd200642dc802e8033038c007800d01ba029c0728003000e04641c886e9003209b200ac00d00060e4484c801480330024a20813b139e2c9a00ac00f00060e44882400d8012003400a802301ca03740268a92802b029c0718007000610bc0048001092a0b12006c00301c6001c374800900a61e6436f86030bfa54dc2c1800d01662dea006c96907d2503401c81fa8007003400180e3000e002401085d51fea01e401e400d80060084004800d05f256a401e400d800600840048001001a29040198040801b0064001800d0166005406680c501c6001c3778059012655a427b8ef50a95006600a80cd018a000c01080090aae56dc145803d07da08a400c8296801b00240018021002a00042a9816101c621dc26a81ef019a031400386df001a006605280e50131005600180e3000e008436f88770012000400a85530226058200ac00301c6001400a818907ad005607180070dd200840404003802a48a4010800f000a038c00480010006006412386f7007e290402080e129c6077c21f8cfb00e2245200cd5b70006008407180070a2a00240008a4103d6538c053954911fd000e00a8021001e038c00386e90012000401f80e1090607aca718019287e06ac2bb92b30005006607180070dde1ba400788a524521b7c00282470a2e15e400c812e807f010c0718007004221dc01f85d3002a1b7c00291032b6e145a021c0e3000e008443b803f002a1bbc24a81252b6e091c1b785c3077e0db432283aa802b00840048001002a010c02784950905013e027801500420024000805d0b76029c1a6405d809e010c010800900020e7c24a94e2809f010c00a8021001e038c0048001005643ac87a842100b9010e00a802105f2013c02190e880bb33ec610862f19f9013e002910280870084071800700f2175409280090002013c053804303d5013e07180070dd20024098856f195d010e06285b6802b008407180070dde1b7c00786e9001200042da89470e061c1400a82f90bd643a4a2d817103c617d40b583e108c6057a00ac0e3000e)) (q (ReplayFast.packedGroup 4 0x24003805702221e5cb2691f1248607440db802302ea002c01388b28013001c00086eb02220a2c332800f0f2e593492181d1006600240638565091201aa007c665000247ac001800f002700042f6868b0042017a007c0010dd606cc00740038026000c018400f800248a43758341026a06645c595ff0021001e00080070082003c3cb964d248615940e88015a80a0004375868500661224458400f800e015c00780150051003e003800f0002044434280b50775003e00092290dd6001c08382fb001d005614581c70ea500364da800b0e3e090c2128f46801700ac2129134800f000401080010dc217e42ff8793000e015c088868507a2002c1ad800d0b22005c00a8039002621240174017891a47da00ac05700021bac91495cf007a0cac25d400d801a1bac914896b10c20cfc0e081b903920094016849d038a00f2005c0010dc2001c1e886850f261bac9148111020e005400586a50a86004cac5806a802b000400382730dd6041c1ac805724521a2413581270035001e00086e10f2e47c40dd8685004207d2000c1110d12005400386050bfe17e4374801f0dbe1a1423680192452003401d8447002e041c18b831312d618743f6809b2982000200bc0190c0a00fa00ac0070a4e57fc293801d002e000608892290046051437488b30ad6) (q (ReplayFast.packedGroup 2 0x4003800300820a2c00580090f2e593492185650029002e02880008013000c0038009038e2032004c28b0002000c00380570dd648a41a080830052037c02580108007001c004800326c60592001c0090002001c8f580570dd648a408886890cca003c001801303660664aff800b297626d40068594801f) (ReplayFast.packedGroup 0 0xa29f430280010de6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32637 : (runProg 6 (evenMask 217) (s32637,get4 s32637 0) p32637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h34 h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h116 h124
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32637 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,Z7197,(R u1 Z4 1)⟩,⟨Z877,Z4726,Z877,Z877⟩,⟨Z1788,(R Z5351 u86 86),Z1788,Z1788⟩,⟨(R u116 Z2685 116),(R Z6410 u34 34),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3763,(R Z7360 u34 34),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z4934 u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u70 Z1968 70),(R Z5583 u48 48),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u116 Z2886 116),Z6608,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4125 u86 86),(R Z7647 u34 34),(R u65 Z447 65)⟩,⟨Z1329,(R Z5068 u84 84),Z1329,Z1329⟩,⟨Z2224,Z5791,Z2224,Z2224⟩,⟨(R u127 Z3152 127),(R Z6783 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z697 u6 6),Z4350,(R Z7764 u34 34),(R Z697 u6 6)⟩,⟨Z1500,(R (R Z5211 u84 84) u96 96),Z1500,Z1500⟩,⟨(R Z2400 u106 106),(R Z6130 u34 34),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3260 127),Z7057,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3602,(R Z7238 u34 34),(R u65 Z29 65)⟩,⟨Z935,(R Z4770 u84 84),Z935,Z935⟩,⟨Z1825,(R (R Z5378 u48 48) u86 86),Z1825,Z1825⟩,⟨(R u113 Z2745 113),Z6476,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u70 Z282 70),Z3861,Z7432,(R u70 Z282 70)⟩,⟨Z1260,(R Z4970 u76 76),Z1260,Z1260⟩,⟨Z2031,(R Z5668 u48 48),Z2031,Z2031⟩,⟨(R u113 Z2952 113),(R Z6651 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4191 u84 84) u86 86),Z7677,(R Z510 u106 106)⟩,⟨Z1356,(R Z5087 u86 86),Z1356,Z1356⟩,⟨Z2273,Z5831,Z2273,Z2273⟩,⟨Z3196,Z6824,Z3196,Z3196⟩⟩,⟨⟨(R u70 Z717 70),(R Z4470 u96 96),(R Z7832 u104 104),(R u70 Z717 70)⟩,⟨Z1516,(R Z5238 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2510 49),Z6167,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7108 u34 34),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,Z7260,(R u65 Z70 65)⟩,⟨(R (R Z992 u24 24) u52 52),Z4863,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1873,(R Z5411 u86 86),Z1873,Z1873⟩,⟨Z2791,(R Z6536 u34 34),Z2791,Z2791⟩⟩,⟨⟨(R u79 Z331 79),(R Z3976 u76 76),(R Z7472 u104 104),(R u79 Z331 79)⟩,⟨Z1291,(R (R Z5009 u76 76) u96 96),Z1291,Z1291⟩,⟨(R u42 Z2084 42),(R Z5717 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3016 u106 106),Z6700,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z582,(R Z4234 u84 84),Z7706,Z582⟩,⟨Z1394,Z5151,Z1394,Z1394⟩,⟨Z2340,Z5959,Z2340,Z2340⟩,⟨Z3220,(R Z6843 u34 34),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z747 79),(R Z4536 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5274 u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2538 113),Z6216,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R Z7133 u34 34),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3699,(R Z7333 u34 34),Z141⟩,⟨Z1075,(R Z4898 u48 48),Z1075,Z1075⟩,⟨Z1920,(R Z5528 u48 48),Z1920,Z1920⟩,⟨(R u127 Z2837 127),(R Z6562 u34 34),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4070 u76 76),Z7622,(R u70 Z390 70)⟩,⟨Z1307,(R Z5031 u76 76),Z1307,Z1307⟩,⟨(R u42 Z2146 42),Z5755,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6756,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4276 u86 86),(R Z7740 u34 34),(R u79 Z647 79)⟩,⟨Z1464,(R Z5183 u48 48),Z1464,Z1464⟩,⟨(R u42 Z2367 42),(R Z6004 u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3239 63),Z6872,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4618,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2577 113),Z6278,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3493,Z7172,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R Z7220 u104 104),(R u1 Z12 1)⟩,⟨Z888,(R Z4742 u76 76),Z888,Z888⟩,⟨Z1798,(R Z5360 u86 86),Z1798,Z1798⟩,⟨Z2700,Z6432,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z211 1),Z3810,Z7375,(R u1 Z211 1)⟩,⟨(R u88 Z1218 88),(R (R Z4940 u76 76) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1977,(R (R Z5604 u48 48) u96 96),Z1977,Z1977⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6616,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨Z459,Z4138,Z7655,Z459⟩,⟨Z1333,(R Z5073 u86 86),Z1333,Z1333⟩,⟨Z2235,(R Z5803 u48 48),Z2235,Z2235⟩,⟨(R u127 Z3163 127),Z6788,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u70 Z705 70),Z4370,(R Z7776 u104 104),(R u70 Z705 70)⟩,⟨Z1504,(R (R Z5224 u84 84) u96 96),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6136,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),Z7067,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,Z7244,(R u65 Z34 65)⟩,⟨Z960,(R Z4785 u86 86),Z960,Z960⟩,⟨Z1846,(R (R Z5386 u48 48) u86 86),Z1846,Z1846⟩,⟨Z2762,Z6492,Z2762,Z2762⟩⟩,⟨⟨(R u70 Z291 70),Z3874,(R Z7437 u104 104),(R u70 Z291 70)⟩,⟨Z1267,(R Z4978 u76 76),Z1267,Z1267⟩,⟨Z2037,(R Z5683 u48 48),Z2037,Z2037⟩,⟨(R u113 Z2958 113),Z6659,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4200 u84 84),Z7683,(R u15 Z519 15)⟩,⟨Z1369,Z5114,Z1369,Z1369⟩,⟨(R (R Z2290 u76 76) u106 106),Z5854,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3200,(R Z6829 u34 34),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z730 15),Z4494,Z7845,(R u15 Z730 15)⟩,⟨Z1520,(R (R Z5247 u84 84) u96 96),Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z6184,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,Z7117,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R Z7277 u104 104),(R u1 Z92 1)⟩,⟨Z1027,Z4870,Z1027,Z1027⟩,⟨Z1896,Z5418,Z1896,Z1896⟩,⟨(R Z2801 u86 86),(R (R Z6541 u34 34) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4006 u96 96),Z7573,(R u79 Z341 79)⟩,⟨Z1295,(R Z5015 u76 76),Z1295,Z1295⟩,⟨Z2125,(R Z5724 u96 96),Z2125,Z2125⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6736,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z586,(R Z4242 u84 84),(R Z7716 u104 104),Z586⟩,⟨Z1399,Z5157,Z1399,Z1399⟩,⟨Z2344,Z5966,Z2344,Z2344⟩,⟨Z3224,(R Z6849 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z751 79),(R Z4544 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5284 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6234,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7144,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z156,Z3710,Z7341,Z156⟩,⟨Z1094,(R Z4911 u76 76),Z1094,Z1094⟩,⟨Z1926,(R Z5536 u96 96),Z1926,Z1926⟩,⟨(R u127 Z2847 127),(R Z6567 u34 34),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,(R Z4084 u76 76),(R Z7633 u34 34),Z406⟩,⟨Z1315,(R (R Z5043 u48 48) u76 76),Z1315,Z1315⟩,⟨(R u42 Z2155 42),Z5762,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u124 (R u116 Z3111 116) 124),Z6760,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4290 u86 86),(R (R Z7748 u34 34) u104 104),(R u79 Z658 79)⟩,⟨Z1479,(R (R Z5194 u84 84) u86 86),Z1479,Z1479⟩,⟨Z2378,Z6015,Z2378,Z2378⟩,⟨(R u127 Z3248 127),Z6883,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4646,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5329 u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6292,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3500,Z7177,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7229,(R u65 Z21 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4750 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1809,(R (R Z5365 u86 86) u96 96),Z1809,Z1809⟩,⟨(R u113 Z2727 113),Z6452,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3826,Z7390,(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4946 u76 76) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2016,(R Z5639 u48 48),Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R Z6632 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u42 Z478 42),Z4154,Z7662,(R u42 Z478 42)⟩,⟨Z1337,(R (R Z5077 u86 86) u96 96),Z1337,Z1337⟩,⟨Z2240,Z5808,Z2240,Z2240⟩,⟨Z3175,(R Z6811 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z709,Z4412,(R Z7801 u104 104),Z709⟩,⟨Z1508,(R Z5229 u84 84),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6147,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),Z7078,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3620,(R Z7249 u34 34),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z965 u84 84),Z4813,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1853,(R Z5394 u86 86),Z1853,Z1853⟩,⟨Z2769,Z6500,Z2769,Z2769⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3880,(R Z7444 u34 34),(R (R u70 Z297 70) u86 86)⟩,⟨Z1282,(R (R Z4987 u48 48) u76 76),Z1282,Z1282⟩,⟨Z2046,(R Z5702 u48 48),Z2046,Z2046⟩,⟨(R Z2987 u60 60),Z6672,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4210 u84 84) u96 96),(R (R Z7690 u34 34) u104 104),(R u79 Z555 79)⟩,⟨Z1376,Z5137,Z1376,Z1376⟩,⟨Z2319,Z5861,Z2319,Z2319⟩,⟨Z3211,Z6834,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z737 15),(R Z4516 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1532,(R (R Z5258 u84 84) u96 96),Z1532,Z1532⟩,⟨(R u113 Z2530 113),Z6191,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z7121 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,Z7295,(R u65 Z117 65)⟩,⟨Z1046,Z4878,Z1046,Z1046⟩,⟨Z1901,(R Z5469 u48 48),Z1901,Z1901⟩,⟨(R Z2805 u86 86),(R Z6547 u34 34),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z353,(R Z4034 u48 48),Z7587,Z353⟩,⟨Z1299,(R Z5020 u76 76),Z1299,Z1299⟩,⟨(R Z2133 u106 106),(R Z5729 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),Z6743,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,(R Z4258 u86 86),Z7725,Z618⟩,⟨Z1406,Z5164,Z1406,Z1406⟩,⟨(R u42 Z2353 42),Z5982,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3228,(R Z6856 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z755 79),Z4560,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5299 u48 48) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6250,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3456,(R Z7157 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z161,Z3729,(R Z7346 u104 104),Z161⟩,⟨Z1129,(R (R (R Z4921 u76 76) u84 84) u86 86),Z1129,Z1129⟩,⟨(R (R Z1950 u6 6) u34 34),Z5550,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨Z2855,Z6583,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z420 1),(R Z4098 u76 76),Z7638,(R u1 Z420 1)⟩,⟨Z1320,(R Z5048 u76 76),Z1320,Z1320⟩,⟨Z2209,Z5774,Z2209,Z2209⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z6769 u34 34),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨Z671,(R Z4302 u86 86),(R (R Z7753 u34 34) u104 104),Z671⟩,⟨Z1490,(R (R Z5198 u84 84) u86 86),Z1490,Z1490⟩,⟨Z2388,Z6104,Z2388,Z2388⟩,⟨(R u127 Z3252 127),Z7042,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4684,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1760 u106 106),(R Z5334 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2633 113),Z6314,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3510,Z7183,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7233,(R u65 Z25 65)⟩,⟨Z922,Z4762,Z922,Z922⟩,⟨Z1815,(R (R Z5370 u86 86) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2738 113),Z6460,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3831,(R Z7424 u34 34),(R u65 Z238 65)⟩,⟨Z1236,(R (R Z4962 u48 48) u76 76),Z1236,Z1236⟩,⟨(R Z2025 u104 104),(R Z5657 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6640 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4174 u48 48),(R Z7671 u104 104),(R Z506 u76 76)⟩,⟨Z1341,(R Z5082 u86 86),Z1341,Z1341⟩,⟨(R u42 Z2246 42),(R Z5824 u48 48),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3191,Z6818,Z3191,Z3191⟩⟩,⟨⟨Z713,Z4450,(R Z7825 u104 104),Z713⟩,⟨Z1512,(R Z5234 u84 84),Z1512,Z1512⟩,⟨(R Z2502 u104 104),Z6155,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3317,(R Z7097 u34 34),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3647,(R Z7253 u34 34),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,(R Z4845 u48 48),Z972,Z972⟩,⟨(R u116 Z1860 116),(R Z5405 u86 86),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2778,Z6520,Z2778,Z2778⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R Z7452 u34 34),(R u15 Z308 15)⟩,⟨Z1287,(R (R Z5002 u76 76) u96 96),Z1287,Z1287⟩,⟨Z2053,(R Z5711 u96 96),Z2053,Z2053⟩,⟨(R u124 Z3002 124),Z6687,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z573,(R Z4218 u84 84),(R Z7696 u34 34),Z573⟩,⟨Z1389,(R Z5145 u96 96),Z1389,Z1389⟩,⟨Z2329,Z5883,Z2329,Z2329⟩,⟨Z3216,(R Z6839 u34 34),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z743 79),(R Z4524 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5267 u84 84) u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6196 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R Z7128 u34 34),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3692,Z7305,(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),Z4893,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1912,Z5509,Z1912,Z1912⟩,⟨(R u63 Z2814 63),(R Z6552 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4056 u76 76) u84 84),Z7604,(R Z378 u24 24)⟩,⟨Z1303,(R (R Z5025 u48 48) u76 76),Z1303,Z1303⟩,⟨(R u42 Z2139 42),(R (R Z5743 u48 48) u96 96),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6752,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4270 u86 86) u96 96),(R (R Z7734 u34 34) u104 104),(R u15 Z634 15)⟩,⟨(R u124 Z1424 124),Z5169,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2357,(R Z5991 u34 34),Z2357,Z2357⟩,⟨(R u63 Z3234 63),(R Z6864 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4590,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1630 u24 24),(R (R Z5307 u48 48) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2573 113),Z6262,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,Z7165,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3739,(R Z7354 u34 34),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),(R (R Z4927 u76 76) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1958,Z5572,Z1958,Z1958⟩,⟨(R (R Z2882 u24 24) u52 52),Z6599,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4108 u48 48) u76 76),(R Z7643 u34 34),(R u65 Z437 65)⟩,⟨Z1325,(R Z5059 u84 84),Z1325,Z1325⟩,⟨Z2217,Z5780,Z2217,Z2217⟩,⟨(R u63 Z3127 63),Z6775,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4326 u96 96),(R Z7758 u34 34),(R Z693 u6 6)⟩,⟨Z1495,(R (R Z5203 u84 84) u86 86),Z1495,Z1495⟩,⟨(R Z2395 u106 106),Z6120,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3256 127),Z7049,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4706,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R Z5340 u86 86),Z1765,Z1765⟩,⟨(R u124 (R u116 Z2678 116) 124),Z6331,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3525,Z7190,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,Z7215,(R u1 Z5 1)⟩,⟨Z885,(R (R Z4734 u76 76) u84 84),Z885,Z885⟩,⟨Z1789,(R (R Z5352 u86 86) u96 96),Z1789,Z1789⟩,⟨(R u124 (R u116 Z2687 116) 124),(R Z6411 u34 34),(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3765,(R Z7361 u34 34),(R (R Z193 u76 76) u84 84)⟩,⟨Z1171,(R (R Z4936 u76 76) u84 84),Z1171,Z1171⟩,⟨(R u70 Z1969 70),(R Z5594 u48 48),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u88 Z2889 88),Z6611,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4126 u86 86),(R Z7648 u34 34),(R u65 Z449 65)⟩,⟨Z1330,(R (R Z5069 u48 48) u84 84),Z1330,Z1330⟩,⟨Z2229,(R Z5792 u48 48),Z2229,Z2229⟩,⟨(R u127 Z3153 127),Z6784,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4354 u48 48),(R Z7765 u34 34),(R u70 Z702 70)⟩,⟨Z1501,(R Z5212 u84 84),Z1501,Z1501⟩,⟨Z2401,(R Z6131 u34 34),Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R Z7058 u34 34),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7240,(R u65 Z30 65)⟩,⟨Z938,(R Z4771 u84 84),Z938,Z938⟩,⟨Z1827,(R Z5379 u86 86),Z1827,Z1827⟩,⟨Z2750,Z6479,Z2750,Z2750⟩⟩,⟨⟨(R u70 Z284 70),Z3866,(R Z7434 u34 34),(R u70 Z284 70)⟩,⟨Z1262,(R Z4973 u76 76),Z1262,Z1262⟩,⟨Z2033,Z5669,Z2033,Z2033⟩,⟨(R u113 Z2953 113),(R Z6652 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4192 u84 84) u86 86),Z7678,(R (R Z511 u76 76) u106 106)⟩,⟨Z1362,Z5103,Z1362,Z1362⟩,⟨(R u124 Z2274 124),(R Z5832 u48 48),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3197,Z6825,Z3197,Z3197⟩⟩,⟨⟨Z720,(R Z4472 u96 96),Z7833,Z720⟩,⟨Z1517,(R (R Z5243 u48 48) u84 84),Z1517,Z1517⟩,⟨(R u49 Z2515 49),Z6168,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R Z7111 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,Z7267,(R u65 Z71 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4864 u48 48),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1892,(R (R Z5412 u48 48) u86 86),Z1892,Z1892⟩,⟨Z2793,(R Z6538 u34 34),Z2793,Z2793⟩⟩,⟨⟨(R u79 Z334 79),Z3978,Z7481,(R u79 Z334 79)⟩,⟨Z1292,(R (R Z5011 u76 76) u96 96),Z1292,Z1292⟩,⟨Z2109,(R Z5719 u96 96),Z2109,Z2109⟩,⟨(R u63 Z3035 63),Z6711,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z583,(R Z4236 u84 84),Z7710,Z583⟩,⟨Z1395,(R Z5153 u48 48),Z1395,Z1395⟩,⟨Z2341,Z5960,Z2341,Z2341⟩,⟨Z3221,(R Z6844 u34 34),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4538 u48 48) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1553,(R Z5277 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2539 113),Z6220,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3436,(R Z7135 u34 34),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z146,Z3701,(R Z7336 u104 104),Z146⟩,⟨Z1081,(R Z4900 u48 48),Z1081,Z1081⟩,⟨Z1922,Z5531,Z1922,Z1922⟩,⟨(R u127 Z2840 127),(R Z6563 u34 34),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4074 u76 76),Z7626,(R u88 (R u70 Z391 70) 88)⟩,⟨Z1308,(R (R Z5032 u48 48) u76 76),Z1308,Z1308⟩,⟨(R u42 Z2148 42),Z5756,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z6757 u104 104),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4278 u86 86),(R (R Z7741 u34 34) u104 104),(R u79 Z648 79)⟩,⟨Z1470,(R Z5187 u48 48),Z1470,Z1470⟩,⟨(R Z2372 u48 48),Z6008,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3241 63),Z6874,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4626,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5323 u48 48) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,Z6280,Z2594,Z2594⟩,⟨Z3495,Z7173,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,Z7226,(R u1 Z18 1)⟩,⟨Z889,(R Z4745 u76 76),Z889,Z889⟩,⟨Z1799,(R Z5362 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2706 49),Z6436,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3813,(R Z7378 u104 104),(R u1 Z213 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R Z4941 u76 76) u86 86) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1978,(R Z5605 u96 96),Z1978,Z1978⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6624,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z471,Z4142,Z7658,Z471⟩,⟨Z1334,(R Z5074 u86 86),Z1334,Z1334⟩,⟨Z2236,Z5804,Z2236,Z2236⟩,⟨(R u127 Z3164 127),Z6789,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u70 Z706 70),Z4374,(R Z7780 u104 104),(R u70 Z706 70)⟩,⟨Z1505,(R Z5225 u84 84),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6140,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z7070,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,Z7246,(R u1 Z37 1)⟩,⟨Z961,(R Z4789 u86 86),Z961,Z961⟩,⟨(R u116 Z1847 116),(R Z5387 u86 86),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2766,(R Z6494 u34 34),Z2766,Z2766⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3875,Z7439,(R (R u70 Z294 70) u86 86)⟩,⟨Z1268,(R (R Z4980 u76 76) u96 96),Z1268,Z1268⟩,⟨Z2040,Z5693,Z2040,Z2040⟩,⟨Z2961,Z6660,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),(R Z4204 u84 84),Z7684,(R u15 Z531 15)⟩,⟨Z1370,(R Z5127 u96 96),Z1370,Z1370⟩,⟨Z2300,Z5856,Z2300,Z2300⟩,⟨Z3201,Z6830,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z731 15),(R Z4498 u48 48),Z7848,(R u15 Z731 15)⟩,⟨Z1521,(R Z5248 u84 84),Z1521,Z1521⟩,⟨(R u113 Z2527 113),Z6186,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z7118 u34 34),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,Z7283,(R u1 Z104 1)⟩,⟨Z1037,Z4871,Z1037,Z1037⟩,⟨Z1897,Z5419,Z1897,Z1897⟩,⟨(R Z2802 u86 86),(R (R Z6543 u34 34) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4008 u96 96),Z7577,(R u79 Z343 79)⟩,⟨Z1296,(R Z5016 u76 76),Z1296,Z1296⟩,⟨Z2128,(R Z5726 u96 96),Z2128,Z2128⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6737,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z587,(R Z4250 u84 84),(R Z7717 u104 104),Z587⟩,⟨Z1400,Z5159,Z1400,Z1400⟩,⟨Z2345,Z5967,Z2345,Z2345⟩,⟨Z3225,Z6850,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z752 79),(R Z4550 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5288 u48 48) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),Z6242,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,Z7146,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3716,Z7342,Z158⟩,⟨(R Z1098 u24 24),(R Z4912 u76 76),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1927,(R (R Z5538 u48 48) u96 96),Z1927,Z1927⟩,⟨(R u127 Z2849 127),(R Z6568 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4086 u76 76),Z7634,(R u1 Z411 1)⟩,⟨Z1316,(R Z5044 u76 76),Z1316,Z1316⟩,⟨(R u42 (R Z2157 u34 34) 42),Z5763,(R u42 (R Z2157 u34 34) 42),(R u42 (R Z2157 u34 34) 42)⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6762,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4292 u86 86),(R (R Z7749 u34 34) u104 104),(R u79 Z659 79)⟩,⟨Z1480,(R (R Z5195 u84 84) u86 86),Z1480,Z1480⟩,⟨Z2382,Z6016,Z2382,Z2382⟩,⟨(R u127 Z3249 127),Z7037,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z811,Z4676,Z811,Z811⟩,⟨Z1750,(R Z5330 u86 86),Z1750,Z1750⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6310 u34 34),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3505,(R Z7178 u34 34),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z7230,(R u65 Z22 65)⟩,⟨(R Z914 u84 84),(R Z4752 u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1812,(R (R Z5367 u86 86) u96 96),Z1812,Z1812⟩,⟨(R u113 Z2731 113),(R Z6454 u34 34),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3827,Z7412,(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R (R Z4948 u48 48) u76 76) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2019,(R Z5643 u48 48),Z2019,Z2019⟩,⟨(R u49 Z2927 49),(R Z6635 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z480,Z4158,Z7665,Z480⟩,⟨Z1338,(R Z5078 u86 86),Z1338,Z1338⟩,⟨Z2241,(R Z5811 u48 48),Z2241,Z2241⟩,⟨Z3177,Z6813,Z3177,Z3177⟩⟩,⟨⟨Z710,Z4422,Z7810,Z710⟩,⟨Z1509,(R Z5230 u84 84),Z1509,Z1509⟩,⟨Z2492,Z6148,Z2492,Z2492⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7081,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R (R Z7250 u34 34) u104 104),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R Z4815 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1854 116),(R Z5396 u86 86),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2773,(R Z6508 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3881,(R (R Z7446 u34 34) u104 104),(R (R u70 Z298 70) u86 86)⟩,⟨Z1283,(R Z4988 u76 76),Z1283,Z1283⟩,⟨Z2049,(R Z5704 u48 48),Z2049,Z2049⟩,⟨(R u124 Z2992 124),Z6675,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4212 u84 84) u96 96),(R Z7691 u34 34),(R u79 Z556 79)⟩,⟨Z1381,(R Z5138 u96 96),Z1381,Z1381⟩,⟨Z2326,(R Z5863 u48 48),Z2326,Z2326⟩,⟨Z3212,Z6835,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z739 15),(R Z4518 u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1533,(R (R Z5259 u84 84) u96 96),Z1533,Z1533⟩,⟨(R u113 Z2531 113),Z6192,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,Z7123,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,Z7296,(R u65 Z118 65)⟩,⟨Z1048,(R Z4879 u48 48),Z1048,Z1048⟩,⟨Z1905,(R Z5484 u48 48),Z1905,Z1905⟩,⟨Z2806,(R Z6548 u34 34),Z2806,Z2806⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4040,(R (R Z7590 u34 34) u104 104),(R (R Z374 u6 6) u24 24)⟩,⟨Z1300,(R Z5021 u76 76),Z1300,Z1300⟩,⟨(R Z2134 u106 106),(R Z5738 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),Z6746,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4262 u86 86),Z7726,(R u15 Z621 15)⟩,⟨Z1408,Z5166,Z1408,Z1408⟩,⟨(R u42 Z2354 42),Z5984,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3229,Z6858,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z757 79),Z4568,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1627 u24 24),(R Z5300 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6254 u34 34),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3458,Z7158,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z162,Z3733,Z7348,Z162⟩,⟨Z1141,(R (R Z4923 u76 76) u84 84),Z1141,Z1141⟩,⟨Z1955,(R Z5555 u48 48),Z1955,Z1955⟩,⟨Z2859,Z6584,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z423 1),(R Z4100 u76 76),Z7639,(R u1 Z423 1)⟩,⟨Z1321,(R (R Z5051 u48 48) u76 76),Z1321,Z1321⟩,⟨Z2211,(R Z5775 u48 48),Z2211,Z2211⟩,⟨(R u124 (R u116 Z3117 116) 124),Z6770,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨Z683,(R Z4310 u86 86),(R Z7754 u34 34),Z683⟩,⟨Z1491,(R (R Z5199 u84 84) u86 86),Z1491,Z1491⟩,⟨Z2389,Z6106,Z2389,Z2389⟩,⟨(R u127 Z3253 127),(R Z7043 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4692,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1761,(R (R Z5336 u48 48) u86 86),Z1761,Z1761⟩,⟨(R u113 Z2634 113),Z6318,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7184,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,Z7234,(R u65 Z26 65)⟩,⟨Z924,Z4763,Z924,Z924⟩,⟨Z1817,(R (R Z5372 u86 86) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R Z6466 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,(R Z7427 u104 104),(R u65 Z239 65)⟩,⟨Z1256,(R Z4966 u76 76),Z1256,Z1256⟩,⟨(R Z2027 u104 104),(R (R Z5659 u48 48) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6646 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4178,(R Z7672 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1343,(R Z5083 u86 86),Z1343,Z1343⟩,⟨Z2251,Z5825,Z2251,Z2251⟩,⟨Z3192,(R Z6819 u34 34),Z3192,Z3192⟩⟩,⟨⟨(R u70 Z714 70),(R Z4454 u48 48),(R Z7826 u104 104),(R u70 Z714 70)⟩,⟨Z1513,(R Z5235 u84 84),Z1513,Z1513⟩,⟨Z2503,Z6156,Z2503,Z2503⟩,⟨Z3318,(R Z7100 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3649,(R Z7255 u34 34),(R u70 (R u65 Z67 65) 70)⟩,⟨Z973,(R Z4853 u96 96),Z973,Z973⟩,⟨(R u116 Z1864 116),(R Z5407 u86 86),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2781,Z6527,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z309 15),Z3923,Z7459,(R u15 Z309 15)⟩,⟨Z1288,(R (R Z5003 u76 76) u96 96),Z1288,Z1288⟩,⟨(R Z2054 u48 48),(R (R Z5713 u48 48) u96 96),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u124 Z3004 124),Z6688,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z579,(R Z4222 u84 84),(R Z7698 u104 104),Z579⟩,⟨Z1390,(R Z5147 u96 96),Z1390,Z1390⟩,⟨Z2330,Z5911,Z2330,Z2330⟩,⟨Z3217,(R Z6840 u34 34),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z744 79),(R Z4530 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5268 u84 84),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2535 113),Z6200,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,(R (R Z7130 u34 34) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3694,Z7306,(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),(R Z4894 u48 48),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1917,(R Z5510 u96 96),Z1917,Z1917⟩,⟨(R u63 Z2815 63),(R Z6554 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R (R Z4058 u76 76) u86 86),Z7611,(R (R Z379 u6 6) u24 24)⟩,⟨Z1304,(R Z5026 u76 76),Z1304,Z1304⟩,⟨(R u42 Z2140 42),(R Z5744 u96 96),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u124 Z3100 124),Z6753,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z643,(R (R Z4271 u86 86) u96 96),(R Z7735 u34 34),Z643⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5178,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2358,(R Z5992 u34 34),Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R Z6865 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4598,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1631 u24 24),(R (R Z5309 u48 48) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2574 113),(R Z6266 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3488,Z7166,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3741,(R (R Z7355 u34 34) u104 104),(R Z189 u76 76)⟩,⟨(R u88 Z1156 88),(R (R Z4928 u76 76) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u70 Z1959 70),(R Z5573 u48 48),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R Z2883 u24 24),Z6600,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4112 u76 76),(R Z7644 u34 34),(R u65 Z440 65)⟩,⟨Z1326,(R (R Z5062 u84 84) u96 96),Z1326,Z1326⟩,⟨Z2218,(R Z5783 u48 48),Z2218,Z2218⟩,⟨(R u63 Z3128 63),Z6777,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,(R Z4328 u96 96),(R Z7759 u34 34),Z694⟩,⟨Z1496,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1496,Z1496⟩,⟨(R Z2396 u106 106),Z6123,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3257 127),Z7052,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4710 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1770,(R (R Z5341 u86 86) u96 96),Z1770,Z1770⟩,⟨(R u116 Z2679 116),Z6336,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3527,Z7191,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,Z7216,(R u1 Z8 1)⟩,⟨Z886,(R (R Z4735 u76 76) u86 86),Z886,Z886⟩,⟨Z1796,(R Z5354 u86 86),Z1796,Z1796⟩,⟨(R u124 (R u116 Z2690 116) 124),(R Z6412 u34 34),(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩⟩,⟨⟨Z194,Z3773,(R Z7363 u104 104),Z194⟩,⟨Z1174,(R (R Z4938 u76 76) u86 86),Z1174,Z1174⟩,⟨(R u70 Z1970 70),(R Z5598 u96 96),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6612,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4127 u86 86),(R Z7650 u34 34),(R u65 Z450 65)⟩,⟨Z1331,(R Z5070 u84 84),Z1331,Z1331⟩,⟨Z2230,Z5795,Z2230,Z2230⟩,⟨(R u127 Z3154 127),Z6785,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z703,Z4358,(R Z7768 u34 34),Z703⟩,⟨Z1502,(R Z5222 u84 84),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6132 u34 34),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7061 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R Z7241 u104 104),(R u65 Z31 65)⟩,⟨Z940,(R Z4775 u84 84),Z940,Z940⟩,⟨Z1836,(R Z5381 u86 86),Z1836,Z1836⟩,⟨Z2753,Z6480,Z2753,Z2753⟩⟩,⟨⟨(R u70 Z286 70),Z3868,Z7435,(R u70 Z286 70)⟩,⟨Z1264,(R (R Z4975 u48 48) u76 76),Z1264,Z1264⟩,⟨Z2034,Z5671,Z2034,Z2034⟩,⟨(R u113 Z2955 113),Z6655,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,(R Z4194 u84 84),Z7680,Z512⟩,⟨Z1364,(R Z5104 u96 96),Z1364,Z1364⟩,⟨(R u124 Z2276 124),(R Z5834 u48 48),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3198,Z6827,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z726 15),Z4478,Z7836,(R u15 Z726 15)⟩,⟨Z1518,(R Z5244 u84 84),Z1518,Z1518⟩,⟨(R u49 Z2524 49),Z6170,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z7113,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R Z7273 u104 104),Z88⟩,⟨Z1023,Z4867,Z1023,Z1023⟩,⟨Z1893,(R (R Z5414 u48 48) u86 86),Z1893,Z1893⟩,⟨Z2796,(R Z6539 u34 34),Z2796,Z2796⟩⟩,⟨⟨(R u79 Z335 79),(R Z3984 u84 84),Z7567,(R u79 Z335 79)⟩,⟨Z1293,(R Z5012 u76 76),Z1293,Z1293⟩,⟨Z2121,(R (R Z5721 u48 48) u96 96),Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z6731,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z584,(R (R Z4238 u48 48) u84 84),(R Z7713 u104 104),Z584⟩,⟨Z1396,Z5154,Z1396,Z1396⟩,⟨Z2342,Z5962,Z2342,Z2342⟩,⟨Z3222,(R Z6846 u34 34),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4540 u48 48) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5281 u48 48) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),Z6231,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R Z7136 u34 34),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3703,Z7338,Z152⟩,⟨Z1083,(R (R Z4904 u76 76) u84 84),Z1083,Z1083⟩,⟨Z1923,(R Z5532 u96 96),Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R Z6564 u34 34),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z4078 u76 76) u96 96),Z7629,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1311,(R Z5033 u76 76),Z1311,Z1311⟩,⟨(R u42 Z2149 42),(R Z5757 u48 48),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u124 Z3109 124),Z6758,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4282 u86 86),(R Z7742 u34 34),(R u79 Z656 79)⟩,⟨Z1471,(R Z5189 u48 48),Z1471,Z1471⟩,⟨Z2376,Z6011,Z2376,Z2376⟩,⟨(R u63 Z3244 63),Z6876,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4634 u48 48),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5327 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6286,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,Z7175,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,Z7227,(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4746 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1800,(R (R Z5363 u86 86) u96 96),Z1800,Z1800⟩,⟨(R u49 Z2707 49),Z6446,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3817,(R Z7381 u104 104),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4942 u76 76) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2002,(R Z5607 u96 96),Z2002,Z2002⟩,⟨Z2912,Z6627,Z2912,Z2912⟩⟩,⟨⟨(R u42 Z472 42),(R Z4146 u96 96),Z7659,(R u42 Z472 42)⟩,⟨Z1335,(R Z5075 u86 86),Z1335,Z1335⟩,⟨Z2237,Z5806,Z2237,Z2237⟩,⟨(R u127 Z3165 127),Z6791,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z707,Z4384,Z7789,Z707⟩,⟨Z1506,(R Z5226 u84 84),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6143 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7071,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,Z7247,(R u1 Z38 1)⟩,⟨Z962,(R (R Z4795 u48 48) u86 86),Z962,Z962⟩,⟨Z1848,(R Z5389 u86 86),Z1848,Z1848⟩,⟨Z2767,(R Z6495 u34 34),Z2767,Z2767⟩⟩,⟨⟨(R u70 Z295 70),Z3878,Z7440,(R u70 Z295 70)⟩,⟨Z1273,(R Z4981 u76 76),Z1273,Z1273⟩,⟨Z2042,(R Z5694 u48 48),Z2042,Z2042⟩,⟨Z2965,Z6668,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),(R Z4206 u84 84),Z7687,(R u79 Z550 79)⟩,⟨Z1371,(R Z5134 u48 48),Z1371,Z1371⟩,⟨Z2316,(R Z5857 u48 48),Z2316,Z2316⟩,⟨Z3208,Z6831,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z732 15),Z4502,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1522,(R (R Z5254 u48 48) u84 84),Z1522,Z1522⟩,⟨(R u113 Z2528 113),Z6188,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,Z7119,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,Z7285,(R u65 Z115 65)⟩,⟨Z1038,(R Z4872 u48 48),Z1038,Z1038⟩,⟨Z1899,(R Z5439 u48 48),Z1899,Z1899⟩,⟨(R Z2803 u86 86),(R (R Z6544 u34 34) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u79 Z344 79),Z4012,(R Z7581 u104 104),(R u79 Z344 79)⟩,⟨Z1297,(R (R Z5017 u48 48) u76 76),Z1297,Z1297⟩,⟨(R Z2130 u106 106),(R Z5727 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6738 u34 34),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z588,(R Z4254 u86 86),Z7718,Z588⟩,⟨Z1402,(R Z5161 u48 48),Z1402,Z1402⟩,⟨Z2347,Z5968,Z2347,Z2347⟩,⟨Z3226,Z6851,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z753 79),(R Z4552 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5289 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),Z6246,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,Z7151,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z159,Z3718,(R Z7343 u34 34),Z159⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4915 u76 76),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z1932,(R Z5541 u96 96),Z1932,Z1932⟩,⟨(R u127 Z2850 127),(R Z6575 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4090 u76 76),Z7635,(R u1 Z414 1)⟩,⟨Z1317,(R Z5046 u76 76),Z1317,Z1317⟩,⟨(R u42 (R Z2158 u34 34) 42),(R Z5764 u48 48),(R u42 (R Z2158 u34 34) 42),(R u42 (R Z2158 u34 34) 42)⟩,⟨(R u124 Z3113 124),Z6764,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4294 u86 86),(R (R Z7750 u34 34) u104 104),(R u79 Z660 79)⟩,⟨Z1482,(R (R Z5196 u84 84) u86 86),Z1482,Z1482⟩,⟨Z2383,Z6022,Z2383,Z2383⟩,⟨(R u127 Z3250 127),Z7040,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4678 u48 48),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1751,(R Z5331 u86 86),Z1751,Z1751⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6311 u34 34),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3506,Z7179,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7231 u104 104),(R u65 Z23 65)⟩,⟨(R Z915 u86 86),Z4759,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1813,(R (R Z5368 u86 86) u96 96),Z1813,Z1813⟩,⟨(R u113 Z2732 113),(R Z6455 u34 34),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,Z7422,(R u65 Z232 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z4949 u76 76) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2022,(R Z5653 u96 96),Z2022,Z2022⟩,⟨(R u49 Z2930 49),(R Z6636 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z491,Z4168,(R Z7668 u104 104),Z491⟩,⟨Z1339,(R Z5079 u86 86),Z1339,Z1339⟩,⟨Z2242,(R Z5813 u48 48),Z2242,Z2242⟩,⟨Z3182,Z6816,Z3182,Z3182⟩⟩,⟨⟨(R u70 Z711 70),(R Z4426 u96 96),(R Z7818 u104 104),(R u70 Z711 70)⟩,⟨Z1510,(R (R Z5231 u48 48) u84 84),Z1510,Z1510⟩,⟨Z2493,Z6151,Z2493,Z2493⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7095,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R Z7251 u34 34),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),Z4816,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1858 116),(R Z5403 u86 86),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2775,Z6512,Z2775,Z2775⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3882,(R Z7448 u34 34),(R (R u70 Z299 70) u86 86)⟩,⟨Z1285,(R Z4996 u76 76),Z1285,Z1285⟩,⟨(R Z2051 u48 48),(R Z5708 u96 96),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u124 Z2995 124),Z6676,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4214 u84 84),(R Z7692 u34 34),(R u79 Z557 79)⟩,⟨Z1387,(R Z5139 u96 96),Z1387,Z1387⟩,⟨Z2327,(R Z5865 u48 48),Z2327,Z2327⟩,⟨Z3213,Z6837,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z741 15),(R Z4520 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1536,(R (R (R Z5264 u48 48) u84 84) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2532 113),(R Z6194 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,Z7126,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R Z7297 u34 34),(R u65 Z126 65)⟩,⟨Z1063,Z4889,Z1063,Z1063⟩,⟨Z1906,(R Z5495 u48 48),Z1906,Z1906⟩,⟨(R u63 Z2808 63),(R Z6550 u34 34),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z4046,(R Z7592 u34 34),(R (R Z376 u6 6) u24 24)⟩,⟨Z1301,(R Z5023 u76 76),Z1301,Z1301⟩,⟨Z2135,(R (R Z5739 u48 48) u96 96),Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6747,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4266 u86 86),Z7728,(R u15 Z622 15)⟩,⟨Z1411,Z5167,Z1411,Z1411⟩,⟨(R u42 Z2355 42),Z5986,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3232 63),Z6861,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z758,Z4570,Z758,Z758⟩,⟨(R Z1628 u24 24),(R (R Z5303 u48 48) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6255 u34 34),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3460,Z7159,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z164,Z3735,Z7351,Z164⟩,⟨Z1142,(R (R Z4924 u76 76) u84 84),Z1142,Z1142⟩,⟨Z1956,Z5558,Z1956,Z1956⟩,⟨Z2873,Z6587,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z426 1),(R Z4102 u76 76),Z7641,(R u1 Z426 1)⟩,⟨Z1323,(R (R Z5053 u48 48) u76 76),Z1323,Z1323⟩,⟨Z2212,Z5778,Z2212,Z2212⟩,⟨(R u124 Z3120 124),(R Z6772 u104 104),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨Z690,Z4314,(R Z7755 u34 34),Z690⟩,⟨Z1492,(R (R Z5200 u84 84) u86 86),Z1492,Z1492⟩,⟨Z2390,Z6108,Z2390,Z2390⟩,⟨(R u127 Z3254 127),(R Z7046 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4694 u48 48),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1762 u106 106),(R Z5337 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2635 113),(R Z6322 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,Z7186,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,Z7236,(R u65 Z27 65)⟩,⟨Z926,(R Z4764 u48 48),Z926,Z926⟩,⟨Z1818,(R Z5373 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2743 113),Z6472,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3847,Z7429,(R u70 Z275 70)⟩,⟨Z1257,(R (R Z4968 u76 76) u96 96),Z1257,Z1257⟩,⟨(R Z2028 u104 104),(R Z5660 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6647 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4186,Z7674,(R (R Z508 u76 76) u106 106)⟩,⟨Z1345,(R (R Z5084 u48 48) u86 86),Z1345,Z1345⟩,⟨(R u42 Z2257 42),Z5827,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3194,Z6820,Z3194,Z3194⟩⟩,⟨⟨(R u70 Z715 70),(R Z4456 u48 48),(R Z7828 u104 104),(R u70 Z715 70)⟩,⟨Z1514,(R (R Z5236 u84 84) u96 96),Z1514,Z1514⟩,⟨(R Z2504 u104 104),Z6163,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3319,Z7106,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3651,(R Z7256 u34 34),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,(R Z4854 u96 96),Z978,Z978⟩,⟨(R Z1866 u104 104),(R (R Z5408 u48 48) u86 86),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2782,Z6532,Z2782,Z2782⟩⟩,⟨⟨(R u15 Z320 15),Z3927,Z7466,(R u15 Z320 15)⟩,⟨Z1289,(R (R Z5006 u76 76) u96 96),Z1289,Z1289⟩,⟨(R Z2055 u48 48),(R Z5714 u96 96),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u124 Z3006 124),Z6696,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z580,(R Z4224 u84 84),Z7700,Z580⟩,⟨Z1392,Z5148,Z1392,Z1392⟩,⟨Z2338,(R Z5915 u34 34),Z2338,Z2338⟩,⟨Z3218,(R (R Z6841 u34 34) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z745 79),(R Z4532 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1549 u96 96),(R Z5269 u84 84),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2536 113),(R Z6208 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,(R Z7131 u34 34),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3696,Z7331,(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),Z4895,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1918,Z5515,Z1918,Z1918⟩,⟨(R u63 Z2826 63),(R Z6555 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z4060 u76 76) u86 86),(R Z7613 u104 104),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1305,(R Z5028 u76 76),Z1305,Z1305⟩,⟨(R u42 Z2142 42),(R (R Z5747 u48 48) u96 96),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u124 Z3101 124),(R Z6754 u34 34),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4272 u86 86) u96 96),(R Z7736 u34 34),(R u79 Z645 79)⟩,⟨Z1447,(R Z5179 u48 48),Z1447,Z1447⟩,⟨(R u42 Z2365 42),Z5995,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3237 63),(R Z6867 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4606 u48 48),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5311 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6270,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z7168,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3746,(R Z7356 u34 34),(R Z190 u84 84)⟩,⟨(R u88 Z1159 88),(R (R Z4931 u76 76) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u70 Z1960 70),(R Z5577 u48 48),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6603 u104 104),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4118 u76 76),(R (R Z7645 u34 34) u104 104),(R u65 Z441 65)⟩,⟨Z1327,(R Z5063 u84 84),Z1327,Z1327⟩,⟨Z2219,(R Z5785 u48 48),Z2219,Z2219⟩,⟨(R u63 Z3140 63),Z6781,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z695 u6 6),Z4332,(R Z7761 u34 34),(R Z695 u6 6)⟩,⟨Z1497,(R (R Z5205 u84 84) u86 86),Z1497,Z1497⟩,⟨(R Z2397 u106 106),Z6124,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3258 127),Z7053,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z864,(R Z4712 u48 48),Z864,Z864⟩,⟨Z1786,(R (R Z5348 u48 48) u86 86),Z1786,Z1786⟩,⟨(R u124 (R u116 Z2681 116) 124),Z6404,(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,⟨Z3528,(R Z7192 u34 34),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3543,(R Z7217 u34 34),(R u1 Z9 1)⟩,⟨Z887,(R Z4737 u76 76),Z887,Z887⟩,⟨Z1797,(R (R Z5359 u48 48) u86 86),Z1797,Z1797⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6431,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R u1 Z206 1),Z3774,Z7368,(R u1 Z206 1)⟩,⟨Z1181,(R (R Z4939 u76 76) u86 86),Z1181,Z1181⟩,⟨(R Z1971 u104 104),(R Z5599 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u116 Z2896 116),Z6615,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4130,(R Z7651 u34 34),(R u65 Z452 65)⟩,⟨Z1332,(R Z5072 u84 84),Z1332,Z1332⟩,⟨Z2231,Z5802,Z2231,Z2231⟩,⟨(R u127 Z3162 127),(R Z6786 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,Z4366,Z7770,Z704⟩,⟨Z1503,(R Z5223 u84 84),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6135,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),Z7066,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7243,(R u65 Z32 65)⟩,⟨Z941,(R (R Z4780 u48 48) u84 84),Z941,Z941⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z5382 u86 86),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨Z2757,Z6491,Z2757,Z2757⟩⟩,⟨⟨(R u70 Z288 70),Z3873,Z7436,(R u70 Z288 70)⟩,⟨Z1265,(R Z4976 u76 76),Z1265,Z1265⟩,⟨Z2036,Z5679,Z2036,Z2036⟩,⟨(R u113 Z2956 113),Z6656,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4196 u84 84),Z7681,(R u15 Z518 15)⟩,⟨Z1366,(R Z5111 u48 48),Z1366,Z1366⟩,⟨(R u124 Z2285 124),(R Z5853 u48 48),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3199,Z6828,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z728 15),Z4482,Z7839,(R u15 Z728 15)⟩,⟨Z1519,(R Z5246 u84 84),Z1519,Z1519⟩,⟨(R u113 Z2525 113),Z6172,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,Z7116,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R Z7276 u104 104),(R u1 Z91 1)⟩,⟨Z1025,Z4868,Z1025,Z1025⟩,⟨Z1894,(R Z5416 u86 86),Z1894,Z1894⟩,⟨Z2800,(R Z6540 u34 34),Z2800,Z2800⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R Z7568 u34 34),(R u79 Z340 79)⟩,⟨Z1294,(R Z5013 u76 76),Z1294,Z1294⟩,⟨Z2122,(R Z5722 u96 96),Z2122,Z2122⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6733,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z585,(R (R Z4240 u48 48) u84 84),(R Z7714 u104 104),Z585⟩,⟨Z1397,Z5156,Z1397,Z1397⟩,⟨Z2343,Z5964,Z2343,Z2343⟩,⟨Z3223,(R Z6847 u34 34),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z750 79),(R Z4542 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5282 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6232,Z2541,Z2541⟩,⟨Z3446,Z7139,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z155,Z3706,Z7339,Z155⟩,⟨Z1085,(R (R Z4905 u76 76) u86 86),Z1085,Z1085⟩,⟨Z1924,(R Z5533 u96 96),Z1924,Z1924⟩,⟨(R u127 Z2846 127),(R Z6566 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4080 u76 76) u96 96),Z7632,(R u88 Z396 88)⟩,⟨Z1314,(R Z5042 u76 76),Z1314,Z1314⟩,⟨(R u42 Z2152 42),Z5758,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u124 Z3110 124),Z6759,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4284 u86 86),(R Z7743 u34 34),(R u79 Z657 79)⟩,⟨Z1478,(R (R Z5193 u84 84) u86 86),Z1478,Z1478⟩,⟨Z2377,Z6012,Z2377,Z2377⟩,⟨(R u63 Z3247 63),Z6877,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4636 u48 48),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5328 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6290,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3498,Z7176,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R Z7228 u34 34),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4747 u48 48) u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1808,(R (R Z5364 u86 86) u96 96),Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z6448,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3823,(R Z7382 u104 104),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4943 u76 76) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2015,Z5626,Z2015,Z2015⟩,⟨(R u49 Z2920 49),Z6628,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4148 u96 96),(R Z7660 u104 104),(R u42 Z475 42)⟩,⟨Z1336,(R Z5076 u86 86),Z1336,Z1336⟩,⟨Z2238,(R Z5807 u48 48),Z2238,Z2238⟩,⟨(R u127 Z3166 127),Z6792,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4406 u48 48),(R Z7798 u104 104),(R u70 Z708 70)⟩,⟨Z1507,(R Z5227 u84 84),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6144 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),Z7077,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7248 u34 34),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R Z4796 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1852 116),(R (R Z5393 u48 48) u86 86),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2768,(R Z6496 u34 34),Z2768,Z2768⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3879,Z7442,(R (R u70 Z296 70) u86 86)⟩,⟨Z1274,(R Z4982 u76 76),Z1274,Z1274⟩,⟨Z2043,Z5699,Z2043,Z2043⟩,⟨(R u42 Z2984 42),Z6671,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4208 u84 84),(R Z7688 u34 34),(R u79 Z551 79)⟩,⟨Z1375,Z5135,Z1375,Z1375⟩,⟨Z2318,(R Z5859 u48 48),Z2318,Z2318⟩,⟨Z3210,(R Z6832 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z734 15),Z4510,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1525,(R Z5257 u84 84),Z1525,Z1525⟩,⟨(R u113 Z2529 113),Z6190,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z7120,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,Z7286,(R u65 Z116 65)⟩,⟨Z1045,Z4877,Z1045,Z1045⟩,⟨Z1900,(R Z5450 u48 48),Z1900,Z1900⟩,⟨(R Z2804 u86 86),(R Z6546 u34 34),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u79 Z346 79),Z4014,Z7586,(R u79 Z346 79)⟩,⟨Z1298,(R Z5018 u76 76),Z1298,Z1298⟩,⟨(R Z2131 u106 106),(R (R Z5728 u48 48) u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6741 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z590,(R Z4255 u86 86),Z7723,Z590⟩,⟨Z1405,Z5162,Z1405,Z1405⟩,⟨Z2348,Z5970,Z2348,Z2348⟩,⟨Z3227,Z6854,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z754 79),Z4554,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5298 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6247,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3455,(R Z7153 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z160,Z3719,Z7345,Z160⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z4917 u48 48) u76 76),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z1938,(R Z5547 u48 48),Z1938,Z1938⟩,⟨(R u127 Z2852 127),Z6580,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),(R Z7636 u104 104),(R u1 Z415 1)⟩,⟨Z1318,(R (R Z5047 u48 48) u76 76),Z1318,Z1318⟩,⟨Z2191,Z5767,Z2191,Z2191⟩,⟨(R u124 (R u116 Z3114 116) 124),Z6768,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨Z669,(R (R Z4298 u48 48) u86 86),(R (R Z7752 u34 34) u104 104),Z669⟩,⟨Z1483,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1483,Z1483⟩,⟨Z2384,Z6027,Z2384,Z2384⟩,⟨(R u127 Z3251 127),Z7041,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4680 u48 48),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1759 u106 106),(R Z5332 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2632 113),(R Z6312 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3508,(R Z7181 u104 104),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7232,(R u65 Z24 65)⟩,⟨Z917,Z4760,Z917,Z917⟩,⟨Z1814,(R (R (R Z5369 u48 48) u86 86) u96 96),Z1814,Z1814⟩,⟨(R u113 Z2733 113),(R Z6456 u34 34),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,Z7423,(R u65 Z237 65)⟩,⟨Z1235,(R (R Z4951 u76 76) u86 86),Z1235,Z1235⟩,⟨(R Z2024 u104 104),(R Z5654 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6639 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z502,Z4170,(R Z7669 u104 104),Z502⟩,⟨Z1340,(R Z5080 u86 86),Z1340,Z1340⟩,⟨(R u42 Z2244 42),Z5823,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3186,Z6817,Z3186,Z3186⟩⟩,⟨⟨(R u70 Z712 70),Z4432,(R Z7821 u104 104),(R u70 Z712 70)⟩,⟨Z1511,(R Z5232 u84 84),Z1511,Z1511⟩,⟨(R Z2501 u104 104),Z6152,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3298 127),Z7096,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R Z7252 u34 34),(R u65 Z65 65)⟩,⟨Z969,(R Z4822 u48 48),Z969,Z969⟩,⟨Z1859,(R (R Z5404 u48 48) u86 86),Z1859,Z1859⟩,⟨Z2776,Z6516,Z2776,Z2776⟩⟩,⟨⟨Z300,Z3885,(R Z7451 u34 34),Z300⟩,⟨Z1286,(R (R Z4998 u48 48) u76 76),Z1286,Z1286⟩,⟨(R Z2052 u48 48),(R Z5709 u96 96),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2998,Z6683,Z2998,Z2998⟩⟩,⟨⟨(R Z562 u76 76),(R Z4216 u84 84),(R Z7695 u34 34),(R Z562 u76 76)⟩,⟨Z1388,(R (R Z5144 u48 48) u96 96),Z1388,Z1388⟩,⟨Z2328,(R Z5870 u48 48),Z2328,Z2328⟩,⟨Z3214,Z6838,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z742 79),(R Z4522 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1545,(R (R Z5265 u84 84) u96 96),Z1545,Z1545⟩,⟨(R u113 Z2533 113),(R Z6195 u34 34),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,Z7127,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,Z7302,(R u65 Z127 65)⟩,⟨Z1064,(R Z4890 u48 48),Z1064,Z1064⟩,⟨Z1911,(R Z5499 u48 48),Z1911,Z1911⟩,⟨(R u63 Z2811 63),(R Z6551 u34 34),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4050 u76 76),(R Z7596 u34 34),(R (R Z377 u6 6) u24 24)⟩,⟨Z1302,(R Z5024 u76 76),Z1302,Z1302⟩,⟨(R u42 Z2137 42),(R Z5740 u96 96),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3063 127),Z6749,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4267 u86 86),Z7729,(R u15 Z632 15)⟩,⟨(R Z1418 u60 60),(R Z5168 u48 48),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2356,(R Z5990 u34 34),Z2356,Z2356⟩,⟨(R u63 Z3233 63),(R Z6863 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4574 u48 48),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1629,(R Z5304 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2572 113),Z6258,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3462,Z7163,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z165,Z3738,(R Z7353 u34 34),Z165⟩,⟨(R Z1153 u24 24),(R (R (R Z4926 u76 76) u84 84) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u70 Z1957 70),(R Z5562 u48 48),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6588,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4106 u48 48) u76 76),Z7642,(R u65 Z434 65)⟩,⟨Z1324,(R (R Z5057 u84 84) u86 86),Z1324,Z1324⟩,⟨Z2214,(R Z5779 u48 48),Z2214,Z2214⟩,⟨Z3124,Z6774,Z3124,Z3124⟩⟩,⟨⟨(R Z692 u6 6),Z4322,(R Z7757 u34 34),(R Z692 u6 6)⟩,⟨Z1494,(R (R Z5202 u84 84) u86 86),Z1494,Z1494⟩,⟨Z2394,Z6112,Z2394,Z2394⟩,⟨(R u127 Z3255 127),Z7048,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4698,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1763 u106 106),(R Z5339 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2636 113),Z6328,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,Z7187,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3598,Z7237,(R u65 Z28 65)⟩,⟨Z934,(R (R Z4768 u84 84) u86 86),Z934,Z934⟩,⟨Z1823,(R Z5377 u86 86),Z1823,Z1823⟩,⟨(R u113 Z2744 113),Z6474,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3854,Z7430,(R u70 Z277 70)⟩,⟨Z1259,(R Z4969 u76 76),Z1259,Z1259⟩,⟨Z2029,(R Z5662 u96 96),Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R Z6648 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4190 u84 84) u86 86),Z7676,(R (R Z509 u76 76) u106 106)⟩,⟨Z1355,(R Z5085 u86 86),Z1355,Z1355⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z5828 u48 48),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3195,(R Z6822 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z716,Z4466,(R Z7829 u104 104),Z716⟩,⟨Z1515,(R Z5237 u84 84),Z1515,Z1515⟩,⟨(R Z2505 u104 104),Z6166,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3320,Z7107,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R Z7258 u104 104),(R u65 Z69 65)⟩,⟨Z984,Z4859,Z984,Z984⟩,⟨Z1871,(R Z5409 u86 86),Z1871,Z1871⟩,⟨Z2787,(R Z6535 u34 34),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z328 79),(R Z3959 u48 48),(R Z7469 u104 104),(R u79 Z328 79)⟩,⟨Z1290,(R (R (R Z5008 u48 48) u76 76) u96 96),Z1290,Z1290⟩,⟨Z2083,(R Z5716 u96 96),Z2083,Z2083⟩,⟨Z3009,Z6699,Z3009,Z3009⟩⟩,⟨⟨Z581,(R Z4232 u84 84),Z7703,Z581⟩,⟨Z1393,Z5149,Z1393,Z1393⟩,⟨Z2339,Z5939,Z2339,Z2339⟩,⟨Z3219,(R Z6842 u34 34),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z746 79),(R Z4534 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5273 u48 48) u84 84),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2537 113),Z6212,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,(R Z7132 u34 34),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3697,Z7332,Z139⟩,⟨(R Z1074 u86 86),Z4897,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1919,(R Z5521 u96 96),Z1919,Z1919⟩,⟨(R u127 Z2834 127),(R Z6556 u34 34),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4062 u76 76),(R Z7617 u104 104),(R u88 Z385 88)⟩,⟨Z1306,(R Z5030 u76 76),Z1306,Z1306⟩,⟨(R u42 Z2143 42),(R (R Z5749 u48 48) u96 96),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6755,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4274 u86 86),(R Z7739 u34 34),(R u79 Z646 79)⟩,⟨Z1452,Z5180,Z1452,Z1452⟩,⟨(R u42 Z2366 42),(R Z6003 u104 104),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3238 63),(R Z6868 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4610,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2576 113),Z6274,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3491,Z7169,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3756,(R Z7357 u34 34),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R (R (R Z4933 u48 48) u76 76) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1967,(R Z5581 u48 48),Z1967,Z1967⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6604 u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4122 u84 84),(R Z7646 u34 34),(R u65 Z446 65)⟩,⟨Z1328,(R Z5064 u84 84),Z1328,Z1328⟩,⟨Z2223,Z5790,Z2223,Z2223⟩,⟨(R u127 Z3151 127),Z6782,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4334,(R Z7762 u34 34),(R Z696 u6 6)⟩,⟨Z1499,(R (R Z5207 u84 84) u86 86),Z1499,Z1499⟩,⟨(R Z2399 u106 106),Z6128,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3259 127),Z7056,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z875,(R Z4718 u48 48),Z875,Z875⟩,⟨Z1787,(R Z5349 u86 86),Z1787,Z1787⟩,⟨(R u124 (R u116 Z2684 116) 124),Z6408,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3531,(R Z7195 u104 104),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32637 ok32637)
