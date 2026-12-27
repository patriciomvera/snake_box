import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s29133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228021) (lf 882803388063301668) (lf 57349)) (node (lf 32438747504683) (lf 9298086833846011674640) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053955576127045770) (lf 7084387493895012302902) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896947) (lf 1004423676739420234) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624369291) (lf 138549404860440) (lf 846770192461004842) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 109958679560216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369429) (lf 1135017065582264392) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926889558125) (lf 103358120001544) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 83418980840616371454885892) (lf 107214866579514) (lf 1098999263142838328) (lf 83418980840616371454885892)) (node (lf 103916399648939) (lf 963856087936237596) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 882810539720867852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056833) (lf 7231889365801174908940) (lf 1056833) (lf 1056833))) (node (node (lf 121508719730837) (lf 819734300642705424) (lf 9003074078436385194076) (lf 121508719730837)) (node (lf 11806492703664705601568) (lf 117653516222508) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876165) (lf 118760074313766) (lf 1876165) (lf 1876165)) (node (lf 3277107) (lf 8707628896098669903892) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1204363) (lf 3359103) (lf 990895278289027108) (lf 1204363)) (node (lf 24741897609229) (lf 1134992876326060056) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315628109) (lf 100063074943030) (lf 7315628109) (lf 7315628109)) (node (lf 66528306045013) (lf 1062970471157170268) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 85771571798154) (lf 1135014318951071772) (lf 8707755008982864412714) (lf 85771571798154)) (node (lf 64325255864357) (lf 117655261069336) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 7516880972) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719069) (lf 1098981670956531720) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 1135012670153392192) (lf 9003074060844199149628) (lf 14429905047)) (node (lf 68723570860085) (lf 864786790262095916) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369885) (lf 105013293023252) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 972854491232010252) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 819734300642869264) (lf 1319067) (lf 1319067)) (node (lf 55531042086981) (lf 6863008546213539004462) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925227) (lf 860290894866645042) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 7305757411287486660628) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 837759150552727568) (lf 1062968266563715108) (lf 10000375941)) (node (lf 11142328850567594852390) (lf 95663149137944) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 647245) (lf 1135009369000869946) (lf 647245) (lf 647245)) (node (lf 8121147479) (lf 846758097832804360) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842263877932630150) (lf 10939727916) (lf 9002893911361545863218) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 6715398554930970476572) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 117655797940308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056887) (lf 1099008059235991560) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 13087146060) (lf 8707836088069808390212) (lf 10537361555)) (node (lf 95509714816837451367415836) (lf 100061195714604) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 843877) (lf 1098983322371915796) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 9002893890470824935436) (lf 3490073) (lf 3490073))) (node (node (lf 2214830097) (lf 810727102864588816) (lf 2214830097) (lf 2214830097)) (node (lf 127007486189767) (lf 95665565597742) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 122610042732600) (lf 1941613) (lf 1941613)) (node (lf 3342667) (lf 7969903248337021779988) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760533807327459983364) (lf 1135014318145765392) (lf 134148203675686) (lf 79791760533807327459983364)) (node (lf 32439284424723) (lf 100063074762776) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728595) (lf 105560633081920) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 134148203511816) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1135006073083625524) (lf 945863679390810168) (lf 12013707411)) (node (lf 35737953558553) (lf 837755297698627612) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901657) (lf 107764957872136) (lf 8120901657) (lf 8120901657)) (node (lf 2023647) (lf 882782497342259212) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 13087146068) (lf 8117513259410799607882) (lf 85837127663781805736280076)) (node (lf 1135011022429913244) (lf 1135012667535654956) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1892515) (lf 118760074313764) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 81367618846740) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 864770300809052176) (lf 417827) (lf 417827)) (node (lf 5973286981) (lf 7896071253637961613364) (lf 5973286981) (lf 5973286981)) (node (lf 7584211023) (lf 909834889686761540) (lf 7584211023) (lf 7584211023)) (node (lf 3440993) (lf 111055640772644) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155655) (lf 3252619) (lf 107756703383588) (lf 155655)) (node (lf 90068884478223274941366282) (lf 79172891181072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241755211) (lf 837769594302578742) (lf 6241755211) (lf 6241755211)) (node (lf 16443662547) (lf 1004421478253002834) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740957921293) (lf 819744752848519196) (lf 1062942977796014122) (lf 24740957921293)) (node (lf 31339638579221) (lf 117653516156952) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 1135017065582329928) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329235005) (lf 115454224302088) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85771907383428) (lf 981891933633462330) (lf 7748515319844572790844) (lf 85771907383428)) (node (lf 7010609527555859234970) (lf 1134992876326453276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241869909) (lf 972882532268441612) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 7969759128750899150860) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939732) (lf 79170474541072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17248559265) (lf 138546787287084) (lf 17248559265) (lf 17248559265)) (node (lf 1892455) (lf 134153237332006) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 7969795161945964691476) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3506559) (lf 945863679390810148) (lf 1597587)) (node (lf 59926403964941) (lf 105557411594264) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458639373) (lf 100063075008566) (lf 51132458639373) (lf 51132458639373)) (node (lf 112434676557187077582389300) (lf 666609712007053320) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154255887) (lf 100066497314860) (lf 8707854088174666743850) (lf 3154255887)) (node (lf 64325524299797) (lf 138546787581976) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104419557713690646) (lf 119854284357708) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141304224522429) (lf 972885277557686280) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 31337759285257) (lf 109962102210632) (lf 8707755023276515573828) (lf 31337759285257)) (node (lf 35738221977645) (lf 864790088797028396) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718491165) (lf 882810540257738772) (lf 68725718491165) (lf 68725718491165)) (node (lf 3244301) (lf 7231970430594467725324) (lf 3244301) (lf 3244301))) (node (node (lf 1826977) (lf 79169937834000) (lf 1826977) (lf 1826977)) (node (lf 97926681115941660810297348) (lf 819750797209681966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8255266859) (lf 1004413779524010034) (lf 8255266859) (lf 8255266859)) (node (lf 3195205) (lf 8117414150532183326740) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 900827137522073616) (lf 93462246801446) (lf 1105927)) (node (lf 16040452267) (lf 864790088797028376) (lf 16040452267) (lf 16040452267)) (node (lf 5302198289) (lf 102262098264122) (lf 5302198289) (lf 5302198289)) (node (lf 16577880247) (lf 990873288056143880) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 900827139535339566) (lf 7969939293626715226162) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 6715425576528734748700) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 117655798153302) (lf 5973401685) (lf 5973401685)) (node (lf 974959) (lf 6936642381429482881036) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 138549404860492) (lf 9003074065242245660740) (lf 12550627475)) (node (lf 139101174472891) (lf 864793387331960876) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 122606955348004) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 8117477196528920117260) (lf 3473693) (lf 3473693))) (node (node (lf 4362346521) (lf 6863008529720864587792) (lf 4362346521) (lf 4362346521)) (node (lf 118211393151111) (lf 7379517383576880857140) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930605) (lf 134153237332024) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293523) (lf 8117513229723985657876) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9740205143287027277828) (lf 100066497314840) (lf 1062957271447273510) (lf 9740205143287027277828)) (node (lf 92487031301390908245950482) (lf 102262634922008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020455122562727954) (lf 927847084408291392) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255135803) (lf 93462246801416) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 100066497495094) (lf 1098986069003108408) (lf 12013756563)) (node (lf 66524816023605) (lf 7379562406379015110684) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564376776) (lf 122610042732552) (lf 14564376776) (lf 14564376776)) (node (lf 1827007) (lf 972854491231846412) (lf 1827007) (lf 1827007))) (node (node (lf 121506572230805) (lf 117660831318102) (lf 9002983996548232970314) (lf 121506572230805)) (node (lf 516155) (lf 109959216431148) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 129755190755364) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 972858889278357524) (lf 3326247) (lf 3326247))) (node (node (lf 10773348927599370608674) (lf 7600959357463881646096) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13490512069) (lf 9298023803242437673012) (lf 13490512069) (lf 13490512069)) (node (lf 16040943823) (lf 1004421477313478724) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 801734195516096548) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 120952453529636) (lf 1106053)) (node (lf 129204361715851) (lf 783712100156669976) (lf 129204361715851) (lf 129204361715851)) (node (lf 59928551710789) (lf 7600923349557583544374) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315731) (lf 1062972121699680338) (lf 16846315731) (lf 16846315731))) (node (node (lf 80999653353768227677749252) (lf 89620667269148) (lf 7748479281151949111338) (lf 80999653353768227677749252)) (node (lf 64325524299827) (lf 138546787221528) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672078421) (lf 109959216758856) (lf 64327672078421) (lf 64327672078421)) (node (lf 114852675792889672121417788) (lf 134148203675656) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 98966516703364) (lf 1135009371618508858) (lf 9002893916859104002108) (lf 98966516703364)) (node (lf 9224227823600260169882) (lf 85769960718364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294605) (lf 1062972117002059788) (lf 51133398294605) (lf 51133398294605)) (node (lf 3285391) (lf 801717703244398604) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 702640709660016656) (lf 270363) (lf 270363)) (node (lf 581699) (lf 8053981228) (lf 581699) (lf 581699)) (node (lf 1958119) (lf 882810541734133802) (lf 1958119) (lf 1958119)) (node (lf 3506491) (lf 891794094777892884) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 138549404860483) (lf 1098986069003108388) (lf 2483101701)) (node (lf 59927477723149) (lf 117653515894808) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302214727) (lf 864793388137316410) (lf 5302214727) (lf 5302214727)) (node (lf 139104664461493) (lf 846753699786227720) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956875) (lf 109964249595948) (lf 882803388063350834) (lf 9731956875)) (node (lf 134702322573461) (lf 864776894657429532) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 138546787516492) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104127525053) (lf 972888576092618760) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 84628054252200188107210772) (lf 109964249923656) (lf 8117477227315245695044) (lf 84628054252200188107210772)) (node (lf 68723839311917) (lf 963869282075574316) (lf 68723839311917) (lf 68723839311917)) (node (lf 138553297944732) (lf 1004413777510744084) (lf 138553297944732) (lf 138553297944732)) (node (lf 3375377) (lf 8707709956493916209164) (lf 3375377) (lf 3375377))) (node (node (lf 1826971) (lf 79172353753104) (lf 1826971) (lf 1826971)) (node (lf 1026930679425286276) (lf 864786791604420654) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726091) (lf 1062954527366152242) (lf 15906726091) (lf 15906726091)) (node (lf 3342661) (lf 7453367392674450538516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 107212048072720) (lf 1062942977795899430) (lf 2617368583)) (node (lf 1581231) (lf 98963563118616) (lf 1581231) (lf 1581231)) (node (lf 630857) (lf 1135009369001230394) (lf 630857) (lf 630857)) (node (lf 1112522164304265398) (lf 97859890610184) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1204243) (lf 95668451278894) (lf 9003074055346641010738) (lf 1204243)) (node (lf 135801968418967) (lf 810733702350274588) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401625) (lf 105013292728328) (lf 5973401625) (lf 5973401625)) (node (lf 2105583) (lf 7969660049559096819724) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 981897981551394894) (lf 7969939304621831503942) (lf 1286173)) (node (lf 106115557138589) (lf 102262098051116) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892581) (lf 14965735460) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 9002956940865608237068) (lf 3408159) (lf 3408159))) (node (node (lf 532513) (lf 819734302656217104) (lf 532513) (lf 532513)) (node (lf 8486466154191170060422) (lf 9297978767246163886132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824868412175078228012) (lf 945860937725395004) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3490135) (lf 8707836061681529323540) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5033517067) (lf 10939367448) (lf 1062968266563715110) (lf 5033517067)) (node (lf 133602945179827) (lf 105558753935384) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970954113218) (lf 9298140903429819285568) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980598971) (lf 945849385739436040) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 100066497790006) (lf 1062960569982206008) (lf 1220629)) (node (lf 11511308765289750364184) (lf 8043645193033766928412) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 67626072694859) (lf 134153237331976) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067569) (lf 765688905285812236) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 10939727984) (lf 8117540285406610391122) (lf 88521223348365)) (node (lf 1564859) (lf 117653516156972) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 105014769303590) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 846758097832951828) (lf 3375405) (lf 3375405))) (node (node (lf 30239724199943) (lf 79170474967056) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291179273090748661770) (lf 98961684267060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040714415) (lf 1062972120760156228) (lf 16040714415) (lf 16040714415)) (node (lf 3244397) (lf 891806189405683748) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 891816085010481188) (lf 1597573)) (node (lf 1053937981793255562) (lf 85767544340504) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551710733) (lf 9298023804341949300790) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 1062968272133914712) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 963877533110681628) (lf 9002857878166480322602) (lf 86321394720901)) (node (lf 33538930286629) (lf 117653516222488) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327403610133) (lf 113257214492748) (lf 64327403610133) (lf 64327403610133)) (node (lf 139105067180253) (lf 945859281344233480) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159251) (lf 105564055699520) (lf 9002956967253887303740) (lf 12282159251)) (node (lf 35738222026781) (lf 1134992876326748188) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369941) (lf 105013292875796) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 846753699786588172) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 702640712344371216) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 7379508373079091216430) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1004423674591936554) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 990873288056438804) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 89619861700624) (lf 1062960569982205988) (lf 4630618117)) (node (lf 1433647) (lf 810743593928343576) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 9298023806540972556346) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 134706416615604) (lf 1062926485121237000) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13892706443) (lf 10939433004) (lf 7969840214434912895026) (lf 13892706443)) (node (lf 134152566751380) (lf 85769423519772) (lf 134152566751380) (lf 134152566751380)) (node (lf 118211661586583) (lf 981897975981359182) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 990910671452045320) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6107144219) (lf 10939433036) (lf 8117513256112264724548) (lf 6107144219)) (node (lf 68723570810909) (lf 837769590141796396) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827031) (lf 990896931314827284) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 7748515293456293724172) (lf 3277077) (lf 3277077))) (node (node (lf 1564815) (lf 783705505637187600) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 981880382318870574) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 107764957872184) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 8707745989688981749780) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 107212048302096) (lf 107756703383590) (lf 13355901063)) (node (lf 1466419) (lf 900819985864507416) (lf 1466419) (lf 1466419)) (node (lf 925769) (lf 900825486644019264) (lf 925769) (lf 925769)) (node (lf 113643749955258445950812216) (lf 108856349065224) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3422773267) (lf 900827139937992756) (lf 972880879511109688) (lf 3422773267)) (node (lf 135252682399894) (lf 819740899189112860) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973385241) (lf 105015306240008) (lf 5973385241) (lf 5973385241)) (node (lf 2056431) (lf 765688905285795852) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 1135020368882270286) (lf 8707854103567829532742) (lf 51131384569877)) (node (lf 864795044787683484) (lf 105558217064492) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876131) (lf 122608700391460) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 8707854071681992327180) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 837748703581650960) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 9297996781644673400884) (lf 40136939708425) (lf 40136939708425)) (node (lf 16913375466) (lf 1062954528037240892) (lf 16913375466) (lf 16913375466)) (node (lf 3440987) (lf 9003074038853966594068) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13624254603) (lf 13086916632) (lf 801734195918815274) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 109956263641112) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8929206034056095482002) (lf 109956800544840) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 882803388063301640) (lf 16846250171) (lf 16846250171))) (node (node (lf 46732801155093) (lf 864793393975787578) (lf 990910671452045368) (lf 46732801155093)) (node (lf 67623924949035) (lf 900805692481929244) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139083) (lf 105012756004876) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056889) (lf 972854491231862796) (lf 1056889) (lf 1056889))) (node (node (lf 121506840682637) (lf 138549404860536) (lf 9003074072938827055186) (lf 121506840682637)) (node (lf 70922862534689) (lf 138546787221548) (lf 70922862534689) (lf 70922862534689)) (node (lf 7852564517) (lf 107764957872166) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 6567806583544469602324) (lf 3408175) (lf 3408175))) (node (node (lf 10846928735012479320070) (lf 927820693713305616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416439435) (lf 927840484922605620) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 1004423676470984774) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3457393) (lf 1062942977795899428) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 1062947375842476068) (lf 90117)) (node (lf 32438747488267) (lf 79172354080784) (lf 32438747488267) (lf 32438747488267)) (node (lf 1053962173196812426) (lf 837769591349788726) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7718199347) (lf 1062960575552520266) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 138551552344088) (lf 882798990016839722) (lf 13624500363)) (node (lf 1482805) (lf 109959216431128) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 927851481917931592) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926889558077) (lf 107756703383560) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 99516339626131) (lf 927843788759089210) (lf 1099008059235991608) (lf 99516339626131)) (node (lf 103916399648923) (lf 981870486714155036) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 1004410478438940684) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050817) (lf 7305676342096147333132) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730829) (lf 864770297587499024) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705568800) (lf 119852807913516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443613413) (lf 120959097602086) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 9002776801278559600660) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1062952873400696868) (lf 1335435)) (node (lf 59926403964965) (lf 98959536521240) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241755149) (lf 100063611813942) (lf 6241755149) (lf 6241755149)) (node (lf 66528305913909) (lf 1062972122370768988) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85771370446980) (lf 98966985670700) (lf 8707809052178392956970) (lf 85771370446980)) (node (lf 64325255864341) (lf 117655797940248) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 8053751884) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 891820483057057800) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 963870385950048390) (lf 109962102145096) (lf 7748524331441874059332) (lf 963870385950048390)) (node (lf 33539064438813) (lf 95663149137964) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556749) (lf 122605479067668) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326217) (lf 990868890009927692) (lf 3326217) (lf 3326217))) (node (node (lf 1319063) (lf 837748699420786704) (lf 1319063) (lf 1319063)) (node (lf 46734412128261) (lf 7084369475098456277038) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315742795) (lf 1004406082942500914) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 7453331363877431509012) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 878304191582781456) (lf 1098997064119549988) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 95665028186136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583948877) (lf 927843783457488954) (lf 7583948877) (lf 7583948877)) (node (lf 8121147447) (lf 882786895388639240) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 13087211564) (lf 8707755013380910923826) (lf 1187857)) (node (lf 31339772796951) (lf 783712102170083356) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 1135026961187029076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056879) (lf 666609713080860684) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 10939727948) (lf 9002983993249698086980) (lf 10537361547)) (node (lf 95509714830349899516968988) (lf 963870381587218476) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 876645) (lf 1099000914557960212) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 8707754992490189996044) (lf 3375389) (lf 3375389))) (node (node (lf 4362346525) (lf 7600869285471334072336) (lf 4362346525) (lf 4362346525)) (node (lf 113812943986823) (lf 1135002771931398190) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129722712109) (lf 120959097602104) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162451) (lf 8707773011286746021908) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740205138888510980100) (lf 89620666875928) (lf 1062952873400696870) (lf 9740205138888510980100)) (node (lf 63225878470707) (lf 100063611633688) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618231379) (lf 105561169952832) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615707) (lf 3758407688) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 1135006070465912884) (lf 972885277557686328) (lf 14161191059)) (node (lf 66524816023607) (lf 837755300114546716) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426767385) (lf 108864469516296) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023615) (lf 891789696731217932) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663780156267462668) (lf 10939727956) (lf 9002956974950468698186) (lf 85837127663780156267462668)) (node (lf 1135012671898681500) (lf 109956263641132) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1990891) (lf 122610042732580) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 846758097832935444) (lf 3162407) (lf 3162407))) (node (node (lf 1400995) (lf 864770301345923088) (lf 1400995) (lf 1400995)) (node (lf 4899512329) (lf 8043645206227906461748) (lf 4899512329) (lf 4899512329)) (node (lf 7584210991) (lf 1004413780731969604) (lf 7584210991) (lf 7584210991)) (node (lf 3490145) (lf 118753161691172) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548871) (lf 3375481) (lf 108856349229092) (lf 548871)) (node (lf 90068884532266470469812234) (lf 1134986279256981520) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315497035) (lf 9297996782744185028662) (lf 7315497035) (lf 7315497035)) (node (lf 16443662515) (lf 990907379560972370) (lf 16443662515) (lf 16443662515))) (node (node (lf 42333143965709) (lf 878301993364799516) (lf 1098971775351849002) (lf 42333143965709)) (node (lf 64325255864371) (lf 119852807847960) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 963880278936961096) (lf 46734814781461) (lf 46734814781461)) (node (lf 68726792364093) (lf 118753161838600) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 98966516703378) (lf 102265521045562) (lf 7969876248729490063420) (lf 98966516703378)) (node (lf 9224227824150620029098) (lf 927827292662120476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869901) (lf 1004421473555382284) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 8117333081340843999244) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939724) (lf 79172353589264) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620231151776) (lf 117655261069356) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449927719) (lf 860285396771553322) (lf 7449927719) (lf 7449927719)) (node (lf 3277113) (lf 9002812830075578630164) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 972885277557686308) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 109955994976280) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 100063611879478) (lf 59928551661581) (lf 59928551661581)) (node (lf 112434528969722038816768052) (lf 76968229961736) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3154239499) (lf 100060054863916) (lf 9003001993354556440618) (lf 3154239499)) (node (lf 64324987297813) (lf 810733698323677212) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419007622332438) (lf 119854821228620) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664527069) (lf 1062957271447273480) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48929945329673) (lf 109964249694280) (lf 9002902928456405270596) (lf 48929945329673)) (node (lf 35738221977629) (lf 900818886352863276) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766813) (lf 1004410478975811604) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260685) (lf 7453331359479384997900) (lf 3260685) (lf 3260685))) (node (node (lf 1269911) (lf 927820693310373904) (lf 1269911) (lf 1269911)) (node (lf 97926681115943859833552900) (lf 819750797746552878) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7181262891) (lf 972882534818578482) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 8707709960891962720276) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 89619861962768) (lf 846770192460890150) (lf 1006706695)) (node (lf 16040452239) (lf 900818886352863256) (lf 16040452239) (lf 16040452239)) (node (lf 925775) (lf 102262635135034) (lf 925775) (lf 925775)) (node (lf 16577781975) (lf 1062930883167813640) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 95668450983982) (lf 9002956961756329164850) (lf 9731956877)) (node (lf 65424633258023) (lf 6862999529118679597084) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882133) (lf 119854821408858) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093889000144529899582) (lf 7231790286609372577804) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14698111123) (lf 138551552344140) (lf 7748542346939895201862) (lf 14698111123)) (node (lf 103916399665309) (lf 900822184887795756) (lf 103916399665309) (lf 103916399665309)) (node (lf 942183) (lf 105015306240036) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 8707773006888699510796) (lf 3490077) (lf 3490077))) (node (node (lf 270361) (lf 7084369458605781860368) (lf 270361) (lf 270361)) (node (lf 8486466157489772093634) (lf 819754093865517108) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722466349) (lf 134155384815672) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342675) (lf 8707809040083765051412) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1138699) (lf 102265520603160) (lf 1098986069003108390) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 900825483422728216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361377491) (lf 981890277923520576) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 846770192460890120) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 107214598144054) (lf 972886377069330488) (lf 14161240211)) (node (lf 66524279119897) (lf 864776895462899740) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777864) (lf 120959097602056) (lf 1777864) (lf 1777864)) (node (lf 9445859000902036996286) (lf 990868890009763852) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186381) (lf 1135024766928781398) (lf 8707854105766852788298) (lf 103914386186381)) (node (lf 516151) (lf 1135017065582231596) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 129757338239012) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 1062930883167944724) (lf 3162411) (lf 3162411))) (node (node (lf 10773348923200854310916) (lf 900799097828081680) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564270279) (lf 900818886621462580) (lf 14564270279) (lf 14564270279)) (node (lf 16040943791) (lf 990899682979577924) (lf 16040943791) (lf 16040943791)) (node (lf 3309923) (lf 93462246801444) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 129749620293668) (lf 1138821)) (node (lf 129205167022219) (lf 819740897712504856) (lf 129205167022219) (lf 129205167022219)) (node (lf 42336231399437) (lf 864791189650931766) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315699) (lf 1098993770618060882) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000834017446539126980612) (lf 107212853313564) (lf 7969840210036866383914) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 113255335444504) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133264076821) (lf 1135017065582559304) (lf 51133264076821) (lf 51133264076821)) (node (lf 139105067245805) (lf 882808885621522440) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237015) (lf 1135014320964337722) (lf 8117477222917199183932) (lf 1237015)) (node (lf 1548349) (lf 1134992876326518812) (lf 1548349) (lf 1548349)) (node (lf 68725718605909) (lf 1098983321835044876) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293443) (lf 7231925394598193938444) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 6641530507245635469328) (lf 270359) (lf 270359)) (node (lf 614467) (lf 138546787516460) (lf 614467) (lf 614467)) (node (lf 2023655) (lf 945860936517435434) (lf 2023655) (lf 2023655)) (node (lf 3522875) (lf 909808493555810324) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 89619861536784) (lf 1062958370958917668) (lf 4630585349)) (node (lf 11068316684945203691532) (lf 7516553240) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 131405532717255) (lf 864793388674187322) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554908754148) (lf 882782497342062600) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956871) (lf 10939367468) (lf 972875381952938034) (lf 9731956871)) (node (lf 134702859460757) (lf 900805692213264412) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 138546787582028) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131228) (lf 972892974139195400) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84628054252200188107210760) (lf 109964249989192) (lf 8707773037675025088580) (lf 84628054252200188107210760)) (node (lf 68723839311901) (lf 981883680853491756) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553297944732) (lf 945860935041040404) (lf 138553297944732) (lf 138553297944732)) (node (lf 3457297) (lf 9002857861673805905932) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 79172890624016) (lf 1237135) (lf 1237135)) (node (lf 1026930679425286276) (lf 864786794020339758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 1098983324385181746) (lf 15906726059) (lf 15906726059)) (node (lf 3162439) (lf 7748515297854340235284) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 963877532305375248) (lf 97860293378086) (lf 2617434119)) (node (lf 1433745) (lf 98964099989528) (lf 1433745) (lf 1433745)) (node (lf 925773) (lf 900825483691229248) (lf 925773) (lf 925773)) (node (lf 66528440393785) (lf 3758391304) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3422724115) (lf 95665028358190) (lf 882808885621522488) (lf 3422724115)) (node (lf 104465887019158) (lf 9297969746852769595420) (lf 104465887019158) (lf 104465887019158)) (node (lf 66526426882073) (lf 12818087944) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105567) (lf 8707529812508821061644) (lf 2105567) (lf 2105567))) (node (node (lf 33537319477261) (lf 113260637323342) (lf 8707809067571555745862) (lf 33537319477261)) (node (lf 139101174472885) (lf 102262634922028) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925349) (lf 105015977410596) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 8117540246923703418892) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 819734304535265296) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 7084387492795500675124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554371817700) (lf 972882535489667132) (lf 138554371817700) (lf 138554371817700)) (node (lf 3539287) (lf 9002983966861419020308) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9597722763) (lf 13086851096) (lf 1098997064119549990) (lf 9597722763)) (node (lf 133603213615283) (lf 105560632983576) (lf 133603213615283) (lf 133603213615283)) (node (lf 981902380672499858) (lf 105561170247744) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315739) (lf 972870983906312200) (lf 16846315739) (lf 16846315739))) (node (node (lf 29138736029715) (lf 100066497855542) (lf 972892974139195448) (lf 29138736029715)) (node (lf 1531963) (lf 864776897878818844) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191374874) (lf 860268902083624972) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056893) (lf 76969572352012) (lf 1056893) (lf 1056893))) (node (node (lf 103914654638229) (lf 13087211632) (lf 8707836095766389784658) (lf 103914654638229)) (node (lf 1564855) (lf 119852807847980) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 105015306240038) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 882786895388786708) (lf 3391789) (lf 3391789))) (node (node (lf 56628540203047) (lf 79172354015248) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233316286277107722) (lf 98963563315252) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1076488969238724782) (lf 1098986074036666436) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3309933) (lf 945849385739436068) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 909830483788398628) (lf 1138823)) (node (lf 1053944578863022218) (lf 963856087935844376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241755205) (lf 7600959378354602573878) (lf 6241755205) (lf 6241755205)) (node (lf 68727329415221) (lf 1062972122102333528) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 702640716170477700) (lf 981891931620196380) (lf 7969876238833885413418) (lf 702640716170477700)) (node (lf 33538930286613) (lf 7516880920) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045637) (lf 113257751363660) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067180221) (lf 972880879511109640) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429642899) (lf 105564055928896) (lf 8707836083671761879100) (lf 14429642899)) (node (lf 68723839311931) (lf 1134992876326813724) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241820701) (lf 860280997248581652) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 882782497342423052) (lf 3178761) (lf 3178761))) (node (node (lf 188431) (lf 702640714223419408) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 810743596075876398) (lf 1663171) (lf 1663171)) (node (lf 1892553) (lf 1098983323848310826) (lf 1892553) (lf 1892553)) (node (lf 3408193) (lf 1062930883168108564) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 107212047745040) (lf 972892974139195428) (lf 2483200005)) (node (lf 25841409253391) (lf 819750793317302296) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998050958) (lf 900822187572265018) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135041812513980596) (lf 81366276538376) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222791) (lf 117658683621420) (lf 8707709977384637136946) (lf 11745222791)) (node (lf 1098981675319574676) (lf 85769960390684) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116066455) (lf 113257751642190) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 1062968266563715080) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959644179) (lf 13086916684) (lf 8707809066472044118084) (lf 3959644179)) (node (lf 68723570745373) (lf 864791188308672556) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827023) (lf 1004423673115541524) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 7969876222341210996748) (lf 3293461) (lf 3293461))) (node (node (lf 1826959) (lf 783705507516235792) (lf 1826959) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 95665028497454) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 111063492804664) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 9002893894868871446548) (lf 3162443) (lf 3162443)))) (node (node (node (lf 108861718642823) (lf 89619862323216) (lf 118753161838630) (lf 108861718642823)) (node (lf 32439284441139) (lf 100060658843672) (lf 32439284441139) (lf 32439284441139)) (node (lf 598033) (lf 927847081589702720) (lf 598033) (lf 598033)) (node (lf 13872496543863466033208) (lf 111055640756232) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5570453523) (lf 98966985867316) (lf 1062952873400696888) (lf 5570453523)) (node (lf 35737953558581) (lf 819740902141902876) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426865689) (lf 12818251784) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056415) (lf 801717702841630732) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 119857706909780) (lf 9003002008747719229510) (lf 51131384569869)) (node (lf 1135012671898730676) (lf 105558753935404) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1925351) (lf 111063492804644) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 9003074034455920082956) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 864770298393133072) (lf 303139) (lf 303139)) (node (lf 5973286983) (lf 7379562419573154644020) (lf 5973286983) (lf 5973286983)) (node (lf 138554371817700) (lf 1098983325056270396) (lf 138554371817700) (lf 138554371817700)) (node (lf 3318163) (lf 93461307244580) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476787339) (lf 10939662360) (lf 6936777505910978658346) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 927851479636181016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076883) (lf 981894675969966152) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846119099) (lf 972875381952888840) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801187861) (lf 900822190994817082) (lf 1062968266563715128) (lf 46732801187861)) (node (lf 94902964506261946789871642) (lf 900805694897848348) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733373595) (lf 860285394758287372) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034753) (lf 1062926485121449996) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719763613) (lf 702640708586242064) (lf 8707854113463434182744) (lf 121508719763613)) (node (lf 11806208975238779568160) (lf 113255335444524) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6778560549) (lf 108864469516326) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 765693304271880212) (lf 3506479) (lf 3506479))) (node (node (lf 10847144907794593103878) (lf 8043708236831480463376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509461643) (lf 927840486801653812) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990771) (lf 1004418179181199434) (lf 1990771) (lf 1990771)) (node (lf 3482023) (lf 1098971775351734308) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3309941) (lf 1098976173398310948) (lf 155653)) (node (lf 58827831894059) (lf 79172890951696) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 837769591886659638) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 1062972121162809418) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 89620667007004) (lf 972870983906426922) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 113254932774936) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045651) (lf 109958679658568) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329366109) (lf 108856349229064) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99516339626117) (lf 927848738104918074) (lf 7305793462074738245692) (lf 99516339626117)) (node (lf 138001394393267) (lf 85769423781916) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 1004413776973873164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249042624) (lf 7453250294686092181516) (lf 17249042624) (lf 17249042624))) (node (node (lf 6936696433977169445004) (lf 79169937670160) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559201) (lf 7516880940) (lf 12953559201) (lf 12953559201)) (node (lf 15906676933) (lf 122610311200806) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 801722101290909716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3408255) (lf 1098981670956531748) (lf 1597579)) (node (lf 33538124898317) (lf 100059182366744) (lf 33538124898317) (lf 33538124898317)) (node (lf 7315496973) (lf 927841586313281590) (lf 7315496973) (lf 7315496973)) (node (lf 68727329300533) (lf 1098999268176199772) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 85771571798148) (lf 98960543219756) (lf 8117540263416377835562) (lf 85771571798148)) (node (lf 33538661720085) (lf 1135024762163740696) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 138546787287116) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224653533) (lf 909834881834975240) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31337759301641) (lf 109964249628744) (lf 7969885260326791331908) (lf 31337759301641)) (node (lf 68723570860077) (lf 819754091852234796) (lf 68723570860077) (lf 68723570860077)) (node (lf 51132995575837) (lf 860290892853379092) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178765) (lf 1062926485121597452) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 864770297587662864) (lf 1319055) (lf 1319055)) (node (lf 97926681115943860034904130) (lf 819750795330633774) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315742763) (lf 882810542271004722) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 7748479269057321205780) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 864780748316999696) (lf 1062970465587003428) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 95665565057048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302231057) (lf 927843785336537146) (lf 5302231057) (lf 5302231057)) (node (lf 7986798647) (lf 945837291111350280) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143082815497) (lf 138549404860460) (lf 9002902918560800620594) (lf 18143082815497)) (node (lf 65424767508531) (lf 7600842270470639566876) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798001593970114710) (lf 8053981268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007735) (lf 6272559594774731063308) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 8053686339) (lf 8707854102468317904964) (lf 12550643867)) (node (lf 106115557187765) (lf 100063074762796) (lf 106115557187765) (lf 106115557187765)) (node (lf 942181) (lf 12818104356) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 7748542315054057996300) (lf 3391773) (lf 3391773))) (node (node (lf 270365) (lf 810727103401459728) (lf 270365) (lf 270365)) (node (lf 127008023060679) (lf 6863008549512073887796) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722662957) (lf 122610311200824) (lf 62129722662957) (lf 62129722662957)) (node (lf 3227987) (lf 9002920916466635718676) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740205143286557491204) (lf 10939105304) (lf 1098981670956531750) (lf 9740205143286557491204)) (node (lf 92484965266054652776169490) (lf 864793387331960856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 50033618214931) (lf 1135012667535753280) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615675) (lf 103358119854088) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 990899676335603768) (lf 12013723795)) (node (lf 66524279136281) (lf 837755300651417628) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564376776) (lf 115461539381256) (lf 14564376776) (lf 14564376776)) (node (lf 1958111) (lf 909804095509135372) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736230924) (lf 13087211604) (lf 8117540281008563880010) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 963880277192015916) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 120959097602084) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 882786895388770324) (lf 3211559) (lf 3211559))) (node (node (lf 1466531) (lf 9298023783451228373008) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 864790092018352180) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927727) (lf 945863686705791044) (lf 7449927727) (lf 7449927727)) (node (lf 3514795) (lf 129749620146212) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 111055640920100) (lf 155659)) (node (lf 102816082649227) (lf 1134986279257047056) (lf 102816082649227) (lf 102816082649227)) (node (lf 5167996941) (lf 7379562420672666271798) (lf 5167996941) (lf 5167996941)) (node (lf 16577880275) (lf 1004423677276291154) (lf 16577880275) (lf 16577880275))) (node (node (lf 42334217707533) (lf 837759151358033948) (lf 7231970447087142141994) (lf 42334217707533)) (node (lf 33538661834789) (lf 7516815384) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158293) (lf 963880279473832008) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658419772) (lf 120952453529608) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 98966046916740) (lf 107214866874426) (lf 8117450201319434911804) (lf 98966046916740)) (node (lf 9224227824150620029082) (lf 981870486714220572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369947) (lf 1004423672578670604) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 8707628891700623392780) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 79172890460176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1597507) (lf 117655797940268) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 105014769418282) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 846758097833099284) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 10939293740) (lf 990899676335603748) (lf 872488965)) (node (lf 59927477723173) (lf 5100634136) (lf 59927477723173) (lf 59927477723173)) (node (lf 59929625468941) (lf 100063612108854) (lf 59929625468941) (lf 59929625468941)) (node (lf 112434676543674628493180980) (lf 765688905285599240) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3154239495) (lf 102265520603180) (lf 9003074050948594499626) (lf 3154239495)) (node (lf 103915996995733) (lf 819740897712635932) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 1135026961187029068) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664527037) (lf 1098986069003108360) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 48932092846101) (lf 963880284506996808) (lf 7748542345840383574084) (lf 48932092846101)) (node (lf 68723839311925) (lf 98961147199532) (lf 68723839311925) (lf 68723839311925)) (node (lf 16913244378) (lf 891817739512496148) (lf 16913244378) (lf 16913244378)) (node (lf 3293453) (lf 7969840193544191967244) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 79170474704912) (lf 1269903) (lf 1269903)) (node (lf 125357748953282) (lf 9297978763947629002798) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040960235) (lf 990896933328093234) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 9002857866071852417044) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 107212048007184) (lf 882798990016725030) (lf 2617319431)) (node (lf 131403384971407) (lf 98961147199512) (lf 131403384971407) (lf 131403384971407)) (node (lf 647185) (lf 1135009369000935482) (lf 647185) (lf 647185)) (node (lf 16577781943) (lf 1098959680723648520) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 107214061273134) (lf 9002983983354093436978) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 7084360458003596869660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401673) (lf 138546787582064) (lf 5973401673) (lf 5973401673)) (node (lf 2105595) (lf 7453151215494289850380) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 113262784577614) (lf 7969903275824812474438) (lf 12550627467)) (node (lf 139100906021045) (lf 102259682132012) (lf 139100906021045) (lf 139100906021045)) (node (lf 942187) (lf 122607492284452) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 9002920912068589207564) (lf 3522845) (lf 3522845))) (node (node (lf 4362346513) (lf 7379517363785671557136) (lf 4362346513) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 819754095744565300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792233005) (lf 882810542942093372) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408215) (lf 9002956945263654748180) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2885787659) (lf 105564055535640) (lf 1062958370958917670) (lf 2885787659)) (node (lf 102816619602099) (lf 105558217064472) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953375891) (lf 105560633147456) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599019) (lf 882798990016725000) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 927848737836482614) (lf 972888576092618808) (lf 14161436819)) (node (lf 66524816023577) (lf 7600923335263932383260) (lf 66524816023577) (lf 66524816023577)) (node (lf 1794139) (lf 122610311200776) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 1062926485121433612) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230797) (lf 119859854573658) (lf 9003002010946742485066) (lf 121506572230797)) (node (lf 516143) (lf 113254932774956) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 134153237332004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 1098959680723779604) (lf 3195179) (lf 3195179))) (node (node (lf 10773348927598900822020) (lf 9298059812248247402512) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564270277) (lf 900818889037381684) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 1004423676336767044) (lf 16040911055) (lf 16040911055)) (node (lf 3342691) (lf 846770192460890148) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 134148203675684) (lf 1204357)) (node (lf 837765199679471754) (lf 864776894657298456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625469003) (lf 864791191529979958) (lf 59929625469003) (lf 59929625469003)) (node (lf 16309182643) (lf 990910678095855704) (lf 16309182643) (lf 16309182643))) (node (node (lf 81000834017453136196747268) (lf 927848736091652124) (lf 8117414162626811232298) (lf 81000834017453136196747268)) (node (lf 64324987412517) (lf 113257214492696) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 113255335444556) (lf 64327403610181) (lf 64327403610181)) (node (lf 139105067245789) (lf 891816085010481160) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691192343) (lf 105564055633984) (lf 8707773033276978577468) (lf 3691192343)) (node (lf 35738222026805) (lf 981870488190664732) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398294557) (lf 105013292859412) (lf 51133398294557) (lf 51133398294557)) (node (lf 3318163) (lf 8707664920497642422284) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 7084252365015470014480) (lf 270351) (lf 270351)) (node (lf 680003) (lf 138546787581996) (lf 680003) (lf 680003)) (node (lf 1892551) (lf 972882534281707562) (lf 1892551) (lf 1892551)) (node (lf 3277117) (lf 945837291111645204) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409392645) (lf 734172510832263184) (lf 972888576092618788) (lf 1409392645)) (node (lf 11068532865973856059428) (lf 8053424152) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 113813078204559) (lf 864793390553235514) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135041812513980596) (lf 972854491231649800) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892722831) (lf 5100822572) (lf 1062947375842525234) (lf 13892722831)) (node (lf 103366241173652) (lf 85767007600668) (lf 103366241173652) (lf 103366241173652)) (node (lf 135804250415255) (lf 113257214541902) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345131196) (lf 990907372917112840) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269787) (lf 1135017068199903304) (lf 9002920942854914785348) (lf 1269787)) (node (lf 33538661785629) (lf 98963563118636) (lf 33538661785629) (lf 33538661785629)) (node (lf 16913244316) (lf 972882532805312532) (lf 16913244316) (lf 16913244316)) (node (lf 3178773) (lf 7305793435686459179020) (lf 3178773) (lf 3178773))) (node (node (lf 1564823) (lf 1134986279256424464) (lf 1564823) (lf 1564823)) (node (lf 125357547602052) (lf 95665565302830) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 105015977410616) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 7969876226739257507860) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 981891930814890000) (lf 1098976173398310950) (lf 4765048839)) (node (lf 1581201) (lf 837769590141796376) (lf 1581201) (lf 1581201)) (node (lf 630801) (lf 7600959383852160712768) (lf 630801) (lf 630801)) (node (lf 66528305946681) (lf 103358119837704) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570207763) (lf 1135014320159031342) (lf 909830483788398648) (lf 5570207763)) (node (lf 135252682399922) (lf 6863008536317934354460) (lf 135252682399922) (lf 135252682399922)) (node (lf 5973385289) (lf 12818104328) (lf 5973385289) (lf 5973385289)) (node (lf 2105535) (lf 9002677717688710758412) (lf 2105535) (lf 2105535))) (node (node (lf 33537050976269) (lf 113262784806990) (lf 9002956972751445442630) (lf 33537050976269)) (node (lf 139101174472861) (lf 1135009369000722476) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990885) (lf 122608163455012) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 8707836057283482812428) (lf 3522847) (lf 3522847))) (node (node (lf 12953329821) (lf 819734305072136208) (lf 12953329821) (lf 12953329821)) (node (lf 1646665) (lf 7379535397975390371892) (lf 1646665) (lf 1646665)) (node (lf 138554371817700) (lf 990896933999181884) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359067) (lf 8707854076080038838292) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10403029131) (lf 113262784528408) (lf 1098999263142838310) (lf 10403029131)) (node (lf 133603213631667) (lf 105561169854488) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089988771729391762) (lf 1135012667536113728) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315707) (lf 1062942977795899400) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004497941) (lf 1135007172595253302) (lf 990907372917112888) (lf 29139004497941)) (node (lf 33539064487979) (lf 864776898415689756) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 105012755988492) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 846753699786440716) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506840682645) (lf 138549404860528) (lf 9002984000946279481426) (lf 121506840682645)) (node (lf 1564847) (lf 7516815404) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 12818251814) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 972858889278373908) (lf 3457325) (lf 3457325))) (node (node (lf 56628003266567) (lf 79172890886160) (lf 56628003266567) (lf 56628003266567)) (node (lf 99740291233317385788735498) (lf 98964100186164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211053) (lf 972886383981690950) (lf 7584211053) (lf 7584211053)) (node (lf 3342701) (lf 972870983906312228) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 945859281344233508) (lf 1204359)) (node (lf 8633913991695749628042) (lf 85769423388696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315497029) (lf 900819988549009462) (lf 7315497029) (lf 7315497029)) (node (lf 68727597867093) (lf 1098997069152944216) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 702640716170477700) (lf 89620667564060) (lf 8707746001783609655338) (lf 702640716170477700)) (node (lf 64325524332597) (lf 8053751832) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995510293) (lf 117653516222540) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067049149) (lf 990895278289027080) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12282159239) (lf 107215269527616) (lf 9002983988851651575868) (lf 12282159239)) (node (lf 33539064504365) (lf 810743593928343596) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389369933) (lf 860285395295158292) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 909804095509299212) (lf 3211529) (lf 3211529))) (node (node (lf 516111) (lf 783705503087034384) (lf 516111) (lf 516111)) (node (lf 1728707) (lf 8043591159733843034158) (lf 1728707) (lf 1728707)) (node (lf 1876169) (lf 105015306289202) (lf 1876169) (lf 1876169)) (node (lf 3440961) (lf 1098959680723943444) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 810737552788455440) (lf 1098993765584617508) (lf 4630683653)) (node (lf 61026049810471) (lf 864786790262095896) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998018190) (lf 927843783054819386) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138554908639412) (lf 765693303332175880) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13892706439) (lf 119857706909740) (lf 9002857882564526833714) (lf 13892706439)) (node (lf 134153036538004) (lf 1134992876326191132) (lf 134153036538004) (lf 134153036538004)) (node (lf 9076798002144061571270) (lf 1135020364117442638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872510601273245884) (lf 1098997064119549960) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3959644171) (lf 119859854393420) (lf 9002956971651933814852) (lf 3959644171)) (node (lf 95507501207548606221221916) (lf 900819985864507436) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 761945) (lf 1062954525352886292) (lf 761945) (lf 761945)) (node (lf 3326229) (lf 8117450174931155845132) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627507527822) (lf 6715425569931664982032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 95665565368366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 115461539381304) (lf 15772246187) (lf 15772246187)) (node (lf 3195211) (lf 9002902902068126203924) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40133852274697) (lf 107212048367632) (lf 120952453529638) (lf 40133852274697)) (node (lf 32439150206995) (lf 927841584031383576) (lf 32439150206995) (lf 32439150206995)) (node (lf 7583899665) (lf 105558754033728) (lf 7583899665) (lf 7583899665)) (node (lf 13872528070710259286072) (lf 118753161674760) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10134659219) (lf 98966985932852) (lf 1098981670956531768) (lf 10134659219)) (node (lf 31339772813337) (lf 7084387479601361141788) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901705) (lf 105015977410568) (lf 8120901705) (lf 8120901705)) (node (lf 2056383) (lf 76969572335628) (lf 2056383) (lf 2056383))) (node (node (lf 85835946946058649289785356) (lf 119859854393428) (lf 9003074066341757288518) (lf 85835946946058649289785356)) (node (lf 9298023808194401697948) (lf 105560632983596) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1990887) (lf 115461539381284) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 765693303332306964) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 7600923328666862616592) (lf 319523) (lf 319523)) (node (lf 4899528713) (lf 864790089602433076) (lf 4899528713) (lf 4899528713)) (node (lf 16913375460) (lf 1099000917242314812) (lf 16913375460) (lf 16913375460)) (node (lf 3375457) (lf 3758407716) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624270987) (lf 10939727896) (lf 7231925411090868355114) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 109956800512024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369477) (lf 109958679593032) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072701) (lf 1062947375842476040) (lf 2072701) (lf 2072701))) (node (node (lf 83417800140907063963435012) (lf 900827140340645946) (lf 1098997064119550008) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 927827290380402716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 105012756152332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056881) (lf 765688906225369100) (lf 1056881) (lf 1056881))) (node (node (lf 103914386137229) (lf 79167790186512) (lf 9003002018643323879512) (lf 103914386137229)) (node (lf 11806492703664705601592) (lf 963883575726948396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1941733) (lf 111063492804646) (lf 1941733) (lf 1941733)) (node (lf 3162419) (lf 6936741465019331723284) (lf 3162419) (lf 3162419))) (node (node (lf 10847144912192639614982) (lf 927820695592353808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053962173398212802) (lf 98963563380788) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 972888583004946506) (lf 7852679251) (lf 7852679251)) (node (lf 3539313) (lf 97860293378084) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 90119) (lf 3342709) (lf 103358120001572) (lf 90119)) (node (lf 90067113590792198824411146) (lf 981863891120898064) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167996997) (lf 837769593765707830) (lf 5167996997) (lf 5167996997)) (node (lf 16846332147) (lf 972892981051457618) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 810737553593761820) (lf 990885382684344362) (lf 1155085)) (node (lf 31339638579237) (lf 5637767192) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995624981) (lf 109959216529480) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329366077) (lf 111055640920072) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 810733704834072708) (lf 102265520816186) (lf 7453367414664683094076) (lf 810733704834072708)) (node (lf 138001394393259) (lf 85769960652828) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 945860934504169484) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 7748398199865981878284) (lf 3162371) (lf 3162371))) (node (node (lf 8117288054694580748428) (lf 927820693310210064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17248559293) (lf 8053751852) (lf 17248559293) (lf 17248559293)) (node (lf 16443547845) (lf 129755190755366) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 6936777493816350752788) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335443) (lf 3441023) (lf 909834881834975268) (lf 1335443)) (node (lf 59927477723179) (lf 102258474057752) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625468997) (lf 927841586850152502) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727329169461) (lf 1099000919389798492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973579) (lf 107214463729708) (lf 8707836073776157229098) (lf 1140973579)) (node (lf 64325524299813) (lf 8053981208) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104419557713788950) (lf 117655797940300) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304224653501) (lf 945863679390810120) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31338296188949) (lf 927851487487967304) (lf 8117459212916736180292) (lf 31338296188949)) (node (lf 68723570860061) (lf 837768490630152236) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 1004406080929234964) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195149) (lf 1098955282677432332) (lf 3195149) (lf 3195149))) (node (node (lf 1564833) (lf 900799095143497744) (lf 1564833) (lf 1564833)) (node (lf 97926681079912863791333380) (lf 8043600166933097791534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960491) (lf 909832140035276850) (lf 7449960491) (lf 7449960491)) (node (lf 3178821) (lf 7969840197942238478356) (lf 3178821) (lf 3178821)))) (node (node (node (lf 107762072780933) (lf 878307490117713936) (lf 1099008059235991588) (lf 107762072780933)) (node (lf 11745452175) (lf 819754091852234776) (lf 11745452175) (lf 11745452175)) (node (lf 647241) (lf 981886979388637242) (lf 647241) (lf 647241)) (node (lf 16577880279) (lf 972858889278226440) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140957193) (lf 138551552344108) (lf 9002920932959310135346) (lf 1140957193)) (node (lf 65424767508503) (lf 783712104586002460) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 138546787516500) (lf 1777753) (lf 1777753)) (node (lf 1007727) (lf 666609714423037964) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 13087211596) (lf 9003002007648207601732) (lf 14698127515)) (node (lf 106115557187741) (lf 100063611633708) (lf 106115557187741) (lf 106115557187741)) (node (lf 827459) (lf 105014769303588) (lf 827459) (lf 827459)) (node (lf 3440925) (lf 7969903243938975268876) (lf 3440925) (lf 3440925))) (node (node (lf 2214797329) (lf 810727105280507920) (lf 2214797329) (lf 2214797329)) (node (lf 118210990497927) (lf 7084369478396991160372) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930637) (lf 129755190755384) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277139) (lf 7969939277134040809492) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9740205143287027277830) (lf 13086588952) (lf 972885277557686310) (lf 9740205143287027277830)) (node (lf 92487031319406406334308386) (lf 102259682131992) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438002440724053245970) (lf 927847083871420480) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332443) (lf 107756703236104) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161207443) (lf 900827140072210486) (lf 1062957271447273528) (lf 14161207443)) (node (lf 35737953542169) (lf 9297996768450533867548) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777878) (lf 118760074313736) (lf 1777878) (lf 1777878)) (node (lf 1958079) (lf 945832893064970252) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 138551552344148) (lf 8707836091368343273546) (lf 86322065875085)) (node (lf 532543) (lf 109958679560236) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 122610311200804) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 945837291111481364) (lf 3309863) (lf 3309863))) (node (node (lf 10773132750418740527108) (lf 900799095412162576) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973286921) (lf 864790092555223092) (lf 5973286921) (lf 5973286921)) (node (lf 7449731119) (lf 972885284470063172) (lf 7449731119) (lf 7449731119)) (node (lf 3539297) (lf 134148203528228) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 118753161838628) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 85764859985944) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458688581) (lf 864791189114060854) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880243) (lf 1062964973599031378) (lf 16577880243) (lf 16577880243))) (node (node (lf 42334217805837) (lf 864780749122306076) (lf 7305757423382114566186) (lf 42334217805837)) (node (lf 33538661834773) (lf 8053686296) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133264076869) (lf 981894677446475848) (lf 51133264076869) (lf 51133264076869)) (node (lf 114852675792889672658288700) (lf 129749620293640) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 810733704834072708) (lf 102265521111098) (lf 8707746011679214305340) (lf 810733704834072708)) (node (lf 9224227824150619963546) (lf 85769423847452) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869853) (lf 1062954524816015372) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 9002776796880513089548) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615890572) (lf 1134986279256260624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 565315) (lf 119854284357676) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 860290894329774122) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 882786895388934164) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 102265520676922) (lf 1062957271447273508) (lf 1409359877)) (node (lf 59926403915789) (lf 5637505048) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 7379562422871689527354) (lf 1695823) (lf 1695823)) (node (lf 139104664576181) (lf 76969572139016) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301985295) (lf 105564055535660) (lf 846774590507515954) (lf 5301985295)) (node (lf 134702859460787) (lf 837755296490553372) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804250415315) (lf 8053981260) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664395965) (lf 972886377069330440) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 48932092846089) (lf 981894683016511560) (lf 7969903274725300846660) (lf 48932092846089)) (node (lf 35738221912093) (lf 98961684070444) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832844956) (lf 909832138022010900) (lf 14832844956) (lf 14832844956)) (node (lf 3326221) (lf 8117414146134136815628) (lf 3326221) (lf 3326221))) (node (node (lf 1564827) (lf 981863889644126224) (lf 1564827) (lf 1564827)) (node (lf 109964384813188) (lf 837765195719196718) (lf 109964384813188) (lf 109964384813188)) (node (lf 16846266603) (lf 1004423675128807474) (lf 16846266603) (lf 16846266603)) (node (lf 3293509) (lf 7305793440084505690132) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 927831143100301328) (lf 891806189405683750) (lf 4764803079)) (node (lf 1071961176664260750) (lf 98961684070424) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583948817) (lf 102262635364410) (lf 7583948817) (lf 7583948817)) (node (lf 16577650871) (lf 93461307228168) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662170764) (lf 95665028186147) (lf 9003001997752602951730) (lf 87970662170764)) (node (lf 93696104730989123407757334) (lf 810733699934355484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901719) (lf 105012755791880) (lf 8120901719) (lf 8120901719)) (node (lf 2105591) (lf 7748299120674179547148) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 8707773038774536716358) (lf 14698373275)) (node (lf 139100906021021) (lf 102260219002924) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 12818251812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 7969939272735994298380) (lf 3359007) (lf 3359007))) (node (node (lf 270353) (lf 819734302119346192) (lf 270353) (lf 270353)) (node (lf 8486430125394151096454) (lf 819754096281436212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016382146554406048989228) (lf 909832140706365500) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424599) (lf 8117540251321749930004) (lf 3424599) (lf 3424599)))) (node (node (node (lf 5033271307) (lf 109964249595928) (lf 990910671452045350) (lf 5033271307)) (node (lf 100617462112403) (lf 927847081589604376) (lf 100617462112403) (lf 100617462112403)) (node (lf 133605092909203) (lf 105561170018368) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599003) (lf 891806189405683720) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 981891933365026870) (lf 990902974870536248) (lf 7748434236364146507923)) (node (lf 11511308769138242404404) (lf 864776895999770652) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 51133398278219) (lf 129755190755336) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067577) (lf 1098955282677268492) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730843) (lf 1135026965952036954) (lf 9003074068540780544074) (lf 121508719730843)) (node (lf 1581247) (lf 5637767212) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 134155384815652) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 81367618863124) (lf 3244331) (lf 3244331))) (node (node (lf 88255274414894044026257412) (lf 927820693310636048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118760746303684) (lf 927840484519936052) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911023) (lf 1062957277017636932) (lf 16040911023) (lf 16040911023)) (node (lf 3178861) (lf 882798990016725028) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 882808885621522468) (lf 1335429)) (node (lf 1053944579064422562) (lf 85767007469592) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458688525) (lf 864791192066850870) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224480056519836713138) (lf 1004423677678944344) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321394720907) (lf 107212853379100) (lf 8707709972986590625834) (lf 86321394720907)) (node (lf 64324987412501) (lf 113257751363608) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 981897974504865868) (lf 48933972254741) (lf 48933972254741)) (node (lf 139105067245757) (lf 909830483788398600) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838675991) (lf 927848738507571264) (lf 7969939299124273365052) (lf 5838675991)) (node (lf 35738222026797) (lf 85769960947740) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241820749) (lf 122605478903828) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 9002812825677532119052) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 702640711807500304) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 7084360467899201519662) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 990896932791222314) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 972858889278521364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 878287698908119056) (lf 990902974870536228) (lf 2483134469)) (node (lf 11068532865973856059404) (lf 138546786959384) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770998051014) (lf 864793391090106426) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554908754100) (lf 990868890009567240) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 11745222795) (lf 13086851116) (lf 1098976173398360114) (lf 11745222795)) (node (lf 134153036538034) (lf 85767544471580) (lf 134153036538034) (lf 134153036538034)) (node (lf 135804116164807) (lf 113257751412814) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345000124) (lf 1098993765584617480) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959660571) (lf 113262784528460) (lf 7969939303522319876164) (lf 3959660571)) (node (lf 68723570810925) (lf 1135006070465789996) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827035) (lf 1004421474092253204) (lf 1827035) (lf 1827035)) (node (lf 3195157) (lf 7453367388276404027404) (lf 3195157) (lf 3195157))) (node (node (lf 1826967) (lf 783705505100316688) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 963865983540953134) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 122608163455032) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 8117450179329202356244) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 89619862257680) (lf 103358120001574) (lf 13355835527)) (node (lf 12886327440) (lf 864791188308672536) (lf 12886327440) (lf 12886327440)) (node (lf 7583932433) (lf 900825486107148352) (lf 7583932433) (lf 7583932433)) (node (lf 13872528070710259515448) (lf 107756703219720) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3422740499) (lf 837768497676632116) (lf 945859281344233528) (lf 3422740499)) (node (lf 1107989974220161174) (lf 7084369465202851627036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901717) (lf 105014769303560) (lf 8120901717) (lf 8120901717)) (node (lf 2056439) (lf 76968364376076) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 113262784872526) (lf 8117540278809540624454) (lf 51129237020685)) (node (lf 139100905971869) (lf 900825483422728236) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876163) (lf 107764957872164) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 9002983962463372509196) (lf 3178789) (lf 3178789))) (node (node (lf 12953329809) (lf 837748701165731856) (lf 12953329809) (lf 12953329809)) (node (lf 4899528773) (lf 837768492375031860) (lf 4899528773) (lf 4899528773)) (node (lf 15906717924) (lf 1004423675799896124) (lf 15906717924) (lf 15906717924)) (node (lf 3391835) (lf 9003001981259928535060) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11476770955) (lf 10939432984) (lf 1099008059235991590) (lf 11476770955)) (node (lf 133603213598867) (lf 1135012667535654936) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089990970752647314) (lf 927851479636213832) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250203) (lf 97860293378056) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 1135014320695902262) (lf 1098993765584617528) (lf 46731190542357)) (node (lf 32439015923739) (lf 9298023790048298139676) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439131) (lf 122604942032908) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034801) (lf 882782497342275596) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638221) (lf 138551552344176) (lf 9003002015344788996178) (lf 103914654638221)) (node (lf 1581121) (lf 8053686316) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 105015977410598) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 1098959680723795988) (lf 3359023) (lf 3359023))) (node (node (lf 56628540137479) (lf 1134986279256686608) (lf 56628540137479) (lf 56628540137479)) (node (lf 129207314800843) (lf 1135006070465986612) (lf 129207314800843) (lf 129207314800843)) (node (lf 8657969261) (lf 1004421477447696454) (lf 8657969261) (lf 8657969261)) (node (lf 3285391) (lf 990885382684229668) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 972880879511109668) (lf 1597575)) (node (lf 33538124898341) (lf 85769960259608) (lf 33538124898341) (lf 33538124898341)) (node (lf 5167947789) (lf 900819989085880374) (lf 5167947789) (lf 5167947789)) (node (lf 68727597867061) (lf 1099000919121363032) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79174300680324) (lf 1134996726765027356) (lf 9002893906963499352106) (lf 79174300680324)) (node (lf 31339638464533) (lf 138546787287064) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045589) (lf 119852807913548) (lf 64327672045589) (lf 64327672045589)) (node (lf 141304224719085) (lf 1062952873400696840) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 105564055994432) (lf 8707854098070271393852) (lf 14429642887)) (node (lf 33539064504349) (lf 819750793317302316) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241755165) (lf 1004400583371014164) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 945832893065134092) (lf 3227913) (lf 3227913))) (node (node (lf 10551816850932691550222) (lf 810727101253910544) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1613893) (lf 9297969756748374245422) (lf 1613893) (lf 1613893)) (node (lf 15436906696) (lf 122607492333618) (lf 15436906696) (lf 15436906696)) (node (lf 3473729) (lf 7231970434992514236436) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 819744752043212816) (lf 990910671452045348) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 95662612267032) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8781650092016033906830) (lf 102262635069498) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 81367618715656) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 10939662380) (lf 8707746006181656166450) (lf 13892968591)) (node (lf 1499191) (lf 6641611578635998052380) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 117655261069396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056891) (lf 1062970465587003400) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 10939662412) (lf 8117540277710028996676) (lf 6107389979)) (node (lf 95509714830349899919687724) (lf 100060658843692) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1585337443753328672) (lf 1062972117538930708) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3424537) (lf 8707745985290935238668) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 7084360451406527102992) (lf 2214830105) (lf 2214830105)) (node (lf 118211393167559) (lf 1135002771931168814) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224444023324234301610) (lf 118760074313784) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244363) (lf 7748542319452104507412) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9739988966106397196292) (lf 1134996725959720976) (lf 129749620293670) (lf 9739988966106397196292)) (node (lf 63225878454323) (lf 100061195714584) (lf 63225878454323) (lf 63225878454323)) (node (lf 925713) (lf 981890277923455040) (lf 925713) (lf 925713)) (node (lf 13872528070710125068344) (lf 129749620129800) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10403094675) (lf 98966986162228) (lf 909834881834975288) (lf 10403094675)) (node (lf 66524279136309) (lf 7379535384781250838556) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973286937) (lf 107756703440904) (lf 5973286937) (lf 5973286937)) (node (lf 2023663) (lf 846753699786424332) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 10939662420) (lf 7969939306820854759498) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 105561169854508) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892547) (lf 122609640030244) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 801722100888141844) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 864770298930003984) (lf 352291) (lf 352291)) (node (lf 48933166964745) (lf 864790090139303988) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 891820491177246788) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 103358119854116) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11476885643) (lf 13087211544) (lf 9002812842170206535722) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 963880277192015896) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610195) (lf 109959216463944) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727732084845) (lf 1098976173398310920) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 83418980840614172431630340) (lf 102265520750650) (lf 1062970465587003448) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 85767544733724) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 860290892316508172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969217) (lf 6936741460621285212172) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572181645) (lf 810727101253746704) (lf 9003074076237361938520) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 113257214492716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2007269) (lf 115461539381286) (lf 2007269) (lf 2007269)) (node (lf 3227955) (lf 7969759133148945661972) (lf 3227955) (lf 3227955))) (node (node (lf 1400875) (lf 927820696129224720) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 98964100481076) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 1004421477716131914) (lf 7852679219) (lf 7852679219)) (node (lf 3178869) (lf 846774590507466788) (lf 3178869) (lf 3178869)))))))
set_option maxRecDepth 524288 in
private def p29133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13fa281c5370a05465e1cd9196a4970e74925523983c648e28e1c5392385063e0f2818ea3a70dcc8e95273808a469a938c57f0c6941ce0c0810aa0d704c43f0873f901e1cfa3a8c751033d3dd67ba8f7720e6125c835526f807a0ea23e8c7e50fa11e164078784a4db0ea43d78804a4d7091c03d8218a4d31cec40252678b0a0ed205dc0bb016e00aa1d4c38f07514996380853e93df114c4f75067a0ce11fc24c84951f65419e833848d09123ed2833cfc7094244da23ac39d08e93dd6932906709423dd2932c499092a3dca931c32f0a36491a3ebc1c3063204dc0af47cd891a44e20c9c6f909e6118c3ea87d7104620743ee87cd2452064c25352618df2135c28d8e49038a1f9c0af874d8f4a1d32923c1d1248d13ce09f866908c613ca92fc6710615497626b80f71f123e9c17a8f7ea4b71f84406c80f101939260e2851b0a7d38de92d8e3702b2056c7144e379c92055471b525b9c8238c40ab8e9ca4b310442158f4ca4af3eec8a18481227949567eb9147091645da5a9c6cf0dae1aca23ac61508e92aee5a98af515ca0c5c55d52539f5a4464245911088eb03b423a52478e0214fc8fe838096a7491c5af831916a5494602091ba861b0dc4186524f81c611da926c53909cd492e29b853908e109a60f08268a49312042458ea8a48f0c8c1978c36a48b0e7407184749d7319c41864eb5a48a3ad42408eb8a48b124c2438eb2a4871c0c1c55241873a11d2390c7db0e41464637186e1232144ae8958431226948fe2c686010596153c0fe87190fd90c3e1b8830ea47b0dc4338830ea47705140c552398b7a020c10d4be78dde187c347420783be01b410345ef8bde17ac2b64bcf83be01b4105476b84521daa52bca57025e04ac7634a579e4204a47684a538846107c2069130948f295c5238a53178e0bb45e74a5385c20b945f34a4794ae294c52382e3149148de01c9230a46b0dc4303860b061548ce0ef8071041548c62b983aa8ed710ac2b985a5071e077c036803904161dac1d547af8fb61eba917c0d500760aac24691c5238203fa39dc7db0e7548b62c186ad0c691cf63cb873ca45703ec0af522989ae14fa913c7030d7148962f1836d0152090a911c38f083a15cc1d3522180da47b290fc5710d0e174290ec12f02563e3a3bec8150ef9486e05a80cea43348642bc85752291486681785712061485e0768478859b0dac16647a98e3a1ea28fdc36723f5485601983a6a42701e41ff5211828e050c1ff520f8a7217740158141037927be22f844b13dd1dde4118776a41b069c0dc80cea4171f7c3a2c81d0e894826336866b0ad902962da85f28143028400980a4a40f01e420052058cde14ac35c443b8a7602fc21d520380f2100a900c57d23ff16c42eb51fd8f421f8e3f287e2a3f707441c151f98082037c01543b1808a0ec20c7c61501da09f20c6c18d0342063a8fbc2970942034c08043bd8b1e01541de51f583d6473603188178eb21c7640b871c8e2b1c548e651cf854e08b40f747158b02438c2be90fb083a1d7c38a87af0b02438c1c7900f007e15bc8e751d981c247d28e6c58121c6403c01f81db0afe43f42be90fb0ade15642a981eb03da088c8e691d8a3eb01040be8106a3e7060c05151f18fe21d6a8f7c685085a17428f6c02d084a47ae0638092a3d31c243d351e78d620d7a8f2c685093e18b28f1c1db006e08bc0f751e183b60a9c10f81eea3bf169411485cea3bb1eac3f8c8090fe14766116829523b242128edc2a723a31a1c316476ba3a21daa8ecc21b21b20c0485951cfa39e0e9a8ebc7af0e2a47563af81ea8e231c44401862ca3a7193c09082d68f771eec8e8c8150f4d473e1f18e8aa39b088c117908500ee3c828e5c17f021147262bb803d09420eaa8e3c48d01aa04028e2c579055607ba8e1c64f024213028e0c75d0e731fdc39c51bf80860ec28dec65d02231d043f288108217044400a810aa37701dc04d51b7873646da8dcc5a3082a17428dbc5bd010610021d9c39707da0eca8dac1070042037c066809a81bf037c06e81bc887717c421d46bd844e3fda1d7c397075d1aee35d86cd0d7946ce02c802aa33b0794158919c8ed314ec21d47198e321da28d8c7670f6f1f6c3db51af902a1eea3d9c39707691c2638487b2a34f0e5c8d347c7902a1daa3dec021021d1c3638687bc8f6b1c443e347818e221e02386c70d0f6946b61cb83b2a35717448d4c7bb102a1fba8d3c58707691db6070810e8ecb1d9440b876c8ec720543b1477f8efe1dbe404876ea34b038c08747338ff61cca2eec11b023e00aa2ecc5dd0aa617628d1c11d023200aa531c66f028e14020cec19d0332199417f86910f1a208c40c438186ce0e0231ec089019118de31e85550c6d295e53191a305d60b7c52b51a394c6305c16e8a7494c70ba416d82e714c5468626c84d709922a8a8cfc31d18654676070860b04f9466e0d181ab0315466654784d1194d465e0a18147080546568ca90f10856437a8cac4190826439a8c9c42b220d46460b481750379463e0d281ad0315463624d848321ed07ae0ed81eaa31746348c5918f204a0a1c85e518da31a0a7414282992009463e14582a11ffd462e8c5918da31a0a441538ffca31b405414690b6a317401c857829521b9279e22f89e6a31311544f5518780860ed28c2c041021d460e23e848f1f91) (ReplayFast.packedGroup 6 0x27fa97fc5f1017e10f2918d2ff24614c3621d80bf0be248e41275231a4624b1c97d530b808a0432984c2ff26060e02983c1d1260b080418b8669027e48bc17f93038f1e1e6a97ed2ef195d48c691892ff25fa4aa4980c0770ee94bfe12992eca5fb170497b92fb84ae4be60ea835524854bde0438255195e30fc5da8c630ee22dda918c5c125da074c90d8087012e094c12a87752552114c6398b911782313c0e88317040248bc91882368eeb16cc10c47718bc60c5c10082370ee21dd43bb879f0416065491f52a9869e4aa297ac1d1245d4bce14a908aa5e3080418b82370ee21dd43bb879f04161b0c1c052ef88a6116463f52eda5d2282422989f4a5d7051475c52e988aa117c65752e78c1618e2972c79904854b8e09c851524554b7696e814b04f14b8602681fca5bb063c96e827aa5bf16ec10d52d1a5a2057a96ec6130a014b6e08c82d2a5ab14640e592d4a5b3038413c52d78242130a96ac4d923cb14fc8f2868e833b08040ce52d3873a0e6c27f52cf8402489496782fea5a31d2c3c852cf8f1e1de2966c1ad0a054b2e04992c98e5e1ec2963c1d324354b1636e86b8a587463c06752c18e7e1e7412152bf8b7a1da295ec59907a14aee1298218a573154c2b18638a56f15fc31c52b587020584959c74b0f414ac632283a8a41f026490752af8282050c0154133822a04ca956c14703154aae3049244a553051491e52a78d9e1b5c35c52a58ba21cbc3fa52a38c8e1baa307c60f0dd54a862f3820aa53f17fc2a7529d8cf20c3a94dc13706320582946c3332519022e193808aa53304dc33282fea52f16cc10b52958dea0e0434888030f354a4e10082fe97ff48fc3cf87f90bf12fd65ff845317e94a4602183ae905307b4322c7610f61179633d85048117199409b83690a421bcc0e287dd0fbe1e343a2880305fe0bf40af81610d221a3c414806d0b4a17fc069808b0b9e1fbc3e3877d0a9e082413486450bca1fa204ec041013909de33a814904ee0c423eac7d50e851d363a6881ea51f3c2411790a6a46f1ddc3c6923704154a3637a8380a517051c2815289835a033a943c575250b08bc8f19283a3e217420cec6650d22067440c877704154a060a7867b0a0549fe1df8438a4fb03dc0af527b877e10f436f84c2a4af070c91fc6ff070148de36382fea4631dd43cf522f8e020e02914d20b02c1488600d821aa42b04dc0b051f780f2028a3fec7970ff947d638387a6a3df1d043d051e590061f7a3a9c7130ea547860cf87eca3b70fa426151c58de646d6290853e905703b430a827e846b1dcc11a48298d1e15c43484827808246d20c9c641032520960ee923e904700c48fa481da0ce495a40dc6f9245120562b891e4901f15e48ed48098ae247ba31ec1c10c791fee2159236876b0e6c1da47e583b648ba3edc38f24611e961c792148f4708a491043f5807647121c1c57923c10d9e01e91f684cb078413241e783b6079a121c3670705082e1b6824283bf077c105420983be08221b5c39307e90b3e1b582ce83fb07740fe41fb83ba07ea0fcc1dd03f109161b68244847f0db411f43f187260fc2120c36d048107b60ed81ec83d3076c0f441ef83b607ba135c1e104d5099e0f0826686ff0d9c1bf437d86ce0df21bdc36706f50e9e1c783a6874b0e3c1d243ab871e0eaa233c39508cd0eee1c883ba8e9f1e943a747978f4a1e8a3c9c7a50f251e263d28788833f1f940cf474b8fca1d2a3a0c7e50e81003e3cb800e8ec31e5c3b0472f8f2e1cba391c7970e451c4e3ed87128e5b1f6c39647c98fb61f223fcc7fb0ff11dd63fd87748f9f203c3e74803903a206a3c7c81d0f1d1dce40e87728fd3208c3f4471790461c5a3eac8230fa91e36411878c8f07208c3c147f78fee200a3cac7f70f291e2e3fb878a8f7f20243df472990121ca22a7c8150a9d1c1e40a87068f8720543e146cb90561b2a410c8250d951fb641486ca8fd7209c36547e990421b2a2a7c7e90a9d1d563f6854e8ea71fac2a7419f8ea6067a3a7c755033d1c5e3a7819e801f1c5c00747138e26003a387c70f001d1c2e385800e8e0f1c1c00751cf83b615c48e75279808a1eca17dc36905f50bf61b482fc85ff0da417f43f387260fca234c39508d1460e24b9182a4d7078c9355267872e499a932c1d124c9497e1b8925ea4870dbc9215187872e461a75cc3711d71493e1ce924ea3f71c048fd52338b5648ca908c39b2421484e1cd9212a42f185490b52038736480a8e4c38f2391478e2ba91e2a40f0e6c90343bd87220ef21d8c397076146fe1cb91bea4ef16041d94a638a56298a127c375049d10fe29d843e842b078c10a421983c6086210bc1e3042d49d61cd918689fb14dc27e43ad872e0eb2202c39b08090ffe1cd83fe87fb0e6c1fe44398a7610e221bc53b086d10f629d843c85ab0dcc16a42d986e60b62238c39d08e10c461b8831086170dc4185430986e20c2210dc1e3043509e60f2827884fb079413e4479873a11e2239c39d08e50f461cc83d0898b14e426244c38a72130a260c53909810b4e1b982d285af0dcc16b428183ca0a0213dc1e504f509fe0f2827e843b078c10e43d387320f4a1e7c399079d0f2e1cc83ca879b0e641e6440187361002201c39b080511de1ce8476897b14e425e44bf8a7212fa1c5c36f0715141629b85048a0314dc28044ff8a6e)) (q (ReplayFast.packedGroup 6 0x34041108d90a78b00c40f553c38e5a47b2386c70d07e14f063049240876715fc1d953bf8d1633e29dec3731b9246746ce53bb83da19141d353b982fa028a62ccc0d05ca31629dbc0d506e20dcc9a782810c16384a9dac0d301aa352c9a78d5ca76701b40378d9126fa37829d8c03307521ea403153af85ca0bb459d53ad83020d7a9d5c55b0ba54e6e2c1939aa75315442ad85d6a74f0dc41b993a581c20a029d1c11102614e86344862ca73f16c4903539d8d564e6e31993998ac6176a9cbc48b094212746ae8d6d1aca18249cac58327271aac3195391809e01929c7c03b025247e29c6c5630c694e2e3569326a713004400e810ca70f4ac40f65385809e04a403253838f5e0ea299ac37106e637cc99a8da4a70301dc10e537f80da024a9bec37106ea4dee2de808304394dde3e887eca6bb360c0758a88a6af1cec080533b8b560fc298bca8f1aff35fc61152e5a48200543d951998e0e36263ab81ec9b07128c26791989b031e0c9724d7f85c20b946314d7b8e221d726bcc81700c935de40b81ea9ae7260417189829a8b1c4c3af4d198b62480a66acd731a3233546bc80450f6633542c08d7899f315d40f791f12371335667c8d830836351401f857b19f2360c6b98d19262e0a0c9ab848f0906126c6c08d7f1b120acc3048d77263a4cec6bd81ef0ebe1ebc1d383d919a94d5e6a2803f0af64c5c1418d7d90520eaa6b8c76103d933e66a29317050635c49ae8d790af600fc0f7875f0f5e4d5c9ae8d791ae6346420f840719f235f49b9c04102fe47da9aecd731aea34629acc7570ebe1d6c8d7872d0fe20fc4049844f0b9d4d5e1d383e319a94d4609780649aeb160493c4d739ae635d49ab8d889b0f13d49014d759ae64d646a2803b262e0a0c6ba8d871b064dcc3af873b0a3603f26c3c57f1ae603c498b8d871af2122c6bf934f056a1abc9ae532b80e216ac1f94d879b0e1d7c3908d751a8a00ec9b58cf919aa4cac1d6529980de47b26bad3511ae935ce66a8d4500764d6498b82831ae6360c9bb8d879ae235140ed83f526e636226b8cd4506e20dbc99d92991aee35c411182211b0e33e49bcc6b1268b060c1af4d739a8a00ec98b828326f236242bc81ed26f236246b98d450af24d6401d931705061d7c3ae873b0fee4d129bcd3591a8a00ec98b828319aa4dcc9bbc75f0e7603fc0948d74a6e7351401d931705064dcc9178d450aea361c99d8d7726eb1ab42ec53739a8a4c5c14181eca68b0404316867d26894dc60c1837106de4dbe357835ea6db0dc41ba85b324ce004c10e536b8b0e461a9b4c32716914d9e3ae87f70c514d961b9837506de4d8e5d182e514794a666a2933f26724a629a2c15106e20dbc0ac9344a6c30fb41d6535f883a17429aec57f091635fc9adc6090c654d161af8d769ae717fc9a28d72a6b303540698d7f269e35ca9abc499094236046bc935587da4d4e2c083aca6a304a466a534f86e20dcc9a6c0ed0c2a0a029a5c5b10ba54d262c083ed237d4d1e2c09186a68b0dc41b985fb0bfa0a040768d7ea4ef011493b534385ca29da997c1e7265e024a3bfc003000a077c3bf826aa6773514116821f26754d0663982e518294cfe1b8837526494cf65af82e1168d4cee6c38d7126730dc41ba9296a66f05f41ac53358c1609ea999c06d01294cc617a85a5179d4cbe394875aa30b05fc8c2532d8c121aac31d532b87aa031c0345329830a05545668acb06362b4a993c37106de0d6a992c07704294c8e01d80ff264347040f6531f86ea0dbc12b531d895a491298dc4ad07d64c662ca83d09793038c0864a4b9792292c1708bdaa62f0dcc1b78a471ae94c160f7862b25ef1fdc3ae52999b0e08bc67c4c8d8c12493a4f5c4d3191927a64f5845f089627a24f5c9eb089a320a918c46f0989183e309860e8d231994348522f8076079a914c0310af20a848fcc065102e07b28d9c1bd01ce46ca8f2c14f0cf61402843c6f323c9332e05880b3005532ae09b866505f9329e19d82012531323608b8641094d321e3b08754987f15ec1d447898f121f9a5dad1a3005609bc16b4a7f80ee078c8fc45c5a45214fa167c2e5022a190c16744d58b8a2a7426a8a82899b29fc26f84cc954704842624a7f954632342708a7e9547133c2688a82899b13742668aa29627190432c40eb89c24662073c0eb01ce06f250dc4cf143529f62e585c71729251e4a3851d0a42285a4a3ca910a3e28824a2c4df09b2321a2e2c4dd09ae29f22e1c51d0a3e145c58944ab86e205140de4133828a0c3a02ec05d02650ede28c84d9248d0bee37e85c90cc61434348419b83364bb2120c1d52485066e0e9819b12e225cc5c893130a7602d4129825517824b1c63980870132025c0e88caf257e4aa46278201062e4c149178ccb0f3614ac0a38773046e10846cb9095037a0d5c8d18a47210d066e0e99231262a14ec05a825304aa4b1c0438099012e114c4a28947176a318c4a18b7725fa178c0e892bf25524bdc61f85c30b8a080418b9305245e32ac3ce87990f36298c0a387cf0eee1e343b984610482082c11980510332066c17d8825076e10f436886e7240a06f41ab817d17ea468c52382931ef50ede1db83bf0956329a95fc2190bd24afa918d231262b4c4c229844b19354c4e65d8441195d4c460e88799245d4c3e9878a09089a32ea987c45f0896) (ReplayFast.packedGroup 6 0x2b54141828505160a246a98d6d1a2a05f41ae8c030d5e35742418d6495ab352c66a82c115aa0bb49b2837306de0dc4600933f167608046a34ad59772010440a8d4b19aa0b0456a8d6d0912126c6ae8d6501c6472a5c1c37106de0d7a56acc031aba120c6b2817f170618dc1598d5315aa0bd46a38e131867154c2b1863295ab0dc41b9836f1802302c1998ad497070dc41b986af1aa64cfc5c18d4695930dc41b9836f178a2f1c18c8ac8980701046b486dd0daa06bc071860908ee300c6b2850326fa351c61986b90566311e0be91a498670dc41b986370566354c34582f51815300e30480e308ee01046b4817f09ea043c6ad82b30822300c6a94c138afe18ca601c37106e60dbc56c8c0f0632300a5dccd4b19aa0b041b883731a2a122c250849d1aba35b46b2860917721abc6a982b5178a18e417a85531c26351a5dcc37106de18dc9a282b4902b352c40a8bb9272e34525dccd4b06e20dbc0208bb91ada122424d8d5d1aca05fc8d291e7056d2ee666a82c10b062ee46ae8483273a35925dcc583279a351c1b883730c1218cc3568d5317070bd452a4815a79a351c66a82c106e20dcc1b782ed26ca30041008b3a8f93352c66a82c106e60dbc3e48c1305da30aa3e4ccd505820dcc52f46e98a9609a22a3c37106e64d3c66885471aae33d46ae86e905061f246b682b10c160abc68a8281276e122c00a8021102a026c66a80c323a2334a40ac8150b06345401e81a7035e05440c481010d561ce43d683ab0bb616c42038d5a902b34546a9933f1a8e35a42d28227083a00f41b8836f07561ec43d5873d0fe204042e88333064e30ca3e4ccd1269e35742fe854719ea1ba41418d5709121f249d38d1506e20dcc140801501a2008401e8d71102a35a468c84ed08d21f2c39e8bb8902b33449a78d5d0bfa151c67a86e90506355c24487c9274e34541b88373050200540688021188e18b433e836f1a1e20545c14d719aba12246ad8d710f5a101c8e44d71807a1ce45dc4c47807a1224402873b177304040a880a28f931f246b487f38ac615542eb47c98ac6384c6a3934f1aba12242d287c9000a4ed468a82ad1aa61a1c11387f310031ebc20e83aa8f93158c7098d470b4a4d3c6ae84890bfa0a0c5dc8d15055a354c34382270c5a1fcc40087c90fe211a46b8921e9773158c9a78d5d091217f41418c47100a18b433e8bb8988f17f46de4bb986e20dbc34386851707354c39ad3451ac91ba69a7837106e60dd41b7827925b209ec00a80d10042158c305821d1a8e1cd41ad8d5d1aae345424586dd06e21ba436a837506de0d640c18a631aca1acc68c8d5b09de311c5dc820117051fce3f9935e9b7b122c3e487af08d247246b8c4ed0822480c6ad47359ada35746ab8d15091600f42fd8d53055235c439a93811ad135c633e862d100a028c39d8151238d1cd6250803d06e20dbc15486871a1e2f645f4880506324d5a2b7c76303f5151e66885470aee355a2a3ccd1269e0dc41b98d571ada182c140827b056203446ae8d15091600f42b9856f0a8a151c66a81dd06e20dcc305827b05060abc6a98cf51ad24f346a38d710e6a1f0c23484ed1a32356c0388707009a334a6b8c10102b24e4c6b24cd1a69e0964668856f0af615e42ba8d011bca4cd46f98def05060abc158860b279a36e46e68d291b2200ec9db821f245e1d7c39d8d71090e4e4c6f54d7181fe04a46704cd199a24c7a683c0150042027a678c5a50b9d339600d809e99a335c4683934f19ca34cc9e7934f1a660dc41b9860b04f60abc69293bd0afe030c66a84831a7218cc3558d3d045a334402683e31045339666a8dbd018635c401f934f053e07b43af875d0e761c843fb8e0f27a64f5c678848b19c933c666a803f01860a7c0f6875f0e42383c39d8cf0a76f03449db4cf1853e00fc9a7837106e6339467880d50c160404140815127b700549ecc02101454f5e9a784a119ca03542fe80ff0c560dcc1b793d585ca0bb460953d399aa00fc061829f03da1d7c3908e0f199d36f66b88d0701864d3c6908cd51b7a336c24591d0a79f350424493bd8186335466891d1809a0f8c9d84d719a0e34a498f80c304b235c401d8cd51b7207b43af872119c2383e026812900bd35c614182ab2669343e24685fd23a1341e9a7837106e646749d392d90bf6158c14182ad1a0e34046f28df31b72373470983951b22087c0f487570ebe1d7439087f719c200c498f8cd5009a1d8c1b883730186017c6878d7105c20bb459c831b0c5135c666a81dd06e20dcc1b78b3b1692344e0f982050a9d343e66a837506de07e41708b209a0f0dcc1b892d9050600fc6838d71100d341e1b9837125b20ab414193a70aaa158c2fd919d269e383c6838d1319fe1224316880f0cfa176c6874a3b85c60bb451d53818aaa4e62709c37106ea4e02707c37306e24b641568283274e15542b185fb01c246749a793bd279e384c24486291ba219f434385db1c1d384e9e780411c26120c8e58e24a79f00fc0f6875f0f5e0ea431583e319e14ef601f837306e24b6414193a70aaa15748ce934f19aa0dbc0f6875f0e421ebc9e983a9074e4ef49e7804d00c6019417282ed08ae30529e9c3d50b3d4f460268064a79f33942448cf0a77b4d3c12c93bd091236f29e6c37106ea16cc9c053cb845e07aa404c5a510114f268f885cea78f))) (q (q (ReplayFast.packedGroup 6 0x35c60378419012535b629681470a6935060a385049a7b001c8f64d398df64782699c30104fd34be1a7827e9a3b01bc2d18d1c8a67054429948058552343c0aa88050e76471a696c5a504522f3a690c6710d69347620c83f09a371b5c3678cfd8c621ad2551c64f15452c8e01f81ee8f0301bc2d1841923560fc23bfc037006238ca3a3c0db051a09ac3a381ee8a8b1dfc2a281e90eae1f1c3be8b228eff099c3bf87810eba079a67dc2b125cd33ce02093d9021d33663a381ec97970acc1b8836f03022f2a667c609180b13d49274b2384ce09942a6800d03bd2b262bd803f03d90dae1b8836f26f1080e39a85471592080c6d28d2900760a4c069836b100237cc591875703da15d49ba8dee964733543b1877d04d2152c0fe804d19c120062bc85ff03da09a43a3c77d0ead0dae2a383679b4a3354131c2c11b71080e56487350a8e335401f857b040633ec679829301a633f416081ed0eae1d8c3be82690a9607f40268cce84070dc41b7820306ce347424e84a11b5a098c6d94367840615ec01f836706d6127424d84831a8234cc2bf86090c7218cc141867d0d5a34f411185a5084e4a0c0f6436b84060d9c1898cd506e20dcc1b7836b091612843a38e251c1615fc30486390c660d5c3568dc31c420b041118b3916762ab45a382f703861bec95a474783064dc41b8836f05720d621b5cd3926e220046a084951a6a1224699857b007e33540f687470eae15242c4858f235e34b41f584ad07960f44217801d08e613b427a8d2f00e20daa3a3c57b007e0e3c66a81dd0bfe0a5424481ed1a661d5c2a785a10b56361c6974367a67e0dc41b78d1b093a12846cb8d9b04c7060c9b74203a67e080c68d933f1b16363406982930af600fc0f6875f0e7603fc0948cd6840715ec01f8263040634746d982ab03da1d7c9c183e319b1080e131820310020c4c1b3826319aa30141608dc886cf15ec01f8cd503da17fc06987570ebe1d743be873b0f5e1fdc134826b06ce03fc1d483ab0c5a18ac16082cb05ee06fc27185290dde058432e880d0e8d080e4008d211a5e080c11192011a79080e6028cd506e20dd45a78b2304c2080c6b84d218af600fc1b8836f1a420eac208840f1a7a4de469c4d218af600fc4144801852a0a4c6a0426384c6200468e8cd5180a0b0469048018af600fc66a837106de20046b6829301a630141608dc70d5a0d7c0a881830202370c39c840f0f5a0eaa6b8c57b007e0e3c0ee81f1233130161b8837306ea30145d28201168135b62bd803f06e20dbc6d886ad06b60d7c14181831b5a103c6be48018af600fc111841107561ec43b081ef05060a4c67f8d6c84c7098c2bd803f1b4e34bc14980d31ae2380c11188009ae315ec01f837106de1ab46c7426384c635c469e8db10af600fc14981ed01a61d7c39d80ff1b8e04a46774d8f86be054499081009ae31ab467a42638af600fc11182631a3a2f1c3ab875f0f861ebc1d584271a72060c357853309da13d46998b9b81b62e6a5e3c57b007e07aa131c2230af600fc1c78bc719fe35b414981ef04c61d5a6b6c57b007e36b42138d25a3ae0eaa67fc37106de060c5e5c6af06b92f1e111857b007e0a0c400c1ef10021d7a5cdc60308d12b2639a8547159236846e68d2519fe00fc2bd829303da1d7c3d78bc71bb22e6c20e87da97372e6c99f8d8e973734945e38dd9007e15ec6d0829303da1d6c3f882230b4a4d7c33e82b50942376c2458dd10c1249c2131ccd503ba0dc41b9837517962f5c5cd82631a252f1e692803f0af63684069829303da1d5c3af87af19ba4f346c7838f19aa0774026870700e2373c2d88bc707c60ea25e3c48b093a37446c38dd495931cd42a381a7035e2f1c67d8185051a0ad45644d698822168c2e84d6599aa07741b883751ac92b2666a8ac9058233f26b2c1f303e21d5438385a100d608726adc37106de2c9c594831915552f1e39a8547178e0ad46b2821f1ab535962a38da5051a0dc499f8c171b21357616082f09ab74cfc6c84d47825601925e3c2b5178d33d62c1934a988f1d7c3d783aa978f0dc45e38c471a3a0a345eb82f519e9311e1b8836f054a2f5c5ef8317165d2f1e5e38d1d094236cc24e8dad054a15ec01f81ed0eb61fc4623821f0c6e19f43558db11a2b16949af4c47a67e362a5e3ccd506e20dcc1b7828d188e33d424584a1093a34541608bc69a2b351c2bd803f06e20dbc68a8dc7045a168c20881ef0eb61fc42e88b2706362ca26a3d3cd1b36364c6cb8583265934566c6937d1b7533d699f8d1a988f0a341b8821f182f0bd45934c0b8f2e204a39ac5471aae1cd46a74c038df619645dcc8130f2e090a56ac6fb04851f261998b548e6b33d439a87c8902b0acc1ae473595aa20541b8836f1772345424e873497730dc41b7817d06bd2b5640a8d4b19aa0b041b8837306de354c99f8d4705ea300460583311671205640a8d4b19aa0b041b8837306de2b546a98c03056a2ee46ae8c09182e120c18c8d6502fe2b6a601c28519aa0b041b8837306de2f1e5e28bc7062e2c925dccd531a960dc41b982b5056e302460182f5279a351a56acad51aba311c14183571ab60acc5dc4d5b8572334e0208cd181c60422623cad51aba0dc41b78c471aca060c1ac4c47893a34540208c4695ab12242418d6d0d5e359240acd4b19aa0b041b8836f102a) (ReplayFast.packedGroup 6 0x524e0a7814908ed524609082d88adf15bc3ab548d807e52326e7c58f1b9d523e2708b8ca8cb03a4a32548da3ae50926ddc0371b764dfaa45d06907b241b2a44c3010571058e0b1819102c933f636c86d119f9521e0cb815ea90b0aac250934499932a9c2688cc8937b2fec22689c6930352144de897f05be26024dec2e505d626f2a42c9d517ea0b744c65483a9062fd45e682e514a1520ea4182eb05be2982a41cc2d05ba2a9aa40ca7305d631caa3fd00907c6394a81cd02f1dda104c81c543ba87640bc20f8eeca8fb32842e48ca4a8f717242e58c80a8f351e41f383e11cad51e672e83e3205551dea339475954e1364662547398c21104633547189b231baa37c14f06215126a249039205e103c82251bd89c2262a02ec643237a0172a36c04d288927f64fe844113e551ae2268c66a8d30724707ce0f06fd519e27084d7153512ce02c84b307a15196181827e928b137c2708c9089ab251426a54638e7e1e1440682cd02620a5c32c54558e36018a5a3d455168e0b6c5af5461899e28c25c6ca3509a22e32a26c4110f491d96020944c83f71d940fd545f8ece1edc1de545d96d20bb45ab545b970e0bb45ad545985c62892a2bc02f1cad515616f82e91675514e26e8a2aa8a3038413e5265830602828fed26523fa0df2a27cb2f1712187c5c3544d82fa041c010809a956f03e455b544b8c861972a24d449205a105481354498822109c81b544580665112a23c44d16fd511603194438f521e92a20c14506192d56a20832d062a2d52a20cb4906422d82a1fcf2b08223ca2a1ed43d204e1064770543d88561044772543b883a1094770543988263cc2a1bc077013d50d60bf8cf2a8672de45a6831b16b12e563138623172950c68a4916f08263d6aa17c1d3030950b611c81fa820304040068094a85701fc10c49919322268c19389b48e8f180c3a34dc78816371aa0bc647282d4f3603693cc9ba300f46e84d0f8552343a400c2951001380e3778e02900b15c4402538f853e4e3a96ac6f325a901760e3805c8327133c0c9541b892a506aa09c59128254d162bd9344a79700dc9e5535780724d5a6d3c0351b4d49a601c92689ad315cc6b45331844e4cc24a2c4e1128950962bd9424a83f08a4a0f5429823a0b62a13c32f24ad1dfe01f877ea463191c9184cab864e32aa120c35104814a360e1928c8ff70e3c3fd43f583b60fd21bec70106f9298e29b8a62a84b00fc1d35423808647daa10c57b093a4d128e3c48d238d507e036941d8b4a0822a0dc57707ca0ea2a0cc4f50805505e2b585690bba00ac1e384c2a587074c96152d78c9e4b5aa08c5910b261baa6aec2871ab9380e26b8e02859b190c16649e9a82227a2a0ac1470a01449614f82a31cc13abe75783e307ba4492757ceaf07ae3aa2a09c5ad0afa15b2a08c45b08b2111c4fe540f80ae06f2a06c45b08b211444f9540b821a061aa04c1d3016606f2a03c60f04fd501629d80b50379500e0e481309b07360c2708a889627133c5894aef89b2146c7e74a4995de29245ef80f514e1292607d80f714912bbe50a8acd01f22bbaa00c5bd010614ac20153ff8bd215b29fec60b0c6513ee04084fb08054d1601f9344a7f701dc10d53f98ce209b41a6830d03560b4a9fbc1d507154fd60e2815ea537070c94d4b138df22c4a8e3c03b0556471a9f9c5ff04d14fc670984251c454fbe0be9250a7db1c8c03153e985664f9a9ccc5830b664fa2916c583245a1ab49cc53eb996a11345015385805e4e129f4c6ad0ba9388601d8e209ba3122c9ab41e18efa07842a7826b0b4237429f3c17d02154f9607093e3808204329c3c03f270d4f8603b82189b474f8414382991b454f866db828d1b3d4f7e39187b8a7bb101c70051f9806201348fc53d98b0a46fa9ebc5370a76484a9e9c2e7026247bc1bf53cf8042004c08453cd844a056c04a53bd809a208a9dbc7b10e5e4dfa9dac43124954eae3be8266a643060429b93209c4b14dc712539d8b66086a9cbc5370d5614b29c9c1d10e0246ae12191fd24c9119629b91ab0d5e14b21dcc46507721c1a9c1c0e104fd4de63568dd6a6e316cc2ea536f806e07aa9b2c60b01c20ac413f4b238af62c8a699c60b1a654b2699992c90fb546ae9b581a9036214dc93991aaa49701542c783baa38f17f492591c6a4b7010c93347c583961be429f87bfa4b619723dac4110b461f143da87bf0f5a0fcc00187daa6bf15449d553598b0a49e29abc41307554d161d58645164520261148808a65b14dc29d80830b7a1012990c6af0a610ff629b853b07fe0ff400985530f654ad6220844b15194a86542845315294a2629c85372331349601f8d24a4d310a41d5524f81c20432925d2690c59485e305863a815f02bc95051e78db61b4c93c818124e6161435a51d58e521c7a8e8c6ff06f9472e29c853723494726304924aa357061429751a581c611ca8ccc39d242d389635881810a61388615581ec9c2714dc29d85b107f9383e3ce880d0cb9382e33d814f061d380e28c861d1036496c32c4dd9869a3ae26eac1a125113746179821a9b9f01540fd4dc9844239d26e3c06f0b464d626e1c595079d36f62b1821a9b771cb48ea4db1860248e26d6c2a7045607ba6d3c2a902aa471a6cdc66f09f9365e2d985d69b27192c2b64d8f994613845434d8b8b7a100a6beccd904d5)) (q (ReplayFast.packedGroup 6 0x5242a67c6df0bd24ffc1df9545004610e4a0c84c48be718bc37386d90dca1b4470581e30b6e4ffca0885f294d31b6436895410d6a1ae429785070c5e33f4aac82530dbe0334a67955d26d653eca7c8e0b27fe559c1f79527292229a415a55699576491aab3c4c72aca559c9238319065e114c5a65567898e114caadcae12ab62ad2a9dc6fb2a76090aab2cb51248d558e1918c30aac3172c3b8555f8aea4ef25a8cb5115720c5c5714a1385da284aaaec0170046028aaadc317248d5566a8882552a821b6436886b50d660c4c62984d52aaf141c9235555aa32525c37d8380a8bb517451555539f9212247db55518af651b2a77c6d90dbe53baaa5c6ff048555262bd948c98ef112c63b547185c60bb452d4b119622287a60dcc1d0896306a633c0e102113156633845908963152633cc57088e319a630d47118c229d2a38c4e128e1318626b8a708e9b31845ae8af32a961d3461a4c53aa921164629554fa34231bc2708a7095df03dc5774aed911e4ffc576554d94e6114c536554b98c2147c579554998c2114462b554785da0b8c4344cc182563e32268ccc109a22a722fcc6ff0bf1537651a84df16d12ffe37f8bfe96a30cbc18c8b509b7708846dd4eb9a4be537475c503f844240faaa2c1a32a8706cc06755418b5a54fe2be85d6a92f5464a4b953f1bb22aec97a553f95b64bd4197933d1469525e1bd82430dfe525aa8ac4e114f1514e2709452a92f2c5c1978b90a5374a6c20d8409220d4a6e88984072219312e1cc839707dd2b6e56d82e1143d29a6a4b828082cb4a6c0b28a6901ee312a604c28105750bf653482e118110b3637386e50b6e0874a8a807b0379065e166819705f954f630e84d70a32421aa9dcc0b0cb554e602a81fca4fb149c93e51b58dde13848da54cd85d61384a665537877e1312a9acf8d215e0a4c80354bd82120ad24edc9e108a6276a4dfc5e9077e52f2076c0ed08ed26364df898d13c60bac4c1498d85ce0ba44c649bf97ea26fc176897eaa6709b4a50830c9c1f190c1718e0e9ae7117c22a8c6093ab27546b982ed05ca272a4eac9e3131a0b844ea55318792016a6bbcd7700c954be1e1805aaa5b1a2c1a04a6583460b62509ca1505c6284a52aca6505c6295253dc45914f5314e2298c52a92f1b9c37280e5292d545603f9514aa5713ac38a55298ac2159c2f9455f8732157a664c4531122146c49c44cf999213842678aa0aa4f165c1e9552588263ee22afc39b0abe548e05a84389c1f1bec70755218166016aa8fca6105c629ca9a0cc2d268151a637d9468aa3b00c48e681e6aa37315c64882ed15012c5628f850b162954660e881c503962852a8bd429176954562db821caa274b5c26655118afe5322a40d48117c9543e0e58a72aa1b165c1e555098aa25422a39d47318b7112c2298c5aaa171b9c36c86e50da25044a6495098aa617caa6dc5732889157e2af94daaa0f16d4200550580ea01cc0de55038086026aa80c5b7043153fe03f81bca9fb059c0514a99899e2a62a7dc0110036028aa7cc0410146008408454f78dde138428e853ea90f136c37d82ed290d4b56332832525a92f9e30f86f917cd53d61ce91e512dd1d363a6853ea9e716dc10b5487865e03dc29294868fa31f443d054bf89b60baca5f4a7b889629eaa78c34b04e65102a77c62f0c2d53b607b9260a8c70b9427081cb0df21e1c194879d06f91e1e08a864328c51d0616687870f061f8c3a0880b103604c424f8658a9d711ac30b54e99c1614baa73c55d0ac617caa43c1bf06fe1e743d0873f0e96521aa72c1150c864e8aa71c2e717e953862358a62955f2abc5558319164d2abe1958315155d537e31a918aa8570c2ca15830ca9bb053410c54cd8de603d429094cca96b1e4417e415f8a4e057aa4cd4b5293228d2a6dc5650be548ae09b831f245553660d58310a9af0efc25e54d58396380aa69c145069609b418654d183ca0b52a67c5b727c153360df853f0fc21f7c39f8745290f521c0984be797ce14faa65c6e70dca05a40828ccb03794b466558327026e4b42a64c5910b3d531e2d685d6a7ff17b49ff543984e60c3288ad1152872443a7e5cfcb08fa3ee2a62c019004a028aa61c339156153060a7835e82230444a0154bf81f2188c9d154bda96e2a8aa5dc041021152e65ab82e116794cf69d7933ca96f07941ce86150ad952d626b9499145d219e43288670ad9230e46088c30ad952ce13882d6a8970b8ca254ab789b2072c07b906b1c911b0655b8a23145e03ec507465f8c1218e232dc65f0d82196a5f3c7e10fbe203440186590d8a2f9a90ac07b04312fde659862317ed2afe07c80f7157d1d363ef808f0e8a48520afc68f0e9a057aa58c62717e91d463c78750a95f52bc17682e9144552be51482eb165152b6295928aa7474e8c32c54ab8602085aa54c26d23a52b46a5594a915a152ae07a80f717f952a607c8b0e956f52a455b8aaaa95303d407b8b2ea94f117c22589aa96231364588545fa8be373a616c2ed05c230b2a52c1d32809502e01081432815528e047851f242937661368dd9294306ac16b549f822a0b32385c0630e3a1c2a90ac1c5064648520a5c50309fa052c92044a98c8212a2a4ec11502610eae01f83aaa937190c172865ca93313642708b86a92f03a40de5195a32a3c9478d84111e39525677b8dcf1e69) (ReplayFast.packedGroup 6 0x156c2b18477003a0f3a91fc5990dd54706a08859e879b015c1e6519f807607b48e080fc97af15842ac859e875f15742cf42ff85fe0ebc5978315169d0ebe194831717ad0bfe5ad919f17bd066602283ae832b0c5c10086ff0bc60644105819503324c220c8c7790eee1e3c3cc82ff032248faac3cbfd138a113c5fc558583b601346a2cd4503cd471e2bc91c69a1f15c46874805806a20120c9c5090325334e0bf8cd29577170455d4adb8ce22b6aa59c6492965527e172949ea83700cca0d53cb8aea4f2aa78c67529e152b633794aca923193ca485231823648c2975c34f25d546ce1cc91b287730e441dc55838a0e4e4aac0c2b50d5a0ae2a47c6b10d560af2a30c42508163c725c6cb8d291e51827a5cf4b083a10942058f36aafb55f4abfc41d084a3c6aabed0e7083e3c92ab7c22f1fd54ede37c853ea343102c86f4c3da76e0e9a54cc037187913468d084d109c22a62ab6ced92ad92db65b6844b16e9559e4b4896d08c6258276cced92add44ce5ac956715693d2e7a5840d083e44ca7a5cf3f080e3d2a76cc231044e08b476c556faade3b7c1118efeaadf08bcab7557b88b211442238c98996f112c65b84e115253fce40e9067092e11f47e64f078db21b7c26281ab0a013b9ea948f071fe6089477384891ddd3c1e115821f1e0e122478753bb8af600fc9dd556b891a3ce2a94d529043e08ac780525da4ba55aaab9d5732ae155e626b8a96aab7556caa555779546139aabac413291955ce7f582291db955c68098f2504424222ab7c22904623fb2716d56f1c59497692e8ff504523ba2ab7c229045e393aab5d0a71eaa08848205569884a102c7a35565809a5472aadc7fd0bf1556653d8a8098ef31dc63e533b80e24ceaaabc481092645daaaac499092211fc7e4554d96a22d72a94cfef044a3b82a93cf2d203e08848494ff39ff63fbc2448ff2aa2b075c1a99242aa1f1614a634b7b88962deaa85cca108963252958cb230af600fc958503d88fa40f2a84cf8f1f3a12247ca54e596461914a1254cf857a319c15b5049a092128424590f6a09343a424690e08ea701540ee80710ea53ade82f822320912e6e5cd8e431c8a12247264b9b973612842458eb697373ab42468ea68f6b1ed45cd54cb8bfe18b2a4bc41d29b551d62fe862ca8b3114422c893ea65f17a49019522a5cb11046414c7faa2a31fa43bd1a110ed38b671682231c5529761718a5c9b9338e46e48e5ea51f0134219525d84464a3a8e6c04d235715d421951799ed204a48074433806247340f640a5886602924b1cfb50252438a43bc87712c541b623e84951d6d360e10f911a99fb33f48a0914908fe44ea67eccfd08fa12548bc4cfda2fe12248b94cc9809e01348364c73845e4a0a076c61501d930f60368221265d30be01d8e42969715d40f64ae9856a1abc15c4adf8b4a08a403692a501252aee2b99218956739a41118e5294d3420c111900882cb05945748b57064630ba2afd33d145111b62878c9e82cb0594197831916950596559831715bd02ce129855f04a605940d681a5036602d4065952901660d5c8c781850206532a059c165016a0954a39816504a602d4a8481ad016202cc55d86d929ce541c12a954118e629a4236852f2a4e141497283ee88db05940d681b3016202d40658abb0db2094ca808adb2a525424a7382552a821b7c63984c3098229a4283852f199233f42368ccb1b06559caaa87a10e960fa402380f10fae30f26c1d56b2ab529a636c86d114d21ae267ec165035a02c436c82532a022b6c2298cc996a251dcaab4b0b88a611045854c7382ca02d4129950929ce09548d58a69862629a2608c2e51821316e99e945914692bb6792840d21e12b6e1a6830e9577094ca854a1385ca53923a6ca1315b5059612a816506260d5c55d86310c5e29a41ab834d06261d32534ca6915da2c44664844b27fe2bf428d8c949623328428d8b0495db147c28b8453161d29a636f95550f421f8ca8c924714d251d498a845312864ffa55dc357069a0c4c12a8abb0e9b31843a68c6308a631ca3a6d54d0e9a114c62e8aeb186204dca764abb8da21b64aa086b30a0e095436f95192aaa1e843f1955714d251d42298d8294d3519c40d84e108a62a1a372cb7709c228b20b2d5592a821b6436886b50d7233f4317816503a6033c0e982530dce1b949b58099012e05fc0b681bd14d254a42ee84e707de0164a934a69a7fe17ce0f282b482cb1b6436895410d6a18bc67e86b92ab2094c12a852f0be60594534891f18e64ffc62d4a69a9e629a4a39842f27fe533c5768017004e0794436891911f2139c084925c94d355749ff94728e9b543c37c874c82cb094c36c86d12a821ad467e86b90a5e17cc28382550dbe54645349497157655a43d0949916221d2c0b2808f1b07328c26c8a8e94d329a412986d90da2550435a8cfd0d7214bc2f9956528ce526412994f30dbe114c6c1956b2ace55b4a489471210208a478c556d9e62425c1109022aad72bfc26c8a1690ef138443b556786320cbc5a655658db21b44aa086b50d72141c1298cfd0a5e17ccab28a6904aa546430c954508a61b7ca9d82d928e130f62258c3ca357095412986d12a821b6435c85070d6a33f429785f3098e55a436c86d10d6a546467e86b90a5e17cc28384c72aca1bec273956708a651c48d555678dbe)))) (q (q (q (ReplayFast.packedGroup 6 0xdcc9a68279055a379406a8d289907355c002837106e6034c1438d29178a0acc6f9857919b256b262dcd57045a087c6f793391b212df630091e093570dc491c933f1bc2106468048299a0247dc101478386ee316a387c41f08363d62369c6d31fa2450424591728da73f2c24b84812275150e3ce880d05da1be4ac744c98b4a17421e5caff0a4232920f0cd67079637b42648df903c233b2264c5390a760fa4ae341e18a864f5c70081e10a7214ec2188b7d0a860f2c6f693d71c0210c41ee853b0da6320c1f68e17099232d2369c3dd0da6078422f93bd1b091b4e1e58ded0a8615d492d8e228797150c36983cb19d91b4e29b853b24264f722a1cced1a1a1b4c71385790a8638040f0803703d61d7c396932d1b32384c3d18e228db7031c6dd456fa5961e922a1c6d31c4e15e4686806f072615bc01b81e103b607ac36d87570ebe37b438387210a8634ec2c080c700c60f541d846d38ade1b4a36dc1e10af635f4aba46d39a1a1b4c9f8840d1c011b4e68686db03621b4c700932d1b3201b41e58ded0b0e472470683950e1e03442a180db0f0634ea369cd0d03c20e4c03783cb1bda1c3c2a186d28f0736bc02293650c160ac4087830f069e18ea387c03703c2076c387872923d51b4e2c38d0d037606a429d8d3b008a46b41f480cf1bf2031c21889aa879707842bd8d7d291907860f083cb1a19078667681e10adf01346c241e18ade37b43c18e011052388c20886d327760a0c676822d1bae33d40f094db01861d946838d3b052634cc6d7482999ea4c0411c87831c0233b4369856f1bda15ec01f8d85009a101c41487a50f4e1ec43b1872303f2019416e8dc499eb1e0c7008ced0da615bc6f6857b007e0e3c0ed8d99043e08840388dd71a1a101c3d287a70f621c8c6c2804d1052511403287070506030c07987651a751e0e0f0932d1b32088c3c18cf51c451b4e2b786d31bd935f61ea85390a760f64ae38df88adf07842c3856f07aa0f2c8df8d0c87970784117822104560f2c711456f83c2161c2b78e23045e34340218d7d1bf236261f491ac9afb07842b78e23045a375c1178d0d0aea35f49f48d3a9afb33b4027938f1b8915be0f0925b1a1a088411583cb9b324e646eb41e19c4e07846cc8223043e08847118dd71a1a0f2c14182ab052a34ec8ec8dae879736146cc85371a3238042d583931c4e15bc2bc81db105237b4676803103da1d5c2a78589079520a620393bb0da70f8c67641e19c4e4cb4700937903c2343403782ab0076150c2bc81db1b124cb470083930e0e36140268cec83c3389c9bc82ab0a861b4c9968e01072615bc2bc8077105235f46d7939d03c216241e58d84a73b0aac01d85791b1135f603b82ab00764cb470083930ade15e40ed8301043616842ad8d850796153c6c443cb8a7214ec2c78df907d20f2a414c0771c4e4de4155803b0da64cb470085791bda12846be8daf06024e744144d7da6f2389c25082ab0076150c9968e010ade15e46be88299c46104441487da9afb0aac01d8579273a0bcc6be5379a6f24ee62d9953ea6f31b4c69d8e23045e3434971c077251301049dc46d38db61b4c6eb86b7045a388c2d9880b8afa17523c1c223043e4de4711454381aa034c2a1456f8bfe17f42a1cdaf251238322a0c57b07ca52320fdc06d0ade150c2a081fb041115be0f5856f0eae15243e382088adf15bc0f5419785be096c32186650dde187c0cb880b0cad065e3c1878d032d48ee975814524764f940c447d58a2a4b8c3ea84f28b8b07142e255eb85da54eaaf4c6732b7a140aaf3d1d301da470a21ac437086a1da2af2c6730ada0fdc28155e38c0e1824a0a55df829e179423a95deabc3053caefc67b061957766058656abb715642b58632abb309544cb55bd8736160cade55d7ab32182430281b509810eb61f483ac886b06b421a8504abab12fc25e81b30dbe10f202ec2e500b90dfe959837eaba70f042f6843caba310dc21c86df03661312ae7c1ad0a0957363378504a59b10dc21c86d92599572e6e391e28bcb053c2f246738ce619dc2b646898af2121434482a728e9572605a843cab8f16541e555c5a992167c2ca843cab87005c0138108ab83031c2194471895a13d4a0c856308e156fe2d785b109f956f62d8856c9b27191c6c955bb8506042aadcc01d021156de116921eab6b169494151f7808247daad9c0790082027aad8c079013d56be0bf809cab5b17fc14a8266ab57031c9d5407380e601e43b455a98b021eca8fbc17d23ed569e09d8706ab4b180c13455a389064d12ad0c5a307e54eae01680628a8b0b040f385450eae15349d5559fa9e64dec3b4405d89c601726c5c0831b15567600b8023013d35ee6bd81eca5bf192c2614307860e4b7a982c579260952c630e94b0ab37184430686eaa45f32945f8861f1945017e02f80f3245d566630386050dd5565e338831087030cc41c055958206041405d4dc1839a0c5c1c04dbf9b8236fc0de47018e020744121879d101a190432e55938afa167aac8d0f321fa1224871558f8c82134c32e558d822e190437d82430f3a1cfc3e7880d280627ac24686588953045c26984a8a61b4c3412b51ef86a24fda5dcd1ef2a952c4e37c82e917722c4aac5c3bf25fd562617691faa613298c2b58027248101a625c805907a1019e034800100cd4b2621592c8879f) (ReplayFast.packedGroup 6 0x1d5c3af91af0e5a0fcc04a84ed064e32343a38e0680a3003c6e9837506e24dec6fe8d3501a64cfc208838f19aa0774684823100de055404a87250e0e0134673400f86ea0dc49bd8dfd08220ee470e8573071e33540ee8373267e342401c806f09e234d4069800f17061abc70a8157093a2b0c56c935703e247d2007c3b91c3a0dd41b8937b1bfa335499f8d0909e234d40078313036a06e41b281a7035e05440c386af1b7e0b0439e8051045e3582028c2890582034c03780390822168c2b9838f03ba0254392872b0e5e1df48d7854f0e0e1ce43c587f504ca0fcc68e86670c02014c02880fd1ad204fc2f3812704c24782007c37506e24dec2788d3501a64cfc68483131bfa10441dc8e1d19aa163c6fa858b0d5e003c0fb81f50e79003e1ba837126f637f403780390822168c2b9838f19aa077400787b10f8237441d383f31a3a381c1ea84ed085e0f3c10b473d8a0e0dc41b9837506de2e845d68ba30cca0744843458b9a6a342466a81a7035e0dcc1ba81871c2a055c56181f315b113c66fe83b91c3a1b740d78bcb0a0638546468e0709de120c3da43b986e20dd41dc84891c0e4d3c6d584f11ac2162c6ca937b267e1a066fe84a71a11162e6b0803f0772128469a849b1c2a1224703934f1b5613c42ff8573071e33540ee83650b4a088c0f787570ebe1d6c3be854f0e5a1fc42c5868127e656b406c82f919a63424215933300161742340ccd5036a06e40d381af0c570b046df44f1852a35821dcc573071e0dc41b9837519e236549bd8dfd0b46104499f8d0900721fec03787a70f621eb48d7873d0fee0fcc68e8ce11a6a0ee41418297055236ac6e9827b0ac652aa1dcc7c30b4633540ee836519ea36ac9a78e070bfa0354233947509e20ee42a7862b01fe190425486810b164dda67ac77d03ba17fc069854f0e0e07dc9f94ce18ec235841b8837323c60a0c14a8ce099e310746b0837106e6088c9a2828319db0aac14a8d3519c34b646d54cd98912126c70384f51c29320e29c92a298b7183c1404c4189760f4a5fbc0df02190c0e1818280978b15e46d64ba783a606225bed341154d2d0e95a92a0967706ac1864b218cea50e258fc671244d2c761df9522832f0c840cb4aad955a09544c44ac1828e52b429581892b66062a556c45f153529f610a807b29fd099e2ff82f504cd129e2ba84a6944f4124a8447eb8fd63d6c20e8f40944b48bca588bf690e721cc438802a935726aca718a8e93570ba41768a4c915707249604829872e0cf47a548258846108479f480181b656923f5c41f084a45223e9c5b108051e0e2b385590bb51d563aa8f1b080e3c723aac41f081a437a3a7ceed043e3c32387c41d0e1d1c5e1188edc8d071a0c5bc831b16991a0e19883171881173e0768c8d056d157e3c1855e8b4311f424a8f508b1b438c879848b1f2d152e212841d1e75129e01b822f2b950e56ab48f55081a459a1bcc5cb0b9a331a1b3ca7d17221734666433d8aca155c2e9426996b22ddc1768a2c84c7156c2a9859e83fb078c127411184de0b4a06bc6fb022e0444ac7400b806e079c3ab87c7283e08ec2d285750eb61fc43be87630ec207746dd8cf103821bc406b81fd0016014c5be875481af152c2c682690fda035c0cf42618dea1bbc17740918682024419e8683039a47820c8cd2d0f8e1d5c9e5415d9aae20040c8815d04c64ecc01b83791a5209846d29335055633b2130ccd506e60a4c1b3826116490de66ab8263006e4ecc0c8815d100233541b8837325b236941b3826119b22c92130c1dd04c2096c0f888a51a890d9e1b98375163a096c58f426383220574400837106de34042a38203267e36946c882f5266e37320c8c8011aae1b740d7837306ea316c5e28dcd1a02080c0be933f04c6364411182011bde2b04414836b1bd6140c2878ba682bb0a0c4008d5719aa0d941b9837506de0e546d28367163e2cec0c88d0104064cfc0788d9105ea0bdc11d8dcd056605f46f98aad0af217fc0e181e902ba1d5c3a1877d0e2e035c13441918506355c01b81e727660dbc1b9836716760dd458f83951b4a0a0c4008d5706e21d5c3ad8763235e1fc451380090276035c06980db1a520de46c892392672085c6f08def0b4226ac2ba8d1d250a56842e780af0636198c0c843799bca0dbc1b98367167622ac1ba8b1f072a36944008d5719aa0d9417a82f9047a08ec1028dcd056636e46f9857903fa20942c78ddf144a131c2568b43094e1f4c3e7874f06f21faa512cce11b720dcc6f3812f1449289e6ab803727660dcc1b388ab0506289c66a436786ce0e5614188011aae33540ee837106e60dd41b7934d0a8e379401b8395190634a415693a7056236e46e685fb0ac637cc10b857903ce36443ab875d0fee33d46868d131641343618d82e30c5133d6141837306de2cec18d8629275e2892641c37306e24d346f283951aae151c01b93b30506320c66a4ced86e60dc49a68de5072a355c66a8547006e4ecc641c0d5144f5614670480190020dc4131836f169236e41708a2684c733545e2854704c63692400c37106e62ce45e28547040620046d24bc59aae021c11793c7267237ba400cc8306e60dc459c8c5b1b9a355c5e282b31be620040188ce0978b0dcc1b88d57178a33661438db899070dcc1b88b3918b6373466c8da5190636e266cc0d106e2)) (q (ReplayFast.packedGroup 6 0x49c2bc93391b2a003c66a81dd06e20dcc28381a700162c9c4528b250a1608140f98b3303d24b743ab929f1b55002e99c8d9500160574110925b1a11069e0078507001605742c286dd035e0dd42858b9d23fe140a0a9c37106ea16942d18d9526f637f2093c00f06e20dcc67640fd801e0dbc1b880d106b2374a068c00b02ba069c0d7831301a234d407e8153024e05549b58d0882a74dac0c24127824e003c1b8836f15962b3418b8d5a824f034469a82a51ac103f60688d35001e0dc41b983751c3a0aa46b0803b0af2054c0f687570eba1d843fb81271c321a1c6878bd911c62f445cf8e07269e36ac06985ff05ea03f2093c0d11a6a3874154815303be049a0a9c3130016057436e86d50d6a16148c386dd06261b5435a867d1ac2034469a8e1d0552003c005815d06e2069c0d78d09030a055456591c71c0e4d3c6d5936d05ea3652093c0d11a6a0c4c0078371034e06bc1b793291a1103466b0800b02ba49cc06840fd9aca3652068ce1d06e2003c1b992d91b560a34189800b02ba1b7436a93591c321ad4343822d166d003e0078dab269e381c14181b50372069c0d780fd1c3a03446e982ad1ac234d46df8579091a0354991812919cd034607e8e1d001e36ac9a78e070506002c0ae81531c321a1c0938d351ac217f424680d082a7054c0efc00b24b605720a9c0fd1c3a003c6d5934f1c0e002c0ae8d0902a638649ac8d35006a369c39c875d178a35820a9c0fd1c3a003c6d5934f1c0e002c0ae88051a6a049e9d3855524f103f60078dab0506002c0ae837106e64dac2c3860b1a120a046b0801524ce0ed470c84a71bf903462bc803b1af5003e0078d608123469c15d400f85060dc41ba800f1b2a4ce49bd933f0d023862007c00f1ba6024466a81b506e206e40d381af06e60bd43158b38812308b410f81f51c31003e0da81b9034e06bc6b08dbf001e3864048822f0446342499f8d94801f35840d381af036a06e40078dbf056638742bc828301224ce46ca800b02ba33541108d0902fa4f6405083d501864a3c673409186e60dbc2af400f9ac2002c0ae800f1a12024470c85852672365411080d1072637f42d885db116a1ac42118e1481a3003c6848d610122386499c8d95044201b469a80d300760a0c66a958519cd02460078d0900a335841178050801f003c028c1b50372069c0d7837306de157c6df400fa67e36546b0800b02ba088c92d8e1880170e7c028800f0016342410182b301f9002e0058e19001e0144356809105064c9a048cd610016386400793391b2a08842bd803f03de1d7c3d7872d0eae46bc028809108264cec9bf8449074d02463568583269637f2007c0511ac2003c6d5803f0af6002c70c8dd3024e02440fa828d045607bc3ab877d0f8e01b417a81df0e8e48cc2a68e071bfa09ac30484f501a211da093cd61001e36ac6e9828d0016386401f8cd5036a06e40d381af06ea34249808d9505ea087c2a28dbe812338546b0800f1b560a34028803f0af61b740d7822b085207bcad194210ebe381c69a872d191a4f34281937d1b2901466b0800f1b5600fc2bd800b1c3233541b28e1d052a17fc09381f11ba608ac5e287570eba1f1c3be87f70f2a014433e862903ea17fc17a8267179e081c1358341067e0b2416585a70b5208ec06c81531a710146115800f1b560a54028800b1c3202440fad3391b2902462bd803f178a1d7c3d7813f1c2a1d743ca872d0eae1df43e3822b001e36ac2ff829519aa0d9403682f504ce2f3c103923304d60b2416585a70b5208ec6fe80d90122336429941f1801e36ac70e8295007e15ec0058e1906e20dbc99c8d95044207bc3af87af027e385435881f109424eb469a41f18016386470e800f1b560a5499c8d950442014209fc49b24d1049e6b0800f1b560a5401f857b001638641cf8d090406049c6e9836b23ee38546fe8ac90936103c6234127801638641ba93011b2a003c6d585ff052a00fc2bd821f07060bd43ab875d0e8e1f1c3fb8e07246637f42d88d191b0e33649d08e1481fb0dc41b7933680a71ac49934051883e4d12007c39f0a8e002c70c81b50372069c0d7837306de4ce46ca8dbf0442157a005c39f06e20dcc1dc8e1d001636ac9a7854726ca182c6b08e07085634d413d822f09160a0c9a2400b9ac2002c3e38757001e36542b9803f044601440f7400b9ac2002c043800f1b2a15cc1cf803f0446080c02881ef0eba1e54029815102fa05fc6e98e1505ea54b2029c00f1b2a088c2b9803f00a207bc3ad87f10016021c1cf82030772387468a82230cfa014c6e982f50d161d1c9198e151c0e333c6fe405386e20dbc40a40518016021c1cf8203001e3654111803f077238742b9837106de0a0c1468dd302fa33fc1ae8e150cfa07ac21395b48017003c6ca85a50ae60e3c66a8d09085600e4114806d1ac2002c0a893330e4a1cb43e3875f1a5a507c07e81ee8017003c6ca8d091ac201446e9806d045200e421585a50ae60e3c66a81b503720d940d381af00a61f1c696941f05ee0be411e80fd23c64a143af872d012a36fc160800a81fb077412f825d0a9e07d4383405386e20dbc3ab87ef03de1324141867d06b90146998828d0f8e1d5c8f1400f801e00e499f8d08801f003c6e9837506e24dec6fe8411077238742b98051267e34246b0806f0462168c14691e3250a) (ReplayFast.packedGroup 6 0xe7433086691a8225ba426c5e312ed207eae889588d1f20dc3478665109a252a347c8370d1e207c294852512cd207e4a5852712751a3e41b885d109a252c49d86ef064e18743478819103e1e343cb928d024e233465388b6909b054441b891690773ca42078f2a906f20ec41b8941114a141c3c48255100a0c64923483b928224bc1ce8a63112606b41cc839b088210e444a483792820e74531883b1126115441b483b928224bc0d6883b109a0e641cd844d087224da41dc85d0df21e2422a85c51075017637b805c929b0724aa54851929a548c22b8850928325cc4ab894112db117c42649698c8623aa4abc85d07320e6c1ce844112ae114c4b0896d032657444b4497392ca255c220844b1281255e4aa8453126d13f61cd839d0a0a35b427e485d92e6117c42e844b12ca255a5c1c431072e0e647de84891f5d2cee2508f4502fe3efa59cc399073a190459c494f839653da48bc5570aca0e5c1cd85db122d23b61cc839d11da2a8c4a749c787320e7408b8115138d2ce632189c691170e641ce86410c86222a593d589100924ce2409138926311ec7d9492d8052007c012801910e50f3e1e7849508fa43da414c39b105121fe88c847d222121e622f845512811e2643c887f09b21e2243cc4e109ae21e2495d01521160884793492783824b42492d303195523f6117901e91cf0e0c79d48d9845e3c823ddc3d708620d943dd8d1c9193051418448b58af63492458c019004a027a424c39707362c9c8a145d185ea438a133d0b3052a43f20fdc03703f5012e1cb83991d5e0e641cd804b0506174442488b12776099c203914c84cf15ec9dd802500320e6c02784330186099a458c5d1073622c420390349163312c492486f84da0b5416986d716752126141884927763972424c39b080e3ac23fdc4072775099e04f82668ba30e5c8718c4b0ba2201412a893108be21222e8cc4b0ba20bb449945d1989621ba025cc4b11b2012c2e883971706438a025cc4b009623648078b830ba3312c40282550ba221221b5c17d0135012e625893100961fec1298927089e2122025cc4b12622e741cc839d06d62a8c49688d9116215ec46485e30ba2212412a880510de0ca437f81c9022e0b9c1bd93d30f3203e43bb93b1009a012c12245d19896117c498436b8ad200a400c827d06d604341ce90c91f12122c495436b8ad200a413e88e711b2155c1cd839d051a0a4c12d88b506d617447e08fa71f8e13bc59c8fce86d7239c46c825b116a0a3414a802900320e6c1ce88fd223a45a48ba84ef06d645f247ec8e711b2096c47e8569005209f42b480290aae006431d92eb021d2e7672e8e8b073a3acc62588d90ad200a41cc82871cf609f413f8aa305e624b445a846312552e0e173886e96731abc31d4b338ae65132593cf57082645a2586c39707360e74897848922bd2b0ea218064955b0b74539c58f2a7129c61cb839d20ce450c530cfd3091645d250ec6d70d69271e47b8aa312d525961cc839b2a4524be1cd839d2b9924762638ff2900b201448e48478bb63d2a402c84707320e6c2258804908f117c4234917a98a3d2a402d523122d049e129880481fb049c07e48e38bae3d2a45ac39b073a23f42f2892e8d231724348489983420e2a167c785059d201612888049117222c5518898914b0e6c1ce8d9a902b09b415b415f81f6189c0af4805908e1fec48b844f12391fee2f88399073602fc21f47f58356068c0c447c1a2e244fc244917c8d7b1af488f90950446408235ec7c10d7a41123e0c21f045a42a23dac14725a51446291851112dd1eb64b0845312751e2627089648e8f131c9c941418282040c0c4473da52206640c3473983aa0d440c4472b839646d43c4949e8d03522415e4667a87a40e218dc31b2a7918ae2c185d6852340c4874829f1f750a3e14782a701f90a3e1478f6d05223d7a147c28f05524012314c6a50d321baa2e2c1370a3e0c8c04785c48c2f142c28f8517161918062d685af0dd50ce619c94cc89e315ec27845d19fa63da414a8f888b530a8414c911c8b4f2b4450e80fb14a1162e36686168893511c4d843c5878a112417082dd17c91516815903b09163da2299c60908ed098605c826089e300fc27844f988aa271a278d1d7075111be2708a328893294416d8a7287e71c0c69043cfa1c211fc87443c5979a29841738c1487733eec2488fb6876b0ed47e884951fb10ed624b84a122fd0e0e2d08f4f09123d5a1b5c181021d0d9620f8039074d0d762128ef686b700e49654341a4da18b219fc06f01250bde9fe82b485eb107487d40b1816a02c4200426b87320f1408d84c108de15b2133c407083e3d1a132caad14e109861fd876884bf15ec9c3425d889a2a52103c4f501d907de1df95c883eb04bc9c841f1809a4d420efc5b909f2100a0dcc0830b7a08620d3d59b08ed05862ae85550b3d054e27a8476824f0a5415382ab1f0d03f607e8293054a42f207ecfad051a3e2a068c31924ad014e09b832702c1014610a80b92b3d003e2a9938c8017014c70a800b1c3235840688dd300a2342499f8d95044615d40a9800f06e20dbc1ac835b02fa19f469a803b03d61d6c3f884210ba1014e0288d0901a2374c0c180fc80a3002c0288e18801735840688dd3001e4e2c70e812700a6003c0058b2c80a703446e9800f034e014c70a41a79c3a))) (q (q (ReplayFast.packedGroup 6 0xf642bb8033009a0b0453987670f6e1c843d7924b00c611141d3450f82fe01e404e450588be271227fc45f08a626a227ed067103a247453044c59d5e0f8426244f3852a4c12262c3e707b63a8a23dc49508fe44e2231c491091e11ec89e439d83ca078c33d83108737141427f866f0a690e666ea818486fb07245dc9402859f403c87d8223210908765598e8e824f146c915404b8d56176a014ce2d1b91009636c86b6803f0d1c9fb401990ba0df400f801905da009200cc39d0736007c2f2804b06fa072c42e86f90f12006444b888b08c61efc40d4019843a24ec00f82cf25d60964338839d073617941be81cb10ba1e24093801929a6131447787a10a121f8c40d40198f1215a4014855700320e641ce8639021a09f4abb8a70898b0b3c1be885d04822c9a093c1cb0df2190c08a8740803f087400f89008097087400f8901073a0e6c2f2885d06fa0094176804b10ba0df4176878912ba143c9c9404b90ba1be41be878907320e7472487e1101a2adc089804b09ce131431f865c804b0b3c40283490e06049c33880250aca0e2c0d08219061d118e284851b11350e5e0198ac286fb087449642cf8f5a13cc231848b0a260e5c1be82cf0ad2155c319801f005200641cc839b073a14c42f285e7120a10c40848fbc88c7144c1cb837d059e15a42ab8633003e0e641cd839d22aa10c429885e5120a548c288439786fa13cc2b485570c6600a41cb8019073a118c27e84830cc113f60148019073a45dc24e81091f99118e0148019073a126c24484a102123f221bec21d06fa252c28987b5059e15a42ab863310ba0e641cd839d0a32456c8bb843108c6548cae8896d2acd118e301846312a10df6296821d003e0e6c1ce837c89e7087400f839b073a0df427e82cf10ba0e5c1cc839d0a2a18744b784f3224610c44ac896510c2117c4bb44f38c3a141c24684f28a2b15a42ab8633072e0e7489e839b073244ac293846310ba1454301c95911da0e8443a451587320e6c1ce89652ba21454429452787320e6c1ce895112ca574442a851588be559a27ec4fd059e15a42ab8633043a0e5c1ce87b50a26451c89e84ef1279144e10e885d0c3a252a27ec2cf0ad2155c319885d072e0e641cd839d09fa180c28985270c3a2284a7a85152272449c2318431103e25aa293c397073a451c89e84ef1136149ca7a45138ad2155c319801f10ba0e5c48989090c3a144c8a346038ad2155c319801f10ba0e5c1cc839b073a17949668913120a187489544fd8ad2155c319885d00520e5c00c839d09fa44f430e88a10212220c07b8fb289fb15a42ab8633003e0e5c1cc839b073a13f489585310bca24142f3c9650a23210c22f890c89fb0b3c2b485570c66007c42e802900320e641cd839d0c3a123448985e512de118c4b595d112b204245c142cf8ad2155c319801f10ba0e5c1cd839d059e44b489a861d090a123448985e512de13ce231896b07320e7455188f70f12220c44981cb138e0b9483542cf843a007c1cd839d059e0df62f28900859f15a42ab863307360b3c1ce9163090614b41be43a18c8613ca167c4fd0ad2155c319885d0f120e641cd839d0c3a188424d8b0d09120df48a583a107ae0d9444184e70f4e128c55188930e1223dc3f083bd059d13f6014801907360e7427e8489094204247df44fd8ad2155c319802900320e6c1ce9163091604247e243a187360e742448b3a871b107c2448f4c86fb0e5c1cd839d22624584244916c867b190c1718658843b0874220895512ca21e442c421d843a155c2b283970736238a10ec0250032028c00f821d11620e641cd9523004a159419e92bb25510cf62218904843b087442e85690aae0e5c1cd8633067a0df430e85c722de101c8a4437d804a00641cc839b1052110c4ac9523013d0c86203916a86371b5c35b421d92c20e641cd844310a1007e3d6801f06fa15a42ab88370c660bcc42e8029004a15941c6839707320e6c1ce861d0a461444140831b024e08741d0885d06fa0c6c40288370a5a14d427e86cd23de007c41b853506fa217430e85690aae18cc19043a3a862496489a84191e810e868b69177228e456c86790ab20ea180c06d83a10746163c2d587528643155c2b283970736211c0148397073a060c8c2925306420c944534511803e0df4291885d0c3a15a42ab88370c6600a41cb8019073a14442f387b50cc3042492a45e787320e74551801f06fa217430e85690aae20dc319853509ce1e24424817f14e1144600f837d0a46217430e85690aae20dc3198565072e0e6c288916d228e10442ed91808a2320dc296401f86fa21741cc839d127614445518969003d14463c484e70095007e014801f004a00641cc839d154623ac43984f385ca535218dc66503a20c6a1bec837129620dc1cc839d06fa2a8c4b5868f114221744b385110bce25bc27984630fb21f3c4f588828bcf20dc42645118a0e1ed4288437d86fa20dc34788a10cc2217459c896706d20e641cd86f9112a25bc28488930fba1fa42ef85e7086e25622f3c5e711aa049c18b88c6912b20dc44a437d906e0df444ac94b109b21342208958909b20dc34788a107360e746a086d9073210da1bec83712de23dc34788a10cc2217459c896706d21be428488930fba1f9c3f4884d0f2e049c171837c909b213446a48939036072c44146618736) (ReplayFast.packedGroup 6 0x1fa600c8cca8fbb00645da47d9803229fa2f7c0190bdd1efe00c92088f7700648d145dd80321772015c019005515b600c856c89e717fc2794787844608bc77847839dae08a47ed4753a0a2088477d474d83c655ca3a0c1ab0dae0c42347ceb71fb90be617c890688f7124423d466f8ae61eea147c313051d19a629c95d68cc31664620430381d20c0a09fc577027d17ce2c083ac8223046408845e78b0a4d82130c5e904c102ee00c823903fa02ea23cc2df0f0d0dee99795c885970ddc3a64245837e49f211ec2ed28d108ee2f689be832b1264aab40d1817a54ba055c6fb2895024611d82450122078c0fe8195040242547f681e520f6412c16580d1018615642b385d7212e15d4735804d28b2108440f8432812302ac11e8195048a02440fe856b004e15642b381e3002e14ac2eb87b308ee0be411d82012ada4244846848b02fe3df217cc1fd12b6246498388b8859702ac122856b03ca009c2ac91d305960be423c837b02fe461c2f9863909ce21dc7d384fd2172407c14988dc86f7159c2ac85d70122079495382d485f302ac9848090859702ac06881d301220b2c29592ac859707948e9823d032a09140fe836d0ab2159c0f185d72ada22bc45f88bb118222f42f186ff0c8219a43f493108593178c3b3419583ca078c048925f032909160f281e30122497c11d8245062e0652122c10f047b0954068423b9166114c45f41d7816a1da20cac90b08a623fa09ac8df08a6236a087c91b08a62452068c09101564be406d40afaa8e207447940ad804e005c08740ab815e02ac0f281e30122497c17c8753115e02440f28661056902ae0578885038a07940f1809124be22b409b80ab03fa0db40568fdf1ffe08f411d88bf0dfa0b2c45487bf032902b60578885038a07940f1809124be22b409b80ab01a204d4056812783ae490a056c885115e07f497a87990eee1e843a580c3038a07940f1809124be22b445f85e3048a02b422c8e65024e547209ac1fd06da15ac2ac85670ac208ec16488a904aa22bc97a87a1026a067a164c1fd047609540cac1e523a622ec0fe836d0ad615642b38561115e4bd43d0819f022e219a068c0af01a104d608a8866815f02ac05781e30ab2159caae82c8815f07940f1809124be07f4100888d065e0dec47c40ab815e02ac12a80d19072117c45f40af815e02ac0f281e30122497c0fe8135018622bc44288bf0ea6178c068907b1fda1e643bb820b015a420422c8e6b050e547209ac1e503c6024492f81fd115e221441c8753026e02a497a92370f31036e0fe823904ad02be05581e503c6024492f88ac815707940f1809124be07f42b5802703b2065441785e711f21d4c09a92f5209641ec7f680c30f321ddc05789031216178c10580ad0156116447d8e6b0062018c38d87090e0e492c06d908f21220efc92045e783ca078c048925f06f70954420845f121506560ca955d03c60c8c2ac85670593175cab64195832a07940f1809124be0b2418b82f92a2a223a164c1e31fda079483d8027002e420414394bd110d06560118017013604d40ca883508be22720cac1e503c60c8c825907b1dfe022442287bf107e0b0412d866f107904d60fe823906ee095a048c1fd0fba024410082c903c61e0c2f3909681230dec09a80910a32241a048c37b026a1f743a0868f0fba0dec3a08195059207940f180170f0655b481190bb20c6447c0bf959d1f56030c74f82930a26235c048910e8e830b243ee81fd0ace078c10085e71016425a2f3c7dd026a17342e4893e832b0dec09a87dd0fb207f42f3888f111a19940ca45e786f60b2409a87dd0fb207f42f387dd03c61d04aae8ed88e831f740fe8135251a1e643c68ca7038604d416492950d8e0dec5ff890a8d1f17244854195832a22722f3c8f9194e1e3440c85e712350dee1bd81e503c60c240a2955c86f70b243ee85590ace078c2ea956c859304d43ee87d903ca078c198833b0e82232444741358fba1f640f281e3124204d418b832f1222232444f41358fba07f43ec892103ca078c414820112220c244028145026a23d444f81c30d1e238416d82c90f420dea347c1e503c607f43ee88290402244418481450d1d20a63ec892103c642044bc82ed11010b260fe836d03ca078c16d90af20ae4204164823b033d207e12d88e8903b0b84171887c8fbb1f7440e88a28fbb07943ee481d8ad607942ac828329bd20160f281e306160c2436b94a08fb309543ec47fd914623040cb88ac8fb307943ec87ddabb60ada3ecc7dd0fb2237a3eec56b03ca1564a6f47d988be20f23dfc1e50f6f0b5416987b58d9e0e2e0d1838a8f13223404488408d1f570c15a42f985f21a3c456833511191a3e18e831f11090be645188d70646221a093c127117107f634782530f1207f4226885683fb07f44a942cb85f20b2416591e08f5b565c1ac47898d1e07f422f844b109d1d9e2fc87fd23a11d4e3a98885063222b23a9c317065e22323a0c8af12420c9447c46918366093a0fec0bf0be207f2347c8d108a6232a337c1e50ab2159c0f182b5200e420433082230baa436a330d2f92b85180e0f28f85052a3d822f3c6f10d210e760a7839c8bb717ac127456989c22f9a2b2c6d70d9e0d1444c830c8aaf03dc07c8ace8a6300646ea8099255d149e2f895068a2b326c22593128a2715ec1f1928e8a23)) (q (ReplayFast.packedGroup 6 0x13222b7c56f0b0a348c14c8d268b0b0a7c1528db68adf354468b829b1aa9159616088008ac30a2c1438d6e87a716541e94361837606dc0d481b106c10f6e1ed83dd19d114ee29c853b2b8d14a625283bc8a1b031c2b7446d8af20a54a65442d8a7214dc6d491991bf50e76153822d03d21d743ad87f70fe218b42a6921e871714e4268436b959215ec32283aa86c333a469b81291b7d0d06009802102190c363a8929285bf26ac6318a6d05d62f7212dcc5f0a1a319209dc13b0a6e14ec12d844b192e142464a425b827614dc11fcca90a123282105c20b0a321424656420b994a143464f420597e6112c5f741f383e6146c23641f39606142457f419195fa112c582413b827610240c841d98e4200ba09dce13027506460c8841b1bc506460c8842324b634120cec01119c9064621084091c0904ee29b853b24260ff409d8df1085a340a09dc4270852344209cc4d71c91044e2b2953305ae1b341c541079eb6088485640db82ee46ea064c57b007e12241a040ad850209f41578e0a8137214408d84be811b053c33d8e0b061a06e40c785e4802f005c046883d012202b404d885e811b005c0838091011a026e1a980da811b02b4048808d039a07044908351113d023605681fd047202440468911068a095a046c0ad118a005c0fe80a9012208040898137027a04ec44f83511242023439887330eee1e7c10586c31b8102360488351124207f4100883101520c4c0ec92f50f321e6c3bb8773047e023497880c9046600c4026809a811b02344a4411383fa02a40c881fd06da07940cf811302720b4c47a419183fa080404883130ef61e440afc20b0d8e4a4a09cc115110102b6056884b10ae20e42e486f103fa178c00b883d01220c4c11c8257068a0d4442088350a520672083c45f11bd02b622a867d002e024418981fd11b622cc06d834506a202b447f88910cca04dc96740ad802e237c2ac85670ba607f411c8091117e567412b834510e9026e389875f1695009e76e8f27052a3c4200bc02702be220c04881e501b60e1c00b801f06aa026c85b901503220a4c08388788137057c0f2809b020e180c14b82ab1ff9026e2ac85670baa220c0af8833004e07f40f281d905be22a4456882d118a096c102861b0c4a3ff47889053216a07cc64393ca802f0244013815f1106008c00b809b02720d240c880ad115a1e2442d8edc832307940f190b7125622a412d88ac8273008c00b809b1106057c4198283012215642b385d506c20bcc09c9015220606447934139850602441b082f30ab2159c2ea8023002e026c0af813905bf216c3a640ad90660a0c0fe81e5040222a412d80ad216e3ff411ac2ab1f09009e0af8027110607f42b581e50ab2159c2b081e3118620cc16a82d304021b5c0d58311121d057e013856b03ca15642b3856103c6057c16a82d312e21b5c0d58311121e08d4461415f804e02442ac80230ace005c0af82dd05ce2394454836b121e0d1c1a4809b0baa0b7a1b5c15f05ba22a4478823591060a0c04881fd03ca078c100823506d61d9414582a31ef1057e441815f03fa07940f1886510d2096c100836b05423fa211ac5851106024418981fd04020b7c912836b0b821de4150823482bf1ff409cc1fd0b0a0244189823904ae22fc456839d068e0d2444288c5038204e4378815e8ffb07f411c809104ae0e1c3fe801f10d51ff60fe823904ae02442ac80230ace005c04d82df0ffa175216fc1e503c60b7c150828b1db61bbe7f4822920050b7e441836b05be088430fc229208d0b7e44181e50dde3c5a013c585012207f40f281e3004e0ba416f82eb10da0e1c432888d0c3e0a8414582a31fd23d7c100810710ee222c76d80891111223601382eb10ca220c0fe836b040221dc16f82eb10d121de0f281e305aa0b4c36b94d910d51ff61a4886a8ddf220c14482871eda041c777436b83ca078c83f82871ff5041e0488023002e0daa013c0270c46223445c4027910622342c281fd0472079485b901505263e7412b8283004e005c083809103ca0d543fe88c523a60b4c43288bb10ee1bbc08981c709a64e8a446c8830122079401181e3002e223485b901512560a4c04d817d1f3922360fe8883012208e412b883304020e1c2ac80230ace005c30f885b1116026c76e874d0f120d242ea488b8122007c1aa891090b7220c419809103ca008c00b8221052a0aac788836b0c0520ce0f281e320f24bcc7f5458590b6215c0fe823903c620cc175888b109620e42c2959d0b9655c2445c83511060a0c01380171066041c07a86031f391ff60488355068e1ff2443cfcf23063eda441c2830ad6156431c487983ca3db47c582871f39198e26491a92655057e331815f11710e76456839d117921de2b585590ace158432088c28ffb23143fe88a890eb07f40f1893f121625d42e6808d04023c32439c059281d219e81282971ffd218605e802a90bb147c9c94859839e54f242ac099285d161697d85d8875b16141d648538b02010c6c44851897a4b5c323827c909f481c2a992748003000400480fe909b00fc6bc8ac890933aec1f1914080eb01d4a7e4847a40e1792422c045179100be0178d469087165c91f4019803257a241fc0192bc919ce00c8672906f00646c9482f8032483a414c019255d207e00c9594903b0064a8b481980324ffa402c0192825) (q (ReplayFast.packedGroup 6 0x4fea135d41704d648c246ec57d11b9197637b865c91e739f486183d9217d22de55f8a1101f628e22bbc5770af62aec82346978afe1a5c1f84675862219d445b46358afe0e2c31a48f191323f5a477d20b02c523b62be959326be1a9c34d83f080eb010403a48eb8c9e2072474c88d1d1d23962ca92de909321241f383e11d55238e33a83108b7f1b5c2df48e1880e3d2246ec5390ba920be04b882e8b7f16fc32648db8cf651ba051c3db0145048e00d812291af0ecc92048d586220d7a2b4c1cb0ad1169e56885a71535234606483d08d53074c0c3469d8d3a1aa2182c6d7060a0b5a14bd0151ffa0a5c7b048cd8aba4902465c4c72a25026e0c7809a919331ac2858c5c918f127431448c58c52128492a40ef81de00aa461c5af0cea15b2460cc830c9615b245ed0bf05263ee245dc4a11ead22064408c748d8b073c42c86c51c0522e60e58982916f19e42b648b3889627e243cc8791c9604b475d48b194ae38a40968e34915f19cca7548ad891612847a848a981ce4902453cecb1daa122476746a98d5206da450ca571c5d1de63bc88a0914b54947e148a39d963b4c2088ecc91430b94607489f913e127424f90e8913f43942509100913b126c7cc489b8942127c89f4899892e126424991468c9b1934324856c912f27bc44b45b98b7206da44bc45513f922561da91408247008409148938d361a9c0db489191223a541eb8e9291230f741f19104911f0cec53b488d87c6439a43bc87710eb04bc43a477b80b21dea445caf3064630d2444cbab05c22912442c1030fd1220e869840721a922069a18c1890f304bc0948fd090ef39040968e9a90eb04a47d348739d02330486c486b9ce604a47bf486785da51ca432c39b0a5d217e4148ba690b706b4423c1a5031105e60bc816d029d101603b85bd2472211c202404b8b06012a42bc4a10556097a428d0dd05563e32425c69f0715210e151902490830f6c04f483d81c200aa41cc0cd0196053a41ac835107225fc07d897a907303dc07c8992906b26244e280f5133120ce3df86b2815f02bc48f886d05ca2392400c4591001040614f82a3208500d601a873b0e5a0402418d3412a3e2df2416cc6905c2309a413c2d90b26167a400c44718491ff62bc8e208fb315d42bc8fd88faf16cca55433f806e0cfa3c4c7890fae3d0c11090a08faf088c1178f028f5308b43ccc22b1ea91e46149829f21651e26771903304523fc20a6cff71dd608a48224149829a0524015477b89764af23bcc2e105da308a1bfc37f29f51d463f480ce8e9b095459447319c1603b207ec0fd10ce3d8a33bc3f70cee573c21f411384da0d140894713860220aa1d5c57b07551c0605d824e8acb0a2c2b246f1835a48448cb85e908791436019841f0a191baea4884748dc315dc937467d8982046c08646459bb60a546d046298c5219147e6849b1f65191624184851f7518a6aa98fd680ff01fc0a7460f8c022d9c5b185c716d51806a3d8c7d0b9a324a2a7c583001e17522a4c5490a9e04bc0958f608a9f394c0968e3a8a9345e472e43af875e18ca064c0c910e514ee06488428a73032430041a78192069a29bc0c90c5112ae0648bf688cb032453e442d8192316a1fec0c9280d0fc606491c087b70324a8243b38192566a1c5c0c92b310dfe064940886c30324a0842f38192183a0f0c0c9095506f606487d881cf032407340df8192037a0ddc0c9104d06de06486ea829f03240de40b183860c641bf87d68127003400280928107032491c81b90b7a020c0f180432406508ca1b91b7016247940a781d323664bfa0d8c54907e106a617687008277163c2a740c9819249341c58ce8819349340db81a907b60bcc09d81e10a7214dc268852d0a5e387c0dd81510af203241b08d37245200248cf40c98cfa0bcc09d81e12396479c7048de90bfa03220d4c3db0276078429b838b035206c492681bb1bd214bc9cb817f1c36189468541b1a6b201141fe936b07660bcc21641a9871604ec0f081b108ca06a2216ce1b1bfe129c68541b18a720f5427281ba835304ec0f091c9036e0f6c17981a9036214dc29d857b277614b429786ab0d5e05440c293d70c8a04a4216919e8a770e2c9268de887b749341c58d6283770f5429d83db1bed06de0dd81b70a7206a40d8838b09ce36fa1b0c12f06c11b0e2cd856c885b034c06a842d08223842322cd2b1a62104469f463ba7be14a2316c031187e1ea42b04625845e10acaa4461b88fa15be1f284f08ac300c49e842f385e615846e5856f1b6e0a9c6a8456f85e615846e58d510556186a2b0c2f30ac2367c312857f0c160a0c09d81e10c761abc2b746258afe0bcc2b08cfb1b3d15861798561051a35422b0c56105260bcc6a8456185e6158430dcd23027607840c095ba8ac336dc179c28302760784179856f0ac21abc312829f050e186c68f462585e615bc09d81e10ac21abc1418d170512353430dc60b24e1180e11492c88ac315846b782a31a2d158614f82a11a850bce37081b705b204ec0f085370c36180c93b82f305420a646ee81810a5d0bce30d8561027607848e582831abe35bc6a68d59053a038496c84891aaa461417983011c4a33dc6a4876b1ad5180e37081b705b2186c1c586028c3704ec0f0919d2642368c6a682851aa9180e70f82a11ac5179615691d88ba70b0453945858446) (ReplayFast.packedGroup 6 0x244607282808e2f23f448887168377032c0dd47918f223e5a5dac2492a012eb67fa8227203d2eae40c81d6974f21e42a4829f04463dfa4a4ce8d0d0a3a3a2d4c5a9203e0a74821485190a2401a499d00f21b20a9c87e493181ca09fa47ecf19200e08bc86d4899903210da443d183110e124c4984887a30624cc44344839f6a3f1c2418fce904b22641dc47998f3223f44a4470f8e1e20948a284251e7902ee05d85da9747092417948a5914a2806225845f14012e862469172973f40ec7b4848d208523f611888fc8e9f3b643a74ac59d9210347d145e18bc6178456240fb81f603e450b4b7f96fe40c25cec47f1e712dfe815847f20510a3e24a847f221103f614780fc96a3125c23e8fa4955f441c2068f28930f06ac557417b82f605bc0a744fb887257242f484fa84bb261c22f825c95fb02440be95c2946f05dc0b5814e92b30dcc07292da8b7f1b7c2df48c784fe539c1fe48a59416113465e488b88822dfa072c0e5146d18a65a8888b2a99170e2e18629093e231a451c8a3114a10642158fb082a750642b1815281d303a4072895904f52a5657e94248b73539c1c545b58b6a16e253dc45918f1111eaac8a7b088e2a524f9c8192b9111ce27a847293df27bc4f9844d1931270eabd8c76937b26f422f844b13850d6e1ad8364970711045fd4b7d97f2112c5fe4b6b85da538a59dc33b065e2fa24c3c98b0896261a166c439086e4bfc0d281b305992ce64c2845f151927065f9845f13812c9e212840b1e912c2658481b8962702cc29b4b0d89ce474c1038aa296134bfc8db44ff89fe2dd2581cd8b2bc24dea57ed1e924952bde5bb8a2d09a62dc2579c48322e927c64f8845f19412bb640c843c95cf160c34f85390bad2b8616a86490c652b4e059889288df11bc5c84acb95962b4c81684171dc12b4e20784131dd52b2e7729027085240da557c1a3030914361f1850c81074df404141f587be07d20fdc22103f525860e48aca91f72584557432b91f60caa4b0c32912c1226e24c889a8b0b15d42c2433d8df60cf2056c60b0159035e17680d68c0700e43014ad1838a471233bc5e90ced04e637c813888ef13d42a984030042155423b438d880e0e32566c34f24752b2e265958c8fab0c7c3ea40d789a6035a0d4c4d303512b260e88b128fbb53443ee4ac3a982255255fd0e3080e43b255ed0a522ae41bc2d5916495773c8420690ec95570a941538f9c8a97152c8a0841f1ea923c620e840721e1226624788f087732aac44c83b8955744fc8a1849f1f6929de5558f8f09024382529ca7714a523c624a88f095674504210913e955711f424b8f9494ff0ae418182bc94fb31942908aea91c30b5ca6887ba86230c4447048c7890e231c89e4a77883610848734a7185d631ba4fec2e905ce2a724adc95b13fa108c78d43b38766130216dca4b05b60b9c52c4a61a1b610748694a53a1fe10748724a3781d2053a508d0ef080e43923f4c0910fd1283e741842b1d1d27f64ad90e4920f3c8c20690ee918b158c2dd8907036d1f360e58a6c8b87495446287cd0c510f2e2e183ca834f039c0d343cb8796146428d8b0892e3147428f8af691c325c452988e0938f52bc51a94e316bd27164cc919a918323040db4979966e25e4594432b8656530c5b049bf85720d3414049ab84de00aa4ccc097013200aa4c9d01f268a442a196c32d1451260e08f882e910b024444282bc92ff070c121497b87164ada3e4c3190f9125e61998aaa8d731b6435c497782060414015432d946e0ccc507432b865a0cac55e47ad8f5a0d8a0a4c829029125d6a2994dc92e705ac41c497194a63cf2442c105110925be77582251fed25b6115821f1e1525ae86c900f04563c82298c8fb159a0cc45694189812214c40c4496986462b324b3c317065e2b824b2cdb51b1a087c6a74961862e0cbc56546a9a12a3cbc11090208c2f549c30b8f09043e3ba230bc22504563fd2204cdd50d510c46211840908363cda084c0df021107ce30b81f2860b0d8c1af830506212576852903f1ea5256e20d841f1e4525661b8814e927724ec72f48d582fa23541b1493b927639d24abd081200e088c86d47538ea63f924aac35f06c60c46136831092a7134492e495192a2393c1138e5492a3088c1168e6a9297037ca5d48d5855a23523a7d56d0e9e08941158ff892933ba43d48f2c829305241af49419dfa089c78c493f8aa21574319493d87c6554249dc21f1d3d24de150825e923b0f8c48e43e187c20f8c1f3909a87c339b41f08e72925f360c853492d89ce0fba3e2c5dd0f76241a386c4e10f8919860668839019219822d5c5ab00e210c438693b492430a84219491fa112087c86d491d809a525a481ce59044639ba480c90112062b741928af68f33446c3cc9040923308bc7794917a8c22bb248ace2f1ca608bc747491384563c92488c22d045e3c62487c22f21cd2436a1f84192325242e4858231044a4222485d0db04524202484d571121208a4ab749099dba088c77e48d9a1f6236480749078b261942482d1d3148d240e18b833115cd1a0e3418c31064a3192480c32f06760c8c61c48f791ee2a0c52c82e314d523fe1c582f3057523ee1948335066e2bda47cc613056d23de62c82e105da307a3bcd3170ef251c453647798ef235fa458c12d025e38f2450c8b1114123d6180827b0ac6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x330a1bfc299113d06761bf819c905b25b4416439d8d0e0e722b4c2eb0ad120962638824915b55ec4e1428d915a0a32443c4c7110d25862108b268b6f0bb44b0438192d22d52108c6f5070102de05b821087e70d241f9410d8b6e043241ec1e5107909ae2aa826a918b16dc462418983a6062234bc6a30d2d0e762b8839c8033160c00c46618dc61982464c3e3292d12a625488c898ef31dc7994c7d8542434a26bd30f09ae22ce9f5845f116531de84c8221204930e61548a4e9823260422f948297670aa4a28918a92df157c440c881059525b61768c10911322245d944df8786137a224d4a708911aa64b6896f0d512b764ea845f10610cd6414818a863b0cd447d831d15b91a4634882d88f7b004c3de4bcd976a06da4b4c329063a0cdc61c480b8b62202a3bad49109cd184e59a845f133d09060708240873746348744241a8a2184c13c40fd8bb203f463b92430342094400b93a912d21c0c120836f0fe60adc07093cf0eea2f342be88052402235c3df949107361ada63bd20118ee225a4b3c967226531de21d825698bf317c44b4c31845654a410f840f1e092ca624a903c955716cc75c92969473341c05092a90501276e27f845508a626c24e0cd7313b525a615e80fd947203f408547d391f62f4c4b48b28849b3c6c12f8edc821b093490a40fd8fa603f40208d07021903f607e87d31a0e1fcc2ec827f27724aa23e9c5d925f21f4a4b6c96d0d511f4e51c87f30bb21f4c8cd831b05b251448c58b968fa728e42ec87f326b214ac1a087d315565244a288a4723161d544e04aab89a2139c2d48b9681fb03f45cb4a4f935230c45274a3985522e5a428d0152a9243a2421ca3917e90aa6154829d98ee0a744218f62853b0a7414d8f6c85532144555901505523d824c6c98d08aa0b7a56dcadb0501034608e80d09187230c1874c77853e0a641508fac98eb3a4474184891d1128e651e82ed147131ae072827898133b447ab848d1e9d2ee65dc929c828700540228c08810b050c0424c69826653a2632cc9b13ea113c6574c5f817220643b449ff93fe115c2228cba93ff282422189fe98b7120424c911890ff503443f4c599f9e45f42469170984b127c6124aaf88a6115450544df817210f21c6c38d155d137626e84df151d218643089e098a34d9c0f44c4d8a563462625c15d07ae0f8c6714c478d261a7c1f84c459d7a12247594847887a1bc44234c418ed2225a61fc45f089a3112618c4e117e9279e8868413222521fe4f3845323110a3e147887e94fb00cc01e8e3a93df05a45e549c39386114c972497192e229f244bc89713dd309624d8f9e830b06b40d2818490c3112c22f89dc8fdb178c3f646f38df21bcc37e8ccc817302e443049e7a81a279c63e40258da20092236c77f0af207bc97b846c95e70394216431b8d9e0c6a322d03b0912410a1c6c41f080e0e320bac6451aa505a60ba8169029d0e361c68f448fa31efc35b46138c2604ca254c5170a12317a23dc7d10951118e231847a882f105c214910688c7118c579849b18492bce2318af3228530ae3678c2a8f83470c26846119c1603b4308447b8f8211ec8a3847d22ed184618583090c22524a615c6d70dbe2302502ca0508be3312613d1b114e503a6074827c984b121489b47318e624d325cbc9c109f3114c27c4a3d972e2ecc1758a3c984705c442048ad850a0a646a548a7914e22b4ab58f4092cf259cab18aea983f0fdc2974c1985e60ada03fc07b00fd28860ae93bb0e69285607083fc911f223c5108a14911f0cbc4474c15953a09941748a4e98030b946004bbf977e08046264c0f839a383a606ce9107ca43a25f7cb5905da2dda56bcc2b05c231ba525c8e928fe08bc56b8f1a8183007406080e485b7292c16d8a6b05ba3032146cd4f051a36721dbc331076d28861988a2092a352e4515493b92a224ea05ec11f017923e647c88d695eb16945f74ad787c638ba45dc8bb1da1227e15390e88e1b190c38640bd817a54c244ec89f1f1e22747ce4a0f941e38ba201c08905970b2c56b8a1505ca2bd203ec07d08052ace559841b083a45ea5fdc22d2a91220619d832f11012fe6a2d8a2e8d071a0ca194bf786463142572c33b064a2b925e2c033007e394a534ca6921cd255e8058feb1fba16ac80648fd91fa2f144ab4bf39b1e136426b8a8e937f26fc15e43cf879e56421d9c8e50ada20dc1d94bef8aea4f240f74be99d220aac71f4be7a0020a2c8184b7396e60a841458e5096e739fc1438e60969b44748858489222d2cb68589009052a43a246bc2b7274a0af21cdc52f11ae0e6a4d4c4d717e923c647891a121cd24ce8719549201d1f564d48b71156a2dcc5b78b2d169a07043ea45a98b5224ca5f2c6af0a692f761e3805a84230844127408b81162b424a0c9411f1e12648744bd986c215b25e8c7750c2d2f3e6cb94c7049d2eb62f88bce8ef7088c9dd909a844f0b543bd82d2844b089c5d690a7044a446a5d6c2310452424a113cf091eaa089c796492f975a24bc116822321252eb65d69040979f02fc12740bb841e02ea3dac4bd0f6a12fa5e6d24303422b6a29dc1b70a7619425e5c0112b712f2632682d48c3f3bbc30f8ffa978b089c1168fea9283125424b8f9c923f172455449138dd64d32485c90b12823c9247ec91f20251c5e38b88fd1226404a5dcc1ad049d) (ReplayFast.packedGroup 6 0xa361b9919d051914c61598091036a1b9c36a81af0dc6259433484c111ca304c6468cd3003214c24b2c4d100150a3699f837106e60dbc3d68a471b3a36d46c68965051a305a3d6d33f035e0dbc0be87ac988f160c62348dd8dce1b4436f88dc964f13b40764545813611d2184cb270a8909060a282410611043621b810d087131be9de9058962b326482b4a939d220a5473b4173855a05ca2f0cb150a3e17845ff8a92847b2d0ca39823d262930ae5a18c19a8e60bb498a4c158166306247fc0b311fd2f7e5ef822f045a3bd25efd06304563bea01bc03704424dfa598c1c918051d365fa874d16610a7614e854f1f5529c668d864c927b15b42f780b680ff048c03f47a38d564e049ca406d8aea088401b829900da1d6c0f7476d857a0adc020817f18cd12f661584bc82e703840f2875102e61db2370c4a10dc10ef62bf859e872716542cf41bb872606ec0618bdf21820ef43d190c4877b401473f803120aa06ec061804d07262f7c8609277219a0f9c031871b0e12160449e93b5077a14a486384a32196038c922927519a215ac0e98750837706ec53890c497bf401482a8e7f0e4a3c5c1f1857b009a0e4c28994450506106ca1a90ce927b39fc1c99055200a01040228f1721821c9620f80c7127906ee82a8e7f009a4014018839307ba06ec86085810e4a018c38d871d0e121d649da90c726b249d486893cb1e2d1c961c981bb218249dc86685811cfe0f74802803120aa031c78b90b703e21c6c38493b524ea431a0ddce7f07ba415480283931b661c94aa893bb284a552406382830f4e3c5c38481bb24964ed485e842f218e08b49cf90d094e3415473f804d200a0e4c6d98a71218215ec1f18725288a4eec06382831e2e06ec8c54a7187261e8e2c083e907611c9620d8407083e433c863850f1e2d0e4e5389055200a39fc0268393218216041f491bf1e2e031c1d690d10aea08bc41183e70f450e4e82a804d200a3e2c2bd83e3271e42da02fc3930076076c037833f0e4a1c9c39687070e3a1d7c02f4bd987ba4e3a538d0c5200a3e2c82a90b71cfe04a414f83dd0ac247e438d85750e1243449da9201218d1e8e9aa90cc8ecb0f940f8436587c60d920ddc17d03761d923b7c99f12fa0b744d044c9818e1e8c8ea93aa864f1ac42ec406d80da1dbc39487f11a5a025419384c8948b294c5f94a3d898e579c2684843908628f417482e7148927f660a8bd913fa29c25eccbf505da2f7a5eac4eb09aa403c7cb90e321f62f5487c42cd912e0efc1664847908e481a50ec6cf14392b9e350869507162f6232bc6fb0cad29d626a952a81f32fd463780f914e9260e04889832335239e36f86e7004a2b9c35c474d94462cd422f899f03521d321c1c38311cd32ce9208462995b46f45044b27995a125c5934cada05212047b24ab9831e479496e4ab5956a114c55c462b8b6218aa5e8cbd10f3132a613c827b004236f2487d009121e3c6a1aec35d20d1329e28a8c5589c22d0a628d4d105aa182c2b64bcd86a20af2183c3071799306e0dc890887af0f5ca7249259d8a3b4c1118ec28f9b249494641d183a21f32400c57918a1111e2bc857b21d10b862238c5505c2200460d4ca5883e552264fd4910ef10ebe2bf83ae9913438c9dd900e8d731b4435c430d86d202a41864bd5893a109c1b54731806235da375c6eb0e611fa65b3845f134d168624a825e870716841c18f408b171b3c2c545bb843208542dd94408317074c0c58103020a1fa25b1c59717aa2d8a639c5d70b622eaa595cb2b07292fae03b92be97b70cbca394b5996b22dda5eac45316cd2e863428c88930f074c1cc459788a2261a052c59701492dc65d0917e96b328b45ac81a916e1261e22c8b7486f30de4a3e48fb930e11944c381e0863f0d9c65985c9195d0c7647d831d063e1f4a5ccc4b111512dfe2298a8096c34da45b0470b8722013c385460d896e16643068650965706e492e4b2996562e645f68bd517b655845f547e983021fa40b44a778da21b6435a4645965219145bf4441888232d22c6ca770b192e762ba8c7327950e0e1c18b9c96532ca45bf4c9b88fe3a9a64cc04d1d01325e8a48ec107b245725cac47505712cdea588b95166d3256131825327c115de2bb9218990f161c1d848c38122230a638c5632705308e1188e548ceb0abc33a4b8395f6114c57c45318daa4b12195c32b0a612d2698c84c492f3109c45a45318a6225e2558c2170ab612ca18fcb49063e2ac2236c29508d9199e48683a3054e199a127c24f175a5432486c90d2229052612981b880b7016c0a4431d863a1f4a5b6c57910450816102845317052b6e2ec87f31b2e2b6a445cb6d08a6222a45cc1d111712fde0dc874e9637088c7874ae595ca2fdc58d4b799e964d725a7c41d1c712cee84e806d1e7d026e96b809a8a632cec2984a1f877e2262430c86108be51aa12dc25b0a3a287a45cc1cf11712d061989294967f02840208c22965f106ca12419796822e1c5c48b2f032e2d3a537ca2d16f22cfc5bb83a116dd137e008801d09bd297652e8a6e914b229430e88b296ab43a414a90b0964f11f47b340ef905203ba50fc25b0a1631c250dca1b143d2bc61e983ee95db447488b848d1f4d0bde17b82bc87830f045764a938a162bc24e1c721001201924b6ca931536113c4c44969808a533a44fc50b0a3a)) (q (ReplayFast.packedGroup 6 0x3e8216ec5952b250a760058f630af6390402685c1284a4eec1cb87a705061d8c7c682a910ea0b74539829d1f420fac623476d880e48047d1429b85361db4812822f22411db61158231208d0a6e7778f5b045a3cca142c299050a0a6c7af441795961aa4618841710751b8e885911b0c4a407a1b6c36d0fd91b561b7950a85c71b549ea8a5f05c6099236acad71539080e45594028017002c10141758af20aac36a400b82ea160400591be88bb20b452e8a96836b15d48fc400b82ea0fa40ba83ed036a1b8c00584c309a10f162bd803903d61894215875b0fe211746dd42db878a116416d476b809a030c464417582ea080a22ec42b08ba477a101d20d263d05d60438175040512b637f897e88e70c24369822d16a1056e05c843882b305647d58ed302b63f52238c4ad08e6008423841598ed605640aa8f588ed73cc40ab911e890f121c79647659d363af43438eba8a2745043439142890f3d5c3438f54832b144c0ca849f090e45d20e1c1c315a91d661dc889b104a12748be4417882e279a030c0c7005a1c8c3978d3d00c10e461f187a482770e4409d4735830a23ea398ce2b1846397a389c09702ce1eec41c470d84aa0d62301ce81200e2c545b690dc8363013c0d844778ed6180c493937e82a711dc3d98013002a054a002c00503dd0eee02783df07751b9e03b91f28dab00ec3fe932313861d7a076c52b01d909ae2b1826a82bb1ab40ae46c3804624f2359c0330ec917ae0ba8b3e8bc3145c44f43cd8ad60f320dec175037916be1a48b1e816f17ac05b456783a620ba135c56b04d50cd6048833489ff41b462243cd8aba0f32241c887090513ee0d684fa865b223c1964441984e492a1b9cedd2a923c6a1b7c45308810c8620e841b064108f62ce86c282bb4ce4425860b04922aaa0a5c14b06de0dcc66a931f01861de466d8d4f2aa2057492d920c829715f46cb85e10d6608f4a48953f0b5e15f46cb92010fe6159c12b92f901422fcc0a5861709fd052e05086b106a60d240a587d503e625722b3cbf304aa54fc2b387f30afa31cc35986d505be4adc87e950b0a2a188c10246d597e6095411e949116b254fc2b387f30afa31cc3598d9724020a0c08892410daa56fc37383e924f2496c55e840903e51b9e5f98c8916861b7643385148dab1ac4355876d0c2d1ace3ba823c8cd31ac4310c6ab01f908f6a9f85670afa365c90087f3047a0fb41f588990c42094c44b4621898e19a412b80c30ef207444ab950b0a2a51cca9d86230c424eec741928f20b108f6a9f85670afa365c3f9823d0e061a9c34f80fd18e61de45f99085201e436410f888a847b4ea4a9f85af0ace15f4a638d9724021fcc0db863f0ca2287c334877917e64214807888b043e08f2334c255112d17861298bad112d151e3f99201100a075a294c2232115144e0ca8c5883eb3db42f085291fa6144c7ec81f51f76151c7268f771f3a1c8c026812f0f6221343168b33050e13f44128fc5040e06ea2f0c5291fa607d47dd83e51c99151e2948fd30cd239347bb81f11f3914a62898fd903ea3eec2f0866924461e9c38485291f8a151c1f58fbd276a3dda2a3c1f51f7617842898fd90a8e3db43128ed504463e0c1168fad083a4eec1318f9d0d664fea334c1f51f7600fc7b645478a263f640fa8fbb083a178433445298a263f640fa8fbb083a17847b695491f3a144c7ec81f51f7610742f08f6d2776088c2a3451383ea3eec2f08f6d1c9a3e74289852927760a0c154828703761adc76a87251eed1ade2ec87f31a0e34bc050452983ea3eec20f84070836176476a8fc51fae313405045139eda39340fa8fbb0bc2030c28995511eed144e28981f51f76178420f84070836176476a8fc51fae032c9cf8d190d62523c12a825317d6382c1548b2883eb39349a983e91f7a013c1f68fd307aa3e740978f6d006207d438d871d0e121d6435b8fd90fb22d2c398828305520a1c11181bb1f061c4c7bb85291f991ade2899352836301bc01680c703625152359c287060206ea334d5491ed917861f18e4c8a8f0aa41438f831b6206ea298c2870375144e7bb853107da144a298c3d51f7614c47de80550a8e1c6c3d38e4d07aa00cc03180c301fa0c9c7eb8b2f1ed9151e38493b524963f14217939f1daa3db43928e4c8a630fac289ce4d1fa63e741ea812f1eda3ddc2b0871b0e461c243d885131f76509420392011f89144e1ea920107d23f149da8fbc8a07031ca3643cd8c8e22ba1cdc2e50e1906c68d78709009e10c40d883ba849f2eb41e6824e8703451475f83d922b10dd608e82d286e30dc41cd910086e30dc487a848921c90dc68c6848521c101ce36f807284131694035820882eb05d4146c17f29f106be071918482eb4c7c1c0815d010e1cd42a38cd50dba1b9c0d7837506de030c0ba85c1051a0c4c0be91f70f5a54640eb850305060dc42f0851319d50dc651083d518962f2c6e1428d851a1b7436a86b70bb105d699f80c3010e0e0439a854702ba0a3466a86dd0daa06bc1b786b311aa05d41b8851319dd0dc61c0815d035e4cfc36e836f11aa030c1b88531083a1a0a298ccd5123a33721c0c1b50dc649dc005819923b613420bac37106de0e040ba428d99aa0dcc1b78087267e14c493b815d0e6a15ec146828305664c7c06184eb07aa4a3c66d8cd719ba087c2af45318a62) (ReplayFast.packedGroup 6 0x346430286ad0122160c6838c5e803b0f2400e8659003a1ab4355885b07921b7c34f81d3034d007620b82550d5a105c35581890792346436f81d7012e02642c18d972552021431f8619003a066c5a1947305d22cc200ec01d1a32075c35680910d3e1aac92d82052b0210b447584e71686120c36a44178b061ab4355885b0d3e4fdc5e782568793181436f86ad01221aaca568a632b7a16c42cc864b2556211c0c640858c0a1ab404885830d56365c3ec85992b7a15b42f5818d24e6021420b83c9078e22b220bcb8d082e4d72042d18f010a06340488977257117ae30286ad0122160c6cb87e909a2135432784bb078e17ac412c0cb0acd17ae2f58a3905691f6635586ad0fb2131c1f784d48fd318142c186388fb3496c9ac818c8bdf572449341fd847207f42f747858026502a3acc24929e5196668385328c6318bc3188818893b20f447043b98fb2116c3f4436da752564a1aac10b25f2241427342bb904a0ee43ac849d1f9d04c637c897d09c2072c08a82e512f604c43f093b7057626d41aa8ab5156e26b21aac35503aa2b044d7850913590aee3218972826325ec32182e5022a1be427081cb0e7e1e1440684790262527c32c899f01e2096430c82bb06a60d441a28251136a2ad44d189b1133a2b4433287e306d925ee37c84e112f62034a4d497b934a1e74ac449739c0626b21c5c57f071615b24b2cc330979255e0be94f88e2702d42b392c686bb1c4c1ae494b9d1e1094717493d9dba109480949319d065524729492b850e316c5764927a5fe095a48ecbbb0486117c4dc424384a6090a42ac1d312ee215415d80e50055090e493891d17761bfc52081c904861e744068bbd123a2eec37f8a412b1e2edca488ba509c202aa493ca41123a0bb45de491d84aa094c5d8491197be3b5a0e1c6fb2bba070a476c575250607aa0cac8ed032a55540fa49018abe100e20189d484532494114822f1eb90a5e7e88ed1045e3da211ac297046a07d414981ba846b0a5411a48fb8aea23ea47fc92b05563dec1108ec691f715c480a46918d22095a476c19518b207d42428fc68e27107c20e8efa8017002c38948e58016244246ac00b1829234600594a48213002c084407f801601fa463c00b11fd23160058c469183002c57344bd801612f2183c00b060d22be00589828e6b002c39a418b8016062a455c00b173122a60058c6a913f002c4f74169801605a244dc00b15e5224e0058a148767002c1d94179801605e2420c00b108114ee005853a911f002c49840e5801603920bdc00b02f5159e0058566910f002c4544875801628da2dac00b0b69219e0058b128b73002c2dc41a78016069a427c00b112521360058ad29097002c462483b8016230241cc00b12e51a76005869c8d2f002c34b482f8016234231ac00b0c69028e00580a2905b002c476419d801606723fec00b1071032600580c88a73002c29c4537801614da255c00b095511960058464885b002c21647ed8016320a1fec00b07f90fc600583f087b7002c1ed438b80160e2a3ebc00b28090d86005836085e7002c17940e78016039a06fc00b01bd06de00581b6829f002c0a7471b8016059c4bb81710191120e241858d02523ad20d0cc130c6e15fc619871b00164fec59094f1034206b44a582f68e37002c60986050c0e18dc619807727f6086412483450e0a06da30dd0d321b2401c740861b21ad127624e871a8f930a840fa40c18016231c01080c08f5b240455a87c916c106fe0df949c8edb18bc318856c8ceb4bfc44b40fb82a219d454380fb149919d607a80f717e1137626e8c7e8b13306c48b4541884e4d12247c495092e07d2239c00b17461f5a1ddc67506bd043697f81b902190a762c09274850f0a1c7cf848f00860eecad8829c888b1114925429d9ee20a1c7cf8e41009a3d8c018829d1f5615d47d1847307aa0fa47d093b50f721c64391876100ca1db40f6448f9d9239047b1829d1f564f2c14e8fab1ec608bc2ba875f0e5a031c8f6800708e60f544114473850e4d4c7cf42879c823d8c2c48fa707ca0a747d58573073e3e3443a85411ee201340da862d072e0a1c247847308223e1c7d482071f45163e005897a8b13002c14e8fab07c6163c2c48fa927765524312828304463b247be8077176a0aa431b86a112f5162614e8fab07c600cc91187b10e461e9c3b1858f073e4eecaa4862504463b247be858907d63e849c8876d9f1a2ab47b845898eda15fc2cf82631ee216249f0804d28591c6e24d81f48b1f0a7420e8faa8a830a747d5841d0a810eee14e8fab0776109420e8ec9268e3e7a1ddc0c30f5a39041ea8f6307761fb47cf43bb905a1eb47208f6300620f5406183ed07d23e9c7d0804f1ee2163c031871b0e120eec9da87fc905b0a747d58f630aea1eb472083d501863b2411793bd1ee11ff6217884f1f451eb63fe87ad053a3eac2c08f63045e46fc76447fd8f5a39042c08f7101860a747d583931f420f74aaf8f628f5b0a747d58f9f0ae61eb472080c328da3dc23f6d5511ee11eb63d68f9e8fb31fa422c89b08f5b0f8c720476d9f3e3d8c0fa82a9184a0daa14ec7ad1f3e1db472083e3053a3dc23d6d25b1d921f641f48fa10f5a390404392011f462b140d847d98faa3d8c0fa85791c823dc402693d91d921eb415495c08fab002c62383ae8f5b0f5472082dd07ba))) (q (q (ReplayFast.packedGroup 6 0x8b415293be8503088c57a427f845e05ba109c453106107661508530822319a42ec40f9822203e20e6c8b309b64c3a0e3c0432b6106de3b1877d0dd24b820cec7870ea503a6991875f00120762025c3d509e100de0258f8f0b0200dc8c38ec6806f38fc0258f8f0b0200dc7cd8f61045e05bc1ea83dd07263e4201bc0e9018e012c7c792011f2610347b085811ede01349d5871f0e5200dc0db40e980963e3c1f385e71f2d012e71f8f6100963b1c3928f6e80973d840ce8f9b0afa38fc1cf804b01d23e3410f81b79b2e3dea0cec41d1c7e0f8c7b08e3f073e03a45fd8f8c80973d8471f83e32a9238fc1f18f61073e101c20d8f931f3216c41938d870096289c15492b082331a7c0db40e9842604647bd81cd1f1e00cc0748f9b038e088c3d88761164610740ce40e99f1e03a42ec92010d623e4c2078f9881d33e3c08c81cd2a924eec141823511fe1764aa087f30d6e213ca3280cb019a1ff416880e8823307347c78033042604649dc8f9a84270f8c7c741199f1e071c31287b11d8e1d8420e8118839b3dbc7c7821326ea0732109c7251d8d07367b08f9b1f1e00fc0e682231ef601dc5da83e3083a4eec14181a10d46163a08ccf611f1e2f1c9dd822302323dea0e6cf61178e1d7c3d783e3038f15cc1d383a9039a071c0fa8587230e109476341cd838e07347ca84211f32054c2058f92839b4d4c23f83ed1f2d071e20e8f8e833b3d8411181f50af208d40ce8a27113a071c1038f92833b07d47b08f8f044600fc11a825907561ec43d5872f0fe2161434284771d8e07d47b08f8f023206747bd41c78c4e289c5938662833b1694111803f116a189c4764119855208d414180db86024fec03b88f50ac605e413f9465111e005408c87fd01b5064e01c8033007e38aa0c3c18709062fa20c3ce53224a38ea0c0c3eb077905be063857526de208c3af8007278505062b181ab036617744728213061d04760e681c71451044652a82ed180103e617e8c3681db03b42ab80f925f24fe4986889681f34be44c680ed8aae4be40e9811113fa0b7c4e3851704a603b400e92b901f2024408e826f0e9e08641a08734823b007456682170d7903e600e86af0502061a076c11125f2094c42189fd05be145c4e381d30aae03b4189834f023a14ac0c186b1030205bc51e924701f21a743ac925d09ce04843eb947281f328f44fe864f09ce0a5c08080f917a62f840c98be2823b0d3c18992f9023a2d4c32793b909a2139c85292470402114c61a411d869e094c0e994d12852160c3c2821505b2048426884e712b903b697c811113fa0b7c28b89c703a6155c07686bb06362b343f99429023a216c3fa888f05ad04769dc8341093a026435440ed81224be40888253138e0b7c4fe85570a5609bc51e811d2852261c1a0849d008a2f44275835509ce03b4090953707fe0e347a593b91dcd04763278a1d09ce4ee430b4111828200741ab85570222067418d811c833b05042ab801d06ae219c15b82d1110a4644a47414186ae02442ab8141033a09bc1bad54505a509be0b68099012e1eec3fe419d8aae0d5c048814104de06741ba81d32a860b621bac55703a60d5c1368a1d26ca0e620cec16d0132025c4cc87bb033905061ab81d302824a9c08ec2d9012204744e241878aae0dd40e982d325b606ac0c392f91332114c43d88df05ce246a0c3c18726161c3a2c1c839023226622abd2f909c720c4229877888f3222451d936282bf04dc100815e80bb11e45758a17160e017458085b715fd11e62ab95d880bb0174a488ad880bb11e450b8af9160e0b9458284e30c8619744098797129a2bac02e95d88aaf117c5824479960a16bc5838b050dee285c0e5819109c207dc1df825515d60bb42c193932b1202cc3ce8acf08f22b645518aff03e6042c311855708d64adc0fa45af88be265a2ccc5c91681160e0e482ed2a961e843f184e1079614fa277d201157d11f623a9491031d11a623492491d4e125c75944699c86391c23e8e44800b0a9c2bc85fd0d1213bc3ff88070f861d8400284688ab738e4715822d1c61130e21e81b3098504c64d98131134115363ae854d0e2114ee0188c2e8a030b8c48441b187ba06c2241c29f0f9110fe339850108d620fa216cc9f09d10ff63ac83fd004205e407241919616064220bd1dd0b090abe30582af0c710b364de930f05d22182140c2af050102160428357050315fc9734179848e0852042c57f010902de26387c0810b02dc3508084816f02dc67d818c816f182c0f280b7255216bca1b80430082095c107856d0c7216bc141826d0b3616542758bd5098a23da05bd2a70c164d943fa80b7286e005416c8280816f1ae4953860b25f21a4451c4085803a48140428695036e4be412b80b702f20b343a789da859b4be412b80b7003a500420b860b0502008410d855b0ca20b34131417999f6061430586390d2a06dc0f292a929a6083ca0088370a7610fc44b40b78c1618e404281e5003a341c05b8a390502083c46040b783ca29c416880b702f2091c05f83ff0b7d105e3278a3d09ce0f263cc89da810b182c3688084803b1a4c34f801d036e160ca63408583fa4fdc12b401d8d5a1aac00e8085231e1b7c3158c40810b007435686ab2585007630286ad01221aac00e817102ce010404280cb0ffa002c45793a90ca1021600e80410792) (ReplayFast.packedGroup 6 0x174588851b14f50846640851918f107fe0ff845108b208fa0ffc1ff18f6142463c41ff88a6142c6474027804e07642338eee83c30c7c5bb4133a51a0ccc9598244819f02d41df927f24f60fbca119544810f2a340998a91046629b40e8808700ba251c946879f0ff228b42e485990d8e17e2043c133152208cc53684ef03c207fc1198a6d02662a4454692f508be1e6c4c28b430ee6074c05a80cf010e28b42e4823683c32ce40e981e1151a112c90d8a8483c32a340998a91062a2a340f0844b15090786043823303a229b40998a91151a21c419e8a3f08be26140e98099012e02d451683310ee20844533879b03c2200c3dd82fb1516382c46d834b03062ae219ec25316710c562e48a2c826728b41198a6d151a2a1c5f9926300ba116422f8a790266261207dc05d021603ea119c255167104ce0768315046619c41a7813327720fcc35d8a6d17e6560a18ac557062a293430c80ed151e2b245448bf323f61e744068871067a2d0c52d84df81a21c4a18ac61901da2a3c0598bf304aa29b40e88c03168619040fb8a888467155c438823306ae02cc5a181d3016a486c26f8099012e20a442a423381da47ec3cd877314ce293418a8b43149a074c53380ed151e0f5490d8087145a094c51f805104024204734908b04664f9c3118175006d155e12a8a6c8a6f1c0c9fb8127014114c609580368a572ce497682ed1381145e014890902520152277c331145913564e7845f184103ee07d8036896b22b4ae4887e8967156c398822f04563a7a03bc02100ee1c02252c29906b5125e278805f092e00da23fc2a305423daa132ca2f04ca0cc41978a9f003a286223bcea919363ab2174d48116d629441748aa688e71c3c9a5831084433d6411090a888cf0a2c76d441b9282017a1dac895076a3ee424c9148881f12445d043ff8bfa11fc25284668327064c3bf8e57005a3b82040c0b9005602043b4415f8eee1e340af417780be15240bb877b10f105de5d3805e82d7060c0bb816b081e1cf41ff440f84aa21fa1ffc18324021354559859f0ef229d2149c05f1d1e08b410e8e8105260ffc71f840f1d060f7c24b836a881f010c373853d1d190ffe10e8e8f045a4b8c74042938506036c73b829327ce00da1efce8307be106c74643df9d06050c20e8e8e810302040a743dd88ba112c4184143828617621dec4eb00bd0ee630784e50da50ea637d86f716b90e6659b944e872f0584938438d96121d3a17bc2f70c6d0ca6194941a86b70a1ca9a829f05123ffa19fd31d0aba0e3498d8057113d0ca63d887230d6507e644b81f90afa490c0d281a30e06005c2cd80fd06521b7c2d688050c623144304953709ce1344608805e86531da42d8838a83f327a492181a503f2231401282dd087904663498118831b063471b805c82cb18a422c8164862f1ac431082f58afa0a14352869907e10a16358812702861674a63859d0d62024429b84e30c9231cc615421f89d6135402f41438d621aac07e95410a6e07e40a183eb0bce087c3588091050a139c0a59201096a1d54a908824850b1a9434c836104a607e435881270286179c2be821f01221aac2e0828505ea53e446a856d0b621d540a542f58b821ac40938253291e0a1608582cf006e169c14285e3116e090a167c10b149200da0a1d54102850a16a8c955a828707e402f86a50d3215f435880910d5614dc33493b9024e3184a3b84d1107652443f681f70b6252645f98c69050a499c9ac814318710a161f78883096e0c5c1e7844b188507e6352869903f1087e352869907aa07e62be83f0838f2dfc53c40f3850e00dc14287d280e3107c1ad405f9d16017c038929100e2017c80790e30af60f8c079905b038e43ec2e8821e838f438c1f1805f24022afca3687a501861e9c8d7839913d103ce87183e301e643ec9008abf126503ce87183e3083a24ca038c05f201e01c487d857507aa416c07990ed03f2214c0e380c316120b3c9de41f980e20f5487181f9059e0bd449941f9a1c603cc87680710372094c17a807121f60f5402f900f1266322411681f881e7416c03890fb07aa017c80780f321c61044499821faaa23224167822d018607e614190d927de036c3c840f3a0b6013402f900f00e243ec2ba83d500620fa4875840b276a16ac3dc90850e321c8c3b080771b9e018c9e28239018608b499282572a060d1c86c407187aa403c018905b009a4804876807107d24ee48759085276a16ac3dc845527d901c682d83d5201e0cfc02f900f21c615ec1c7920121da416c026803103b62afc3fd89332aa21e941cb82830f4e1d8c8d78399261e07e49809085043e01c486c870727ce03cc01b41f9847209440fc88610652303a1ccd0ed085e10ec99d8398867f438c1ea80c309de554202fd05b0752403c790805f240243ec2ba816f084a1b6c1ea90850372094c1dc405f9e42403c39290e3018e01341d490ed15760cfc02f87270e5a00dc38e875f27564f141ea8579190e43f21d4d00f1e421c5446c822112d642149b8939903c616cc41686a721fa416c11e83d508e615e402680c704ce10ca1ccd30121090e4e1f285a0871b0fac25943559526394a193c03f14f900f601e803b28ad08a637d86f51999015611489251ed608847c0402f80aa0f7c31d802e85fb4804a87843685af025c3dd887485a3117c65842a58076)) (q (ReplayFast.packedGroup 6 0xf5479d80d31e7a03fc79c848102ea03a47a087a31e7d03fe0698f3d1e7638cc0948ee1053e064c1ea859d01fe12647a08609272a3cfc0da8ef681ff04a414f83d502ea03a47a08f3f062e4d6a069cf3b1c6604a4770829f03260f54249817501d2034c7a08f3f04ca3ca2074c575025603a45a540d382560f540ba8f41053e16741578f1301a603fc39b871d0ac23bda164d57d0287050c4ad405383822b449058052851f072423d8ad4850b154c2b185b1113107de22982e8836310340d841f3883e140a0d3c79927f624ba0cac28f1699052e9e08b94824f04dc33291e08233187c1178b1a811b520c267805e80eb21dc439402591ae09ea00cd3b9003217641428075024e02349008119004a496c0eb814b032a03b40e992a90132032c17f84ab1139065692d81272772042c18e82a90c22170c5be414b811a480403a85d9050a496c1ea929b029504662ec8075050a006434f88e70b1d039e4458bdb032102362ec8075050a0064961810b0bb201d40938285258654649dc8dd5247a006418e85c1050e023434f858f1492169c2ef8bfe811b01d42ec93b91baa48f40938019050a4b0c18e82872a32170452486c10b4e31dc3548bff093e178c12140758bb20a1400c93b90d5a07dc03a834901ce3754acb808d07da0fa42a2809b032a13444fe805e811b176403a93b901ce3754acb834f06921a9c34d83610d5a00640fb8313050a15f42e08311011a16c4a5b40e780ea1764142920125021ab492d834f069200640fb86a70626170406680cb011a55040d3408d8b86039c4fe82cf006e0b242d340758bb21ab400c81f70d360a1403a920124b609541ac80ed1072026404b928b113a55043f982f90f8a213a03ac4090e1900662ec82852a2a0f549dc82d900ea164c04686ad003a18bc04895bd09c6052c00c925b27b653e4ac080ad03e6284200cd5bd1baa241c00c81f2811b01d416c81192402176414295150166075c18883ed07ba0232188c3d50622052a08cc5d900ea0a1418d834d06ae1b3c16c80b3019a032ca7c889b057101d62cd85d90166213c08c82d90afa4ee403a8dd511861fcc46b40758bb202cc427811905b215f406680cb057a0adc06f807515b50b661b886cf285253442a382d9024255141e984e707810dc62cd83710bb20a142be9491078e21342ec9515016648040eb84e7185602321e3c0910fa10dc62ec95150afa1a7c35686930c5e524404883612b7a2eac27384d105eb30ac02f41f785ea1ab49f3810b01da4b1c0fb808d09ce49dc257837112b6542a046c08d0607134402f41f78d4e14e4a9f408d8c96193c046859f04aa29d4084c8f708b220c2046c08d0c8e193c12a81090be656a4aa28015008a12fc4df818f08b9042632786df03ee042425b83ee8213138c1e786d4811b4d1c0468afd0082032c06683ef01be0f1c084408da68e1b7c0fb86470c9e02341f78661060629fc22e408da68e023447382bb02db07dc36a408d812202340b68099012e17743fe408da68e0fbc29793db077e119c0d584b909762194903808d0b69119e3fe84f70982191c233408d84a6524423382bd08d6162c046827888cf094ca4882bd011a09ec22ec255292203245238a4f00bd113e070930a886f2d3c71941cb96ea072c5c28525086e10fe12a89da8397072c5c843cd869621ba0e5cab5089e2e2c3208a33022e072c37c845d17260f345ae870323de2cd4a5f8b84879b11745c980ed16ea28cc2278b8b2b1210fc3ce850b0f9e2e3c1e689ea88bb28cc5ba894f0fce1e5cac48b5d082a117221bcb5d086e10fa227ca3313b6113c12a8b5c88c32c741df86f111a1113e5c8846f2b121e744068b6301562d1422788bf09be222a22ec2551361113e5c88ab509c22e1407b81390fc21cfc22781bf85ca06fa227d491168910fe2379392886f2d7451982ed1721105606189da846b0e1412b40c9819208d206ec415086d032606482a101b9105600b87f310090f465508aa50b9228c21bccaa7123e28d21b3c37907a107861b381e087a32e14045c3791712171c5b740538a42022c0448052879b118453143c7878e26621e0d34707dd0ee627f847685171054ad0422183b2009c30f828b0ddd05360a68221044608bc785433d8dc63cb20dbc2c1036d0ccea4c805e84d750a43ee426783b2099a08fc11f17b904ee0ee813a8423154410842298c8e09aa03bc01300ed05e637f822880f701ec0bc41818b2a0602042c01d01090c5601f853a85f7161c32f42898aaa0f32122c5b90ad908fe0488a70846f07645aa42338afe23020c5c18b285d08462ae83c083ff0a0c5d941f5891e22ea0ddc9d508ba113c418416b84da0b4a073c5c30485037614582a31ebd03260fa81bb051208d2034c87f03fe22b429e85070466051c0e980e700d257240b580c928b224d44948523124503260e980c90a0e1cf446880b50e2613941e8888726be2acc10880dd16920ee463c421193324b1a0b5c55d0aaa15ac21f882e80d3141c29e81ff10fe08cc073814703a61cf445688d10db217b4a0a928b00d205ac9c0846b09ca2acc757821082d7074c45680b511a2141c4558887115e0484456816b258d039e0a388ad11a2074c05a8a6301da039c11b95c90da217b411f88ab00bd08fe2aa856b2bc61fcc41942378972233403442338466147c2288b828467) (q (ReplayFast.packedGroup 6 0x8605684d10f320bfa00dc01b002602b42bf91a707de532425a401b815a15fc2ca85f30b3e007400d83bf0042017c040935c8043006c1308021004616542bf856d0c162f24271401b804200742f9801b015a0f4ca4883dd00be020465341238c86070a040c8f100f255f2010c2550042225a03fc56d048a181c30583872856085c03f805f11fa526203fc44903f624ec097825c8043165412a8251015a00742bf859f0be6008c13083bf0ada182c5e4812300420294040807f07b63d2c9ae82d902720bfa040c59504a209842bf859f077e008c2b6860b1792048c010860704aa02b400e838528561d64040805f11fa2e32040c01d004602b42bf831705fd008601180210036004c1c5838901010c5e268813984860abc11a8bc900fe048c1ed925c813f0c5c00e82ff015a15fc49f856d0c162f2409c82510432254c021809e8273095c3bc883125fe04e218bc0ad07de0eba17fc9db04aa072c17cc45317de03fa16cc90900be55f457b42cd916221aa15ac92f27ce4972146c0ad051900a6014925d025e242214fc5e90ed10a360c0853100bd0a1605f876884cb00dc02f858d030204ac4b6425b8c86092632b8c0b15a9090e49793e10f3107ee49793250f3107869ad896483a3263c2708a0c82b702843cc40fba00e0dac86940bd9792291a01ec03d1ec9016e2b1856b0c5e4f84a7c82f7077606ac02d40ad89d615fc1f683eb01f602b400b815b0f4607440f080bd17ca14d429786950d4213d433b83610ada1db430580a128760e34abe810b094a184a05ec3eb03a24bfc056825703a207840ad81fb0a5a0fe431b80ad002e15fc1a882f7017a18da0fdc3eb015a074497f92fa83c30fac0e880ad002e15fc44c86092ba2139a0e8c0ad112d07262bf82f682b702b40ad81c8817b139c05e897683930fac33a825682b70fb407d81c90afe11cc05685d9002e0fac0508d07112e0744190889902b610e44ed8aaf0c1601040d685cd28921ce445e84f883a3028403c86f1013e18dc0208738839302b41f680fb003a1c3c52981a981da028209cc9ff04ba110c22b82ed13b9046e9fe8ae0815b006407d83eb07da0954056957d0e1e3d2c5868212815b166c12a80fb07d60fb42bf81392b920dec36f85e918a204340d484e709f60a3405e87fd023602b446d82130392024435795da83935724368801913e61c4c5f2853514c2231c18e41a98032084c529419b8abe172c418413984aa131c30c8b4328e60724af5931481f70fac09c80fb04aa021c2cd857f0ef21b74087d5c90dbe17a462840fb8272095409c83eb098e15fc30c81d10336318ca39810f0cb657244f988110c12182c3f193b7035253bc27384a929c203ea0d4c50712e2578c12d419b827207441f584c70afe1864a9d8caf0a2a250cae489f30bbe1824305955b03c2066ca7780fa8273131c30c81a902724bb432d88130f2e47ec4e04139835207ec1f5889725fe15fc9ad801d027218dc9fe84e706a2474cae88b0311fa29ba09cc4c70c324bb432d88110fc6017409c815c83f7225c0d4801d07d64be402e808703f60d4c29b89db021a24220fdcb97021603d401b41a9a5da021c172877509a9060600e81810666394c14989148303007474781811d0a06a41ea83ed1d0610747318e5312622a5410e842f086246dc74341a98302544425a41899966118c07182ba822f47c40f740ab8156280c22a815c815709546368a9b01562ff417381cb048607ec0ae895f198a51dca31939318520dbc28392c701a202640058583031102ae5c281a918da47ec3ce880d0492331c66294770156045c614424982ba0cc428e947723f9090e0d48243161e057412484cf10b90926587815d0a3e1d1c0fd80cf0da9090e12a8c6c83f73214228815c83f3042c2d38036822f2a6c0fc8c6d022e2c3c076949123f632fc2a18cc4822f2a6c08b81cb03f231b419792f50f421d2c0fd41f984a224740fc8c6d25f2044ca8a8b0f1892280c0e580a90646057c3a181fba94605720fcca9b198a0bb4a33877500bd045e6248117069a2a6c0898c6d198a0bb437d826d29520ad465f80f109a6080a08bc117292232fa0d4ca9b04aa31b41768cc482eb244c2e140dd877e03720b6c10b106a00da0aec9f10117021c651817504aa3174176808b050603ea045c1a91942057463c8bf103f2022c059816c83f332845b7817500ba095462e94270f3e1fe412185e30bf106a66508b6f02ea017412a8c5d284e1e74406808719460bb437b958f193905d6651825518ba021c0ae8c7912721b540d492c7193a025c04c85dd08c1057622c8ca0829b0bac02f40f38a52440a00ec7d5003203cc9cd801d014103ce3ea80f30b361e8c0a68019002e17643b685b1062105363ea8019002e166c079939b075a1db4142889681e703cc462839681e74ae400c922d0a9e07e412b80f3075a4bfc00e80a10472005c2cd857f0ada057491a831d059a420482b9007162a07ec78c40f38a9e0074085854f0d3e163c00c922d0a9e07e412b801d002e15fc40285ad049217c4304860b179248d418e80f306b6291c86b90d30916561a074c2530372480420480e902ea497429e814c82eb0f5406181cb111603fc067854911422e3402f8879084a15d40b78dbb1ce503fe229808681d32d8c014925d0a2e0f9c0e340d39c6604a4770829f0326) (ReplayFast.packedGroup 6 0x158c303860b2855003e056801b04aa00ac02f80170042003c381857f04a2166c1818015048a0efc0174015815a003c00d8021003a0954015830300be010c35780148057005c010800f00361c0c056857f04a2166c0158057005e09140e484d080af13442b1863906a6010e92181a3034a49ec26b402b80560bfc007801b003a4be4056815b0ac6006c0078353256d00ae010859b0036094400b800f0e0602b42bf823d0eda0914304860b0c0a535c16a808d08be2602010c00f00361c0c056857f17ae098c462869707e209549218671034604e40d389da8037003c00d857f015a00ac129802104c6167ca6488c50d2e16542f7821900860b84465824305fd010e02f88fd12e90086007804301da0074056802b04a6138ca4884d100ae0bfc357852f0042090c0fd892f2bbe0fdc27a840480af02b4007802b04a6010c07684e32922134400e82ff00ae2acc04582df00ba021c9fc8aef056607ea02bc043003a15fc0158253015a138ca4882ff0b3613442f99347021e3064595808680870074056802b00be2fcc0218a5324e64d1c0748916808702b402f800f17e61344357809100ae526447882d9236e23f2015c017015a00ac021805f00ae0164043815d26ba136c16c8c6480b3005c2bf800f00561a5435083f1015a010c0c0805707de017c00e801b11e20b2428780370256016c02c823280b7149c052405991e21abc95c85bd15d21bac2c680ab08ae262202bc0ad00be003c357801d26d61c5ca4c4043801e00ac34a86a106c215fc3578017015a03b4021927300b6015c3bc808727f2097202bc00f005602b407686af003a015c26894911062115c4ea40438086134402c405ba56e4ae4305808080b302b4007801d00561abc076805782b60bfa015c01d015a00ac00a805700b22acc295405984ae17cc33a4057803a00ac00a84d129222b72021c01729220b640dd4015815a017c0c08a45015a017c13183d50afe17cc93980370256021c268804305f61ecca3b93470506005448b80ef0a66124c1fb8cb68087575444b402b815a22e400e80170056017c5f98a530be649cc01788cb00ad00be056857f047a182425e84d0805714ac00e800f002e00ac35c801b005e1004021870f0be617ba021c1a9001d00be0078017005603b4050800f01da0074056870f072a49cc0ac82ca805715fc15786970b360202007c57f00fe0abc017800f00b2048c08d82e3186618cc9ad80bd05660ebc2cd801d07aa006c056835f013e030c129821911c609dc0d68dd50056010c369819b0ef100ae141857f015a00ac02d80490be61b4c18491ab08d1027e02c83af003a01fc07c82ff001e15fc157802f0246046c41882e318664d6c05e82b305060f5400d80ad04ae240404f85f303761b4c1848bad0b964eec0d080d31d95048e0f180af29a20b4c3a0835e81f301fc0078059075e00bc00d9491015e15fc0568637056618cc0f081b5045217cc0d580470342048a02cc00f075e00bc03f801b0afe02b430c805f03020164a488637056600dc09580f902f618cc0d0817882f715fc02c80ad02f606ac0dad35b0c661814260417b8c3200bc0078059292202b402f818100fe18dc1598037025603e409183ae82f3078411485f3008d048e2bf859b077503e6431886d10fa048c43440efa0ba43fc0da901080b30604056800f005e01fc1898363056600dc30c805f02565464aa784cf143605e4256879b100601643b386c90d8e070c3468aa880b30de41e886410491003e0078251075e166c0568255002e00742bf8317001e17cc03f8251075e166c0568255002e0e1c00e802f003610fc619838b0432029402c8b7924b9016612a80a0801f02b412a8017075e0074017801b0afe0fbc9ad89650606540c04f80ad00fe006c0078251068a0bfc10a895280af02b430c805f051a06041f38a8314d6096c52c402f875e01fc00d857f015a046caed935b0c6e18cc61982b306a20d2c02b85f303c200bc04f8302805f15fc05695db00fe046c9ad8633186618dc14182b306a20d2c02b85f303c2006c10d801d07aa030c129830305c6157c07c847904020b3402c802f1ce639c42408e3c805f013c07790511f02429c01790a281df0de41e891ab09963fd202cd0a1209e240c0da8ff080af00742bf82af003602b41f780570366016407795450306159c268805f15661de2077c0ad261a06ec132405787de181426080ef0786015c43a817b0812225a077caf101de4c3404c804685b302b42bf81c907de098ca648837098507262ca83bf0b3d02f690b800f017901fe0e4807f0122006c056857f075e18dc17b83ef0e3653e203fc07f039349cc0e442cb815a0b64165415992c20562165c2cb2922286a16cc8a1084a21e212ec96700e901fe03f8091015a1c1412e801d063a0b6418d8263109616f41ea886f1e961a0c9ae833c863701fc382801b04ba0b645da809106360e2a16cc01d015a0b643a782fe863b007400d80ad0afe485c007863517922ed452382d8863702b42ca859107de12d212ec07f015a0074a4884e300be1c5cabe86e480ff0244056857f04aa0074128825d06360ebc49f8c3303c20efc03f431b86363d2c5fb89da86374d741e443178b3e0efc619807e84bb095400e80ad0afe17cc9ad87b509a20f2209cc0ad0afe098ca6483b3099902065e4876d148d))))) (q (q (q (ReplayFast.packedGroup 6 0x52ccaa2807901d1041e048823d13e60fec1f580e90449033640588dd03ad030e174845902b502de12a82df0091028e02482551855020612a804906561eb404082550f5a0cac02480a302f21b7c0eb896f04a609b40dc830a814709543d6832b0db219e433d81d72406001a040c86f07b9012610f8081268e0122040c0190102242402485f307da043402f810728ed020602483ed06650126024801906d9012604080c30146048c02490e720123a0c5348253001e08b4992905921a60c0459691cc80932f1404080a30246032c06180cd04a6003c05b812b029206e464a83a70f4e1c240aa88c90ed601247ee9061037a215c01b41559ca6398c7438293276a0fac7424149843a1dac347412387aa048c1f18c950439048e1ea8c9514d1028e0e584591262028caa490130ed63f72051c0c3201202dc6374081801e15dc0408123039611640514123921e24543b589191fb9022e020808a81e703cc80a4119840a2d0c173947282134e4c1674107889632dc26c95788163032c04c826f05ae217a051c93106e605bc0d0408191d20672038c03f0d0a126c0cd4035806a3952037c615180900d601a8e9300e23a7c20e806f1d0101c601a8e931d0201bc20392011d2d01be03780351d260a841b593bb092a126c24484a111223a6c74e8e99067e0a1a01ac581268e00d474f811b02463a040039545104e095416d4035a68e160493c8e31045e003c750828707ea0aac3af85c1050e38c421284a71d2e00d474e815302ba4d54007892a806b12cc7188157006a127c037c00f1d4101b688182952169019e30f8119020d00e6648806718ae1bec01c8afb01562a04a8d894501ee16dc0fc8203006e322c08a8c1d2952474c61d8c67055a4d9418c80b1008a434c24d90dc80cf019c01c8afb192202ac54080f705d60b945f68c1d022630ec09b92610646072a01ccc9101562a044a2803919261874033951b05d60b945f68c1d02262d9c96a8c3a80cf2a044a283bc807303b41de402da5d60d3c04286ba800f55146ea8007277200642be800f104e15f40b0826311ae48f42ea400785060424003802d2a8a37540c581a8805b12cc05b803907c6018c016902e80c708b41158f3e807312cc0618039251e2f7a01cc4b3018650ec01680631fc900b6259823112221dac7704007821255146ea818b01860a0c2cb8155000e06a405b802d2876395c7158071007201bc72781491cb500b60168e39194a3aaa016c19301021d7c3d792230aea38cc2128dc700da3a9412981b91cd9001e0aa859701860a0c016803103ce54743af8007009a003c39087af057a019c09780a302de488c77c92771ded028e83b8efb20e215e4286927720d100b62cb95451baa062c061802d1fca003c0d280b72876018ea36902e805b55146ea818b005a3b5c007876b034a3b82016c1090b2e55146ea818b018600b4051804d0ed6018c26482530e3e1ca494c81a70353003c0d240a3884a030c0078fe70ae21a1c0518adf1fc205247ed41a7a04e06e47f741558212165caa28dd503162ad40618283034e055401b81ad005a06a449e9013001e23ec80a868701462b7c0d541ad9ca6252ca728d751d0506ae7f58149201906a60b7956520bd069e7178edd1de647347924109818604240e58255001e116417c86028213094c00782bd0e9e55146ea818b02124f3c10a41098e9e06e412a87171baa55140488b2102d604242ce8bab07b906964b482bc83433f740f99008833b439c095c0c31d1e51b482f40a39ae210642d192a48017010400587bb014503a64bb94f881ab0f541b685972af602d412980d517d606e412a80e881ab0f54a4884e907c22124111947880c339549aa901f00c2408c803812f07ce046c00c81c680c34d5480f8e5507ce003c06a812b252217cc030412b81aa4d5480f90250b82408435d840e81ab0f541f4819d20424d1c030d0190b824d5480f8e551dbe06840a9838d1aea407414380d5001e04ac81280610f960ffa0d0d0190362406a0ced3550a7a407a0cdc4170fb5063e276828a82f7017c4848b8c82f30c4c3d6832b065a54cc440933c82b7314c0e382ed02b34bbc6484139818e0dca07ec0fd1d09048e00c811b90fe225c1f482fc821f139c18140fd88623a1a07cc00f019103bea48847525b6490201cc039187901a6034924681d33d2c0748a4b16c503a6629808705da4bf2071cb2d07ca0d52069c20d060d02f637f83a916bd02de0078576814b33f41c1822f0c89027e3a9819d0f0502361a382408117533c08540818aea07ba03fc01901f9016e32a812f05e10166103870e80af291c18140438086109421190fe80873c942108f22805f2ac4232402b89fa16048c38c09173e00ac1178b71052d00ae27e83d507d216048c38c09005e00ac8bf816f1d7900ae1fa8817005500be723816f1fa100ae2469151270a3aca010c0210056042c9c48341008a21149fb883d04a21b3c8c585bb0cfa26a43a68bd124b60ad2015c2a9135200849a382a904aa03f43cc86128043008412a810b27120d0497c93f704a21bb4367802b093a0104017918b0b5211f405b402f93522f44309402b8682042c078802b01c6063c9f1918b0b762fd44d48617133e0e645928a23039e284a015cc11079d008620d84fd057a0954608847d0f6d00762de85da80370fac97f40158c66) (ReplayFast.packedGroup 6 0x38bc0378e8d0ae61704729891501a2252424d813f08da15043d58e77054e1fc401a91b9060248e4743407180de3a347298071006a08b44bc839f037501c60b58e5300de3a349718e6900e20342037c16b0b8201bc0758e87082204840c08e53178a3a441d587b10ec2473c01a92e3043a22d2090c06f073e0482075c06f02d60e7c9b9812080df06f41cf85c101d6283c037815c81d705ac2e0817f26e606bc7298e8705061044037934501d60872037c39f030206d40c08e91092a017c0b58e2f00de3a1c337833f1d0906f61cf818118e901be1cf85c1141e05ac729891501a2186424a8c7500be0cfc0378e8503620f5a0b5c39f0b8205ac48a8e5307be3a0c0c08187036a0daa0b5c0371ca63a0c0c0816b1d2106ee0c081b59d063a4463a84a1093600dc6698e8c82d71074a4241218b82283c7418e53122a22d2068c1811d2102fe7178e691d0606d4729401d817e10ecae98109003a1674068827502d5005e090801680e3109c03841a385da0a3a0aac5e10415008e0aa8022805b037401640178346005a0dac2230789057e191815e80470b4401141b196e60d52002c4850009013e0278bd8835715d48f1854d250d053e22c814e82df117c0b740a38156117c05140e383b2038c1334189975a039a091c45f28ed040608084831ed10446055819b05d6048a06ec5d901ba055c0c483ed240204441884189aa82176405092f901ce4804142813481bb15f43f9811b001e175c2d88157026a044406e8189015606a6229815c829f116c03a40e981d2053a030c061202d04c60988437084a3aaa03ec4f5180a46942b184b1283201f40b493ce8263107c21b403d864e0c5401e4007800e04c2016c0070059046e003811a834f001c65641a5800e074206ec00701b905b6003816c8343001c11a4141800e0732088c0070221005e00b8140810b001c042419d800e100a0cdc0071409030600380c08327005c38d418b802e08f20bdc00725f505e6003876e82ef005c4194173800e22920b7c007132105ae00b8bc882cb001c4ed415b800e27020abc00710fd05560038aae8173005c05c414b800e2e5a0a4c0071081051e0038a00826b001c44b412b802e1932094c007286d048e00385048233001cad74117802e207a084c0072619041e00389d481db001c932409d800e0272075c00724a103a600b87ba8143001c05040e7800e095a072c0071315037e00389c881ab001c4ec40d1802e15b2067c0071339033600389b68197001c4fd40c3800e27b205bc007139902d600389a68167001c4fc40b1800e2742057c00713bd028e00389d68133001c4f04097800e273a048c00713e9023e00389ca8103001c4ca4075800e266a039c007141101a600389d280af001c5054049800e26ea023c00713c500ae00389e48047001c4fb4019800e281a00bc007002d002e11181170b09001e00384530015001e005800708a200e2003c00b000e006402380492a46508c1f780ad098e008c2ce95c910320dec12a84e7051211ac11d8f070426141c29a80b3021100660118049016a0844003800b008e4f6c00c8255077e53e427384d100be07dc0a5859d07d22acc29a852f0f7e02cc574843507ee08f43b6827100560b8a024c00b008e0954a39888b1686064498a948706dd011e00382550092015c98a8c2b008e4d2462a805e80af001c0e980cb012e0264011837b028e053c9a385dd1259012600381d30196008c12a83e907d6003c02383c3077e26644ac80df01ca0ae402b404784a6001c00c800b04aa222c6158a5311e2060c0dc88fc800f008c00395450032002c0348261009255f4023823c8093001c00995a8808f002c12a84e3296607da003c019008e0124003888b1baa551412a818b02321c5a003c00b111609540c880e7011e3c6400381188093011c00c8253016a4afc00580491216114c0e540498016095400381f6808f094c6ea80230032002c12a804900d202d496392bf00e63d2c387957d008e077c0fb84e312aa03444d58ae880e7094c00c8069016a4afc9638dd52a8a002c12a83ed019e05ec0fb84e3060a02cc1f495c880d3094c00582551856162444540498032002c02482ad02e60114839870e80930dd400c800b04aa167410980690015008e00c800b04aa008c2ac81e501220124944954505a602bc034d2792af9012600781e50572032409a400b84aa002c189804918a6137403440498032012412a826918560b7c12980e9010e002c03a934700e501d6aa282d302d60ab4028851680e7021c024825501d252440758c2b01a200641ea80b504d20b7c129800b17d601d41f581770bca4a2403982d480eb02d41298beb04aa548cae4837b00f21b7c36c80b3251253440588ac28017012406680b70092020407682550122021c00589870132025c40e87bb18561b5c36f88d12b92534c4148683078610b403a400b83a604140818751012e002a040c081016e03a40518dd90186006412a80491856259c06a40a3810202dc05980c3003203a411f92a70146307c0eb40c384aa012406180e904aa041c4378164820f020405980e90146572416e80d481030204074c049019b09543bc40818146020405b80cd01ab00d412a804904d2021c0978129050e03a42c0859d01aa056a074c0b5012257140748bab053e09c45e440e981a2094c04881b9020e)) (q (ReplayFast.packedGroup 6 0x2060e58b5712a20df4515407b87aa055a016c02d00bb039c0ab8019008f0fac02e402d825249dc0a5802d008e058400c81cb0eea034403d8006808f003c3ba81fe805b003c0a582510102023c01687bd04c60584274821929225144023408f96c6020600c816480f70f5400184570271019e5ad80fd170d017697f888a8033005c07383eb25fe00645a1404f9e7e45240638920808f03740a4812902f100ae5718b1700ea19941928858803715dc03793bb009e439a00bc4e7002a005c00d807508aa017200dc015002e114c02e4017810e071400a84c704a2524400d80170056066c07b804700ab117c2298090808f066c28d80eb008e1bcc6668e49067623ba023c0dd02a500ae26381c504a20054a48801b002e00ac07b851b10361f8439f81bf008e01a422a8c20808f117ca488453012d00ae042949101ba02ac22f80b105ca05b41a2890b01fe1b5200dc1c5098e0c8c09b801b0df253b42e2815c8037066c07b851b026e0c8c9fa87430e8a1e343ef853f0d7e1bf49498bc0802f028c07b8017189e117c06a40178a36206c3f0873f037e037c22f8c06802b011c016802b003603743a78017048e49ac0c2807b0aa6041408180150172033a00bc4eb001e00ac016804701ba1d3c0ea91ef02e6060436684e7020a047c19a8169002e094410b94f10315011e128802b005a03743a7814b03aa006c39a81b9068218dc2dd829b089e199c512402d86a20d1c016838703aa0ff40a58251001e08541a080c8805b0944007835102960d1c1c3802b03aa0374484809f02f2019c06082a3085e015444992d927060afc2aa94c907aa11041f58788805704a40078bcd0289006e0bd802d087604d200cc01908be006c00c80e702ae139cac5946a80370064073801b09cd007600e80e68037131c05583b700365244616401ba4c6055c9c9844d0a12562c65c8191028632f200cc0e702ae131c00d809900e60bb49c984e70166562c1db92630a12064402b81430031006e0738157098e006c01581a9076e139c023958b028d011e07381572922041c9c985090896562c0c88143019500ae273801b0102039c02380af2922023c1d0802b005a10eca39401b82b6131c931801a8167562c36a401b889602cc073801b02ad066606e8e57045e3aaa00ec15718560074271419780ce242432a925c83270d4c0a5418f965a08dc5f3418d868a052a031c0dd00c6010c118902e83070d340a54181856e462c0a5406181ba0184794822f221d05660ac845908b601ca036c1d900d905e6110890880df01bc80980052205010e0218f2882930ae4064814a828b05140c192f902964d240948085019220ac2e181490bb20d9c0374149829604a4064808503aa4be40a28183269220ac2e180370292524408741498156052c13d8ca91152065c9c080f3070e0aac1798feb2026092c2e48bbe828b4be40bc8129808a052c9f38cf325f204a40708637231504a602293e280f317240d34045a9f2010404281d506a24fdc92186cd0da2094402281b3029101169928045032610f409a404581ba05fc03c80450d7a0592042c01f068e028200fc181028a007c366830f025206041288145003e1b3418793e1010a30cc0b94129808204a20c0d4f902fb003c0b941798c6e05ce15482bd029505ae22f8b18810b1c0c1a4867101ba1ad4050808525d5055632a800f1eb5054e00783f281ff0efc08640e582fa0ada043c0e508aa021a072c0ff01c9050e01694ac824f199409b8369024e0b1c162819f2969049e33283690d96049c3c982c31955049e0e08126809f44a47dc804f1d5504fe47c86b482433c947ad8eed1eaa3cfc71c82a10725046e335866d031503f65c081a3145d03ae58b808900e5034620a8178805b4be40168189026900b6a00802d2471033e0b99314818b08e407340c3818602fe22f8038814f072c22f80ce8107031496840718152029ca0e406f890611fc823404587964a2c0aa404380c63b8200ac015053500ee76e803b0592000c08d8043122e35d40a99355006e295c78f87e5001e3c9a01dc045028600ec8ca40458236245c01dc909240200ec78d85f3161100ee1cf957c800b0aac01b40039ca601bc741811b008a06047488949000a000c74680711d1e00ec717808324ee017c24881ab03620c0491c8181007638bc041806f1d06046c48a80451d22252474785710b023a1c06883b0810701bc741811b008a3a444a48e8d00e23a3c01b8187093e06aa01dc06f1d06046c02281811d222524747800500063a349718083006e061c743803b19f24d24149400580de3a0c00293471c5d0016729806f1d06046c7478e690b4a011403881811d2225245ce400383023a440378e8302363a3c05f8e870b46011474680350d1601c472982a5045a0a9cadb8037000a33e43f78e89000646bc422818f0b9d02fe05f8037008a3a340378e8324ee14f402f40bf808a03c40378e8300e20a740c64045830201bc7419347017e01bc741804501fa03ac1ea819881fb0a0c92781b081d701bc741811b122a06b405f40d18f020fa407e40bf9d2200dc05f807100de3a0c08d8e8f269203b402f80351ca612641ce40bf9c5e00dc748807100de3a0c08d8e8f1ca6061c2538e8702a63a24246815c80e301bc741811b1d1e102c4a5829d1d0d01be03780dd1d1d01be1cf8071017e) (ReplayFast.packedGroup 6 0x59c08b80e88023037402980a504bd0026008800504a20a0c007800104b2006c2af844703d21d743fb8597001201fc2ce802104e6062c0fe802880430004012934d0bf6186c1e784f100a1006e008800504a209642af8597008e0022008d49104da09c400282510002003c15e80f1050608e43ba801b004201fc2cd859d0aee1b0c0f487570ec603bc00883b908c633f408c827f07050046278806717f20042010cb6916ae28ac06b8b6480370f5413184c5263248841274009839602f405a8b3d16ae2da4515811d1b02527a003cb3d010204545154005800a0004073817d005a04a400780dd0296026c00980210076012c4ba40058506000400482b101ce037402285770efe07b43af87af000a00f400340058012000407380450efe0a0c15880dd0aee07b43ae87950ebe1ebc00293f70d9e0ddc08280f102a20964089827104d601ac3ba80592932524400d83430eca144c2868486803f131c056809a800b00240708001000a467401f814b005a09f413c80dd006a004c2ae855501ce167c00f802107aa0a6c49b8716807f0024002919d00020a0c01f80e7008a03743bf857703da1d7c3d78007800e01663cc829b0966506c029c06300c10146873880f21d100fe002803d89d60064003c1cb08be001a002c0090002003c002814b01ba00d4073812900770a6c1508716806b052c009803f01ba15dc04d81eb0ebe00d414c82a722063034428862519e600ea01ac7af0e4200d4a0d83e520ca07c486e4005a922003c00480f100020964141881504e21dd4073804501ba006c01b800515ca08ac11687a902aa1c5a01bd243143a299200dc77f0aee07b43af87af006a006c030829b283607ea00dc0350efe006c5c681b9223a3cb488d910b212610ac041401b8aee07a43ae878b057e243400d80ef0329006e01a836b01f6264c02d911080270dfc63e9110801300040be400582de072a000c001055a003c92780130012001400d92d9011a042a00dc001055a11f4016949120e6118c0438111021d001600082ad249e004c00493e708fa003c01680dd000a062400d80a50a01006e0a58b4703960f3c5bd40119b9e4162004c2ad060231c410d400582ae524400082ad249e0044016818915e100060078009000201ec06e800500f600240008283010e006c01e825e800b052c06d8483000a00dc24b82ab01e500f607682ba803702240018ea9025a390a004c00100f6002402e808500360054050401b800213c40768174801300140a580010012006c0ab80191115006e02880e680130d44050400181ba00040ab83d50012014c05484f1030e120c037808f045e02443168ef2801315ec1ea803d003207ac27895490ebe1ebc004805900ed002645186e10745000606e800502ae0f5401e857703da1d7c39d872100120274044856100ca3dd40008f72801315dc01e800503da1d7c390815707aa076c1f5801b1e9604c4abe8db1016209fc06395ab167644a4004870a8037055c1f58577007a00140f6875f0e420f5400d807104fe02c478d407182ae0f541f5801b0032001401e831304b238cc2538ea51b6239b40388280800b120c002829081633b2c9c28f348153014c12f409d8006390c754812d010d022690e896280e315dc0f6875d0f161d7c39687570f8e000c66f8e331d563ab473685f70bea002c54c8d2d266601c433f81c119561f34093878f05de194c410407797360d94453405383ea18941da405182121a045d64029841e2ee2011c0dd02a2022404f801900a60284007809902420fbc03b8251010e00a40118135063e0cec02885210ad2063404e407781ba006404c800f0b3a0f5407380430e0a01dc1b1835f01a60a0c107812b0c1a0294171824c813b3cb401a812f1e3101de0c480a880a7027403b805301ce003c0448135175a10ec6d89239004e060a054c0dd032e4c5204ec151014101de007817302a20374044809f001e014c53b80e70032010c03b809c80870a6c3cc891109661c5c04c83290085014e02983530296027c00c8251010e03d402480a90626003c06e83f30e0602242cd859d02ee141c0b187430e92057c399863d187e014401481290122023a029c00f01ba1c0c029809e815f13441df814081570944024409f88b602fa029c11b0d690126024845f1782039c04f80530092117c5e140a786a2052a04fc049013e117c521409f813e052c1a9804901ba138405782e5014e02ac22f8ba8815f012422d80a709c2017c00b80be813f012404384e105d64be404f828301ea017c01680368157044ca4884e703f5014e0298048814702143cc40498092114c06640538156039c029845f01ba290c27080a302960d440e5801500be0b945d483cd03f5028e17581cb066e1b1448e405380a6027e22f8ac680a7039c04f814b014602ac22f88cf11a6290c5d784e100a5028e1a28113010a028c055c45f1781028e053845f01120cec77a8a4317523c64160872a813f117c5e083391485026e0a585a9005a05ca04cc0990142055c1f483ed1aea021c06e816511421524014822f021a21e404f409982ae0fb41f4800f013235d40b9814906a2026c0a584d1011d027e0a0805e8133055c1f480e725fe0fb45a1814105e9025e2e380c2812304bc298408f8202017a041c57903de1d6c3f8875f0e5a1d5c3e3800b153234b499988090105))) (q (q (ReplayFast.packedGroup 5 0xb2400d800b192e23cca45841308520f642b2914f070201f48a9400580260004002800f12ae0602002c00700620024141800101320014007857703da1d7c3ae87af0f16007ca1280071091007e87390bf20d245048a482c100b5001604c800700120a0c0568577000a4eec8739069009a013a002c0990002001c05685770062002414181ed0eae1d7c3d7801f0e5a00140104025a17e452483485652275008644683e3018e42fc8348093036d007e1c88f3e8037439c85f91290ba641a2005cf5b1df63cfc78a8f250a223d0a003c00f0036001c04c803100120a0c5a5875f0f5e004c000818112ae004400980010302255c04c807b000e00c4004828316961d743c5800a80370024141807b2776001c04c803116961d743c580130002003c0c0801b04720094117822300424b8c00f4025800200c4004828316961d5c9dd81810eba1e2c3e3827f00424b8c9448209003d006e0048283277600c45a5875d0f16039c094800b84fe0082003c0990026002400080ad0302255c003807b00160fac01c80272afe172c1a9945c801701ec0038013000202b40c089570132002c01486250035002e03d800700260004056818112ae026401281b91e95001e0098001015a131c04c80f100120a0c03d93bb00160944002802907d6089c0034029847200040c08957006200241418b4b0eae1d8c13f94948017002414193bb000202b40c0895700622d2c3ab876301ce06841a2827f001600a41f5802e80533bdc79a8f1b0ba63c4a012c0990026009413f801a804f025c01c401b813200c4004828316961d7c3d787570efa1c24009800106ba1c3c91191cd088a006a012c00905064eec018827f001700241418b4b0eae1df42ba80011e823c4c780800b1dee17fc2d2813b0035007e000909f209a426c83e801f210500860008f411dee3c6c7898f3b003f19540978d5c801715d47a08f011e7a1a14005401b9e823bdc78d8f131e6a159419f8f3880270004007814880231faca0d854a8013052c0008009001e462a004c14b002200b406e809927ce003c0044011800203e2004c001004e01b40718625031d001600c815680030264002800902960374007800100764f940b940058012052c00780050002094400f809b0026271c001856f08fa0f3a004c001001e0a0c004815707aa006400d82bd008a166c2ce80108037037402987990b420a6a008c001000a055c00c82bd01c20a0c00d8021020a004413980bb031500460ab801907aa03740008025269a158c008817f27f6118c17188fc804303740508717033a010a00dc001000a055c1ea8019057a0a0c13880ef0d860044045804102e2) (ReplayFast.packedGroup 4 0x1d8c3918dcf00ca02bc0144009803a055c1ea80c50022002402f8b8d0946517c01483bf111500261f5802c800b004c0038009004a0ca4002402d805a222a018c13f029500be11c81fa805b4bfc024400180023f8a014c0012015009e0009008804b00048174021800240aa00fc0012025006e0008e5c802700047f2401180023f72006c0012085002e00090148013000472f400780024102002d0470003003c00280010302255c0a4400581ba02643bf8005000600241418001001e15dc0f687570ebe1d743b1877d0e5a1e2c0ab800b1cce39e47198ead000e0b040cc85ff07d64fcc7548131001a036432a80951aba2004177813309e5002e0ab83d501320014004828302624eea003c005000600047338e790ba63a8a002c0dd001e004c0048001000a039405040058062002414180990aee07b43af87af00160014008800b0132001c0188009050615dc0f6875d0f16000400f400b8132001400980090506000400d800b001e0fac0c085770072255c1ae8457251d002e00d80130132001c00482830002003c66481810aee10cc4ab80c70015006e0098099000a001c01880090506000400781810aee255c0f682c90eae1df400d8f4b0e1e11c41f18024803700c400482830132004c0038005001e15dc0f687570efa1d8c000818112ae)) (q (ReplayFast.packedGroup 3 0x48c03c81a4800b001400f40018012059406e800f0026017c000801b009a002c04c8021000e232400d400b8006006c04c802100660e3c000804d03ba03740558011031a029c189800f001a001c2bb8023001605ac1ea8087039e117c22a802b0cfe0e940928ae3061a1e9c09e95a68013000c0b280dd001e004c00a80190016021c001801902b2005427494910012015c03a80690a420e6a004c0dd08b20024300801e8027000c0c98703006e0fcc01840118006028c017400b8046117c0a78038801311640ac82e508be02da001c157003a000c1ea80c500120064007801100be0264005804d004e2f14a0d87a70f62) (q (ReplayFast.packedGroup 1 0x1ca002c00302ca055c00480548003000c0b2809f002e000400292e88013005c003c001000b021c270814c8003037404c800f002605940048001000a) (ReplayFast.packedGroup 0 0x181650002055c00b8005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29133 : (runProg 6 (evenMask 217) (s29133,get4 s29133 0) p29133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h84 h86 h88 h102 h104 h106 h112 h116 h120 h124
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3845,(R Z7217 u82 82),(R u1 Z3 1)⟩,⟨Z1025,Z4882,Z1025,Z1025⟩,⟨(R Z1920 u102 102),Z5587,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2927 49),Z6616,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4118 u76 76),(R Z7423 u92 92),(R u65 Z238 65)⟩,⟨Z1287,(R (R Z5018 u76 76) u120 120),Z1287,Z1287⟩,⟨Z2140,(R Z5760 u102 102),Z2140,Z2140⟩,⟨Z3188,(R (R Z6818 u68 68) u92 92),Z3188,Z3188⟩⟩,⟨⟨Z484,(R Z4480 u102 102),(R Z7684 u92 92),Z484⟩,⟨Z1478,(R Z5159 u102 102),Z1478,Z1478⟩,⟨Z2344,Z6062,Z2344,Z2344⟩,⟨(R u63 (R u48 Z3274 48) 63),Z6936,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z716,(R Z4738 u76 76),Z7851,Z716⟩,⟨(R Z1630 u24 24),(R (R Z5397 u86 86) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6274 u83 83),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3559,Z7080,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7244 u82 82),(R u65 Z28 65)⟩,⟨Z1082,(R Z4920 u76 76),Z1082,Z1082⟩,⟨(R u40 Z1938 40),(R (R Z5622 u102 102) u120 120),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2979,Z6694,Z2979,Z2979⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4188,Z7459,(R (R Z297 u86 86) u102 102)⟩,⟨Z1303,(R (R Z5044 u76 76) u120 120),Z1303,Z1303⟩,⟨Z2156,(R (R (R Z5799 u102 102) u106 106) u120 120),Z2156,Z2156⟩,⟨Z3215,(R Z6838 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),Z4550,Z7732,(R u79 Z557 79)⟩,⟨Z1507,(R Z5316 u86 86),Z1507,Z1507⟩,⟨(R u48 Z2364 48),(R Z6122 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3357,(R Z6977 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),(R Z4786 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1729,Z5431,Z1729,Z1729⟩,⟨Z2700,Z6406,Z2700,Z2700⟩,⟨Z3618,Z7119,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4002,(R Z7285 u82 82),(R u65 Z66 65)⟩,⟨(R Z1151 u24 24),(R (R Z4959 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5679 u102 102),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u63 Z3024 63),(R Z6737 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z349,(R (R Z4306 u86 86) u124 124),Z7596,Z349⟩,⟨Z1343,Z5089,Z1343,Z1343⟩,⟨Z2238,(R (R Z5841 u106 106) u124 124),Z2238,Z2238⟩,⟨(R u63 Z3233 63),(R Z6883 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4612 u102 102) u120 120),Z7761,(R u79 Z645 79)⟩,⟨Z1525,(R (R Z5345 u86 86) u106 106),Z1525,Z1525⟩,⟨(R u49 Z2509 49),Z6166,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,Z7000,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z760 15),(R Z4817 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1797,(R (R Z5506 u120 120) u124 124),Z1797,Z1797⟩,⟨Z2753,(R Z6476 u92 92),Z2753,Z2753⟩,⟨Z3670,Z7147,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z163,Z4048,(R (R Z7342 u83 83) u92 92),Z163⟩,⟨Z1247,(R (R Z4988 u76 76) u120 120),Z1247,Z1247⟩,⟨Z2083,(R (R Z5722 u102 102) u120 120),Z2083,Z2083⟩,⟨Z3124,(R (R Z6763 u68 68) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4418,(R Z7646 u92 92),(R u65 Z440 65)⟩,⟨Z1400,(R Z5129 u102 102),Z1400,Z1400⟩,⟨(R u48 Z2261 48),(R Z5990 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3258 127),(R Z6907 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,(R (R Z4664 u106 106) u120 120),Z7804,Z695⟩,⟨(R Z1551 u86 86),(R Z5372 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2533 113),(R Z6214 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,(R (R Z7041 u82 82) u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4856 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1829 40),Z5536,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u63 Z2814 63),Z6538,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3760,(R (R Z7180 u82 82) u83 83),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R (R Z7228 u82 82) u92 92),(R u1 Z9 1)⟩,⟨Z1046,(R (R Z4901 u120 120) u124 124),Z1046,Z1046⟩,⟨(R u40 Z1926 40),(R Z5596 u124 124),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2946 113),Z6656,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z261,Z4138,(R Z7432 u92 92),Z261⟩,⟨Z1291,(R (R Z5023 u76 76) u102 102),Z1291,Z1291⟩,⟨Z2144,(R Z5773 u106 106),Z2144,Z2144⟩,⟨Z3196,(R (R Z6823 u68 68) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4496,Z7691,(R (R Z507 u76 76) u106 106)⟩,⟨Z1494,(R Z5164 u102 102),Z1494,Z1494⟩,⟨(R u48 Z2349 48),Z6082,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3318,Z6941,Z3318,Z3318⟩⟩,⟨⟨Z720,(R (R Z4744 u76 76) u106 106),Z720,Z720⟩,⟨(R u88 Z1652 88),(R (R Z5402 u86 86) u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2594,(R Z6290 u83 83),Z2594,Z2594⟩,⟨Z3579,Z7102,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7251 u82 82),(R u65 Z32 65)⟩,⟨Z1086,(R (R Z4941 u76 76) u86 86),Z1086,Z1086⟩,⟨Z1942,(R (R Z5635 u106 106) u120 120),Z1942,Z1942⟩,⟨Z2987,(R Z6713 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z308 15),(R Z4262 u86 86),Z7484,(R u15 Z308 15)⟩,⟨Z1307,(R (R Z5056 u76 76) u124 124),Z1307,Z1307⟩,⟨(R Z2214 u47 47),(R (R Z5808 u102 102) u120 120),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3219,(R Z6843 u68 68),Z3219,Z3219⟩⟩,⟨⟨Z579,(R Z4562 u106 106),Z7739,Z579⟩,⟨Z1511,(R Z5329 u86 86),Z1511,Z1511⟩,⟨Z2368,Z6130,Z2368,Z2368⟩,⟨Z3375,Z6982,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4790 u86 86) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1736,(R Z5440 u120 120),Z1736,Z1736⟩,⟨(R u49 Z2718 49),Z6420,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3633,Z7124,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z4012,(R (R Z7295 u83 83) u92 92),Z88⟩,⟨(R u88 Z1159 88),(R Z4968 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2037 40),(R (R Z5690 u106 106) u120 120),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3057 127),(R Z6744 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4332,Z7618,(R Z374 u24 24)⟩,⟨Z1355,Z5102,Z1355,Z1355⟩,⟨(R u48 Z2243 48),(R (R Z5860 u120 120) u124 124),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3241 63),Z6890,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4618 u102 102),Z7768,(R u79 Z656 79)⟩,⟨Z1530,(R Z5352 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2514 49),(R Z6176 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3455,Z7012,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z764 15),Z4826,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1809,Z5511,Z1809,Z1809⟩,⟨Z2768,(R Z6490 u92 92),Z2768,Z2768⟩,⟨Z3704,Z7159,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4070 u76 76),(R Z7360 u83 83),(R Z167 u20 20)⟩,⟨Z1259,(R (R Z5000 u76 76) u124 124),Z1259,Z1259⟩,⟨Z2108,(R Z5730 u124 124),Z2108,Z2108⟩,⟨(R u63 Z3140 63),(R (R Z6781 u68 68) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4434 u102 102),(R Z7651 u92 92),(R u65 Z449 65)⟩,⟨Z1407,Z5138,Z1407,Z1407⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z6012 u68 68),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R u127 Z3262 127),(R Z6912 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z704,(R Z4684 u120 120),Z7811,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5380 u86 86) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6226 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,(R Z7048 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R Z886 u20 20),Z4860,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u116 Z1847 116),Z5541,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u127 Z2846 127),Z6552,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,(R Z7189 u82 82),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R (R Z7234 u82 82) u92 92),(R u65 Z19 65)⟩,⟨Z1065,(R Z4906 u76 76),Z1065,Z1065⟩,⟨Z1930,Z5600,Z1930,Z1930⟩,⟨(R u113 Z2955 113),Z6668,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z268,(R Z4154 u102 102),Z7438,Z268⟩,⟨Z1295,(R (R Z5028 u76 76) u102 102),Z1295,Z1295⟩,⟨Z2148,(R (R Z5786 u120 120) u124 124),Z2148,Z2148⟩,⟨Z3201,(R (R Z6828 u68 68) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4510,Z7696,(R (R Z511 u76 76) u106 106)⟩,⟨Z1499,(R (R Z5176 u106 106) u124 124),Z1499,Z1499⟩,⟨Z2353,Z6096,Z2353,Z2353⟩,⟨Z3324,(R Z6959 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),(R Z4752 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5415 u86 86) u120 120) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6310,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3595,(R Z7109 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3971,(R Z7256 u82 82),(R u1 Z38 1)⟩,⟨Z1096,(R (R Z4946 u76 76) u86 86),Z1096,Z1096⟩,⟨(R u40 Z1978 40),(R Z5654 u102 102),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3009,(R Z6720 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z328 79),(R Z4276 u86 86),(R Z7568 u92 92),(R u79 Z328 79)⟩,⟨Z1324,(R Z5077 u86 86),Z1324,Z1324⟩,⟨Z2219,(R (R Z5815 u102 102) u120 120),Z2219,Z2219⟩,⟨Z3223,(R Z6858 u68 68),Z3223,Z3223⟩⟩,⟨⟨Z588,(R Z4580 u120 120),Z7744,Z588⟩,⟨Z1515,(R Z5334 u86 86),Z1515,Z1515⟩,⟨(R (R Z2397 u106 106) u112 112),Z6140,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3392,Z6990,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4796 u86 86) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1761 u102 102),(R Z5457 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2732 113),Z6442,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3641,Z7129,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4024 u106 106),(R Z7305 u83 83),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4976 u76 76) u120 120),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5707 u124 124),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R Z3068 u124 124),(R (R Z6751 u68 68) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z406,(R Z4358 u120 120),Z7632,Z406⟩,⟨Z1383,(R Z5112 u120 120),Z1383,Z1383⟩,⟨(R u48 Z2249 48),(R Z5958 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3250 127),Z6896,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,Z4632,Z7782,Z671⟩,⟨Z1538,(R (R Z5360 u86 86) u120 120),Z1538,Z1538⟩,⟨(R u113 Z2525 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,Z7026,Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4831 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1815,Z5520,Z1815,Z1815⟩,⟨Z2778,Z6510,Z2778,Z2778⟩,⟨Z3722,Z7165,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4086 u76 76) u102 102),(R Z7390 u83 83),(R u1 Z213 1)⟩,⟨Z1265,(R (R Z5005 u76 76) u106 106),Z1265,Z1265⟩,⟨(R Z2130 u106 106),Z5746,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3154 127),(R Z6787 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,(R Z4458 u120 120),(R Z7665 u92 92),Z459⟩,⟨(R Z1418 u20 20),Z5143,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2312,(R Z6026 u68 68),Z2312,Z2312⟩,⟨(R u63 Z3266 63),(R Z6917 u83 83),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,(R (R Z4722 u120 120) u124 124),Z7833,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5384 u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6234 u83 83),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3527,(R Z7057 u83 83),Z3527,Z3527⟩⟩,⟨⟨Z934,(R (R Z4869 u102 102) u106 106),Z934,Z934⟩,⟨Z1894,(R (R Z5552 u102 102) u106 106),Z1894,Z1894⟩,⟨(R u127 Z2852 127),Z6564,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3813,(R Z7193 u82 82),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R Z7239 u82 82),(R u65 Z23 65)⟩,⟨(R Z1072 u86 86),(R (R Z4914 u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1934,Z5607,Z1934,Z1934⟩,⟨Z2965,Z6682,Z2965,Z2965⟩⟩,⟨⟨Z284,Z4168,Z7443,Z284⟩,⟨Z1299,(R (R Z5036 u76 76) u106 106),Z1299,Z1299⟩,⟨Z2152,(R (R Z5793 u102 102) u120 120),Z2152,Z2152⟩,⟨Z3211,(R Z6833 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z550 79),(R Z4526 u106 106),Z7722,(R u79 Z550 79)⟩,⟨Z1503,(R Z5191 u120 120),Z1503,Z1503⟩,⟨(R u48 Z2360 48),(R Z6106 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,(R Z6971 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),(R Z4761 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5421,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6336,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R Z7114 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3986 u86 86),(R Z7270 u82 82),(R u1 Z42 1)⟩,⟨Z1129,(R Z4952 u76 76),Z1129,Z1129⟩,⟨(R Z2025 u104 104),Z5662,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6729 u68 68),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4286 u86 86) u106 106),Z7583,(R u79 Z341 79)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5085 u86 86) u120 120),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2230,(R Z5829 u120 120),Z2230,Z2230⟩,⟨Z3227,(R Z6874 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4594 u102 102) u106 106),Z7755,(R u15 Z622 15)⟩,⟨Z1519,(R Z5340 u86 86),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6154,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3417,Z6995,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z754 79),(R Z4806 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,(R Z5489 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2743 113),(R Z6454 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3651,Z7135,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4040 u120 120),(R (R Z7333 u83 83) u92 92),(R u65 Z129 65)⟩,⟨Z1235,(R Z4981 u76 76),Z1235,Z1235⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5715 u124 124),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3094,(R (R Z6755 u68 68) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z423 1),Z4384,(R Z7638 u92 92),(R u1 Z423 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5118 u102 102),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u48 Z2255 48),(R Z5978 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3254 127),(R Z6902 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,Z4648,Z7792,Z690⟩,⟨(R Z1547 u86 86),(R (R Z5364 u86 86) u102 102),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2529 113),(R Z6196 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,Z7032,Z3489,Z3489⟩⟩,⟨⟨Z811,(R Z4847 u124 124),Z811,Z811⟩,⟨Z1822,Z5531,Z1822,Z1822⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6526,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,⟨Z3737,Z7172,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4096 u76 76) u106 106),(R Z7411 u92 92),(R u65 Z227 65)⟩,⟨Z1282,(R (R Z5012 u76 76) u102 102),Z1282,Z1282⟩,⟨Z2135,(R (R Z5754 u102 102) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3165 127),(R Z6808 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z475,Z4470,(R Z7678 u92 92),Z475⟩,⟨Z1465,(R Z5148 u102 102),Z1465,Z1465⟩,⟨Z2329,(R Z6038 u83 83),Z2329,Z2329⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6927 u83 83),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z712,(R Z4730 u124 124),Z7842,Z712⟩,⟨Z1625,(R (R Z5389 u86 86) u102 102),Z1625,Z1625⟩,⟨(R u49 Z2550 49),(R Z6254 u83 83),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3538,Z7069,Z3538,Z3538⟩⟩,⟨⟨(R Z938 u20 20),(R Z4876 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1912,(R Z5559 u106 106),Z1912,Z1912⟩,⟨(R (R Z2881 u24 24) u52 52),Z6588,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3829,(R Z7200 u82 82),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R Z7225 u82 82),(R u1 Z4 1)⟩,⟨Z1037,(R (R Z4886 u106 106) u120 120),Z1037,Z1037⟩,⟨(R Z1922 u102 102),(R Z5589 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2932 49),Z6622,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4120 u76 76),(R Z7424 u92 92),(R u65 Z239 65)⟩,⟨Z1288,(R (R Z5019 u76 76) u124 124),Z1288,Z1288⟩,⟨Z2141,(R Z5765 u120 120),Z2141,Z2141⟩,⟨Z3190,(R (R Z6819 u68 68) u92 92),Z3190,Z3190⟩⟩,⟨⟨Z491,Z4482,(R Z7687 u92 92),Z491⟩,⟨Z1479,(R Z5160 u102 102),Z1479,Z1479⟩,⟨Z2345,Z6064,Z2345,Z2345⟩,⟨(R u127 Z3294 127),Z6937,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z717,(R Z4740 u76 76),Z717,Z717⟩,⟨(R Z1631 u24 24),(R (R Z5398 u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2572 113),(R Z6278 u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3572,Z7081,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7246 u82 82),(R u65 Z29 65)⟩,⟨Z1083,(R (R Z4938 u76 76) u86 86),Z1083,Z1083⟩,⟨(R u40 Z1939 40),(R (R Z5623 u102 102) u124 124),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2981,Z6696,Z2981,Z2981⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4258 u86 86),Z7477,(R (R Z298 u86 86) u102 102)⟩,⟨Z1304,(R (R Z5045 u76 76) u124 124),Z1304,Z1304⟩,⟨Z2189,(R (R (R Z5800 u102 102) u106 106) u124 124),Z2189,Z2189⟩,⟨Z3216,(R Z6839 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R Z562 u76 76),(R Z4554 u102 102),Z7735,(R Z562 u76 76)⟩,⟨Z1508,(R (R Z5320 u86 86) u106 106),Z1508,Z1508⟩,⟨Z2365,(R Z6124 u92 92),Z2365,Z2365⟩,⟨Z3359,(R Z6978 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z743 79),(R Z4787 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1730,Z5432,Z1730,Z1730⟩,⟨(R u49 Z2706 49),Z6408,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,Z7120,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R Z7286 u82 82),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),(R (R Z4963 u76 76) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2033 40),(R Z5680 u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3025 63),(R Z6738 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,(R (R Z4308 u86 86) u124 124),Z7603,Z353⟩,⟨Z1344,(R Z5093 u102 102),Z1344,Z1344⟩,⟨Z2240,(R Z5846 u106 106),Z2240,Z2240⟩,⟨(R u63 Z3234 63),(R Z6884 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4614 u102 102) u124 124),Z7762,(R u79 Z646 79)⟩,⟨Z1526,(R Z5346 u86 86),Z1526,Z1526⟩,⟨(R u49 Z2510 49),Z6168,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,Z7007,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z761 15),Z4818,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1798,(R Z5507 u120 120),Z1798,Z1798⟩,⟨Z2757,(R Z6478 u92 92),Z2757,Z2757⟩,⟨Z3697,Z7150,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4050 u76 76),(R Z7351 u83 83),(R Z164 u20 20)⟩,⟨Z1248,(R (R Z4989 u76 76) u124 124),Z1248,Z1248⟩,⟨Z2084,(R (R Z5723 u102 102) u124 124),Z2084,Z2084⟩,⟨(R u63 Z3127 63),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4419,(R Z7647 u92 92),(R u65 Z441 65)⟩,⟨Z1401,(R Z5135 u120 120),Z1401,Z1401⟩,⟨Z2262,(R Z5994 u68 68),Z2262,Z2262⟩,⟨(R u127 Z3259 127),(R Z6908 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z696,(R (R Z4666 u106 106) u124 124),Z7807,Z696⟩,⟨(R Z1552 u86 86),(R (R Z5373 u86 86) u102 102),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2534 113),(R Z6216 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R Z7042 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4857 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1831 40),Z5537,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2815 63),Z6540,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3762,(R (R Z7183 u82 82) u83 83),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R (R Z7229 u82 82) u92 92),(R u1 Z11 1)⟩,⟨Z1048,(R Z4902 u120 120),Z1048,Z1048⟩,⟨(R u40 Z1927 40),Z5597,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2947 113),Z6658,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z262,Z4140,(R Z7433 u92 92),Z262⟩,⟨Z1292,(R (R Z5024 u76 76) u102 102),Z1292,Z1292⟩,⟨Z2145,(R Z5776 u120 120),Z2145,Z2145⟩,⟨Z3197,(R (R Z6824 u68 68) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4502 u120 120),Z7692,(R (R Z508 u76 76) u106 106)⟩,⟨Z1495,(R Z5169 u120 120),Z1495,Z1495⟩,⟨(R u48 Z2350 48),Z6084,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,Z6942,Z3319,Z3319⟩⟩,⟨⟨Z721,(R (R Z4748 u76 76) u120 120),Z721,Z721⟩,⟨(R Z1655 u92 92),(R (R Z5405 u86 86) u120 120),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2607 49),Z6298,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3585,Z7106,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R Z7252 u82 82),(R u65 Z34 65)⟩,⟨Z1093,(R (R Z4942 u76 76) u86 86),Z1093,Z1093⟩,⟨Z1943,(R (R Z5636 u106 106) u124 124),Z1943,Z1943⟩,⟨Z2989,(R (R Z6714 u68 68) u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z314 15),(R Z4263 u86 86),Z7485,(R u15 Z314 15)⟩,⟨Z1308,(R Z5074 u86 86),Z1308,Z1308⟩,⟨(R Z2215 u47 47),(R (R Z5809 u102 102) u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3220,(R Z6846 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z580,(R Z4564 u106 106),Z7740,Z580⟩,⟨Z1512,(R Z5330 u86 86),Z1512,Z1512⟩,⟨Z2384,Z6132,Z2384,Z2384⟩,⟨Z3376,Z6984,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z747 79),(R Z4791 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1737,(R Z5441 u124 124),Z1737,Z1737⟩,⟨(R u49 Z2719 49),Z6430,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,Z7126,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4014 u102 102),(R Z7296 u83 83),(R u1 Z89 1)⟩,⟨(R u88 Z1165 88),(R Z4969 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z5691 u106 106) u124 124),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z3061 127),(R Z6746 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4334 u102 102),Z7622,(R u88 Z382 88)⟩,⟨Z1356,Z5103,Z1356,Z1356⟩,⟨Z2245,(R (R Z5866 u120 120) u124 124),Z2245,Z2245⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6891,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4620 u102 102),Z7770,(R u79 Z657 79)⟩,⟨Z1532,(R Z5353 u86 86),Z1532,Z1532⟩,⟨(R u49 Z2515 49),(R Z6182 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,Z7014,Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4827,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1812,(R Z5514 u106 106),Z1812,Z1812⟩,⟨Z2769,(R Z6492 u92 92),Z2769,Z2769⟩,⟨Z3706,Z7161,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z194,(R Z4074 u76 76),(R Z7361 u83 83),Z194⟩,⟨Z1260,(R Z5002 u76 76),Z1260,Z1260⟩,⟨Z2121,(R Z5733 u106 106),Z2121,Z2121⟩,⟨(R u127 Z3151 127),(R Z6782 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4436 u102 102),(R Z7655 u92 92),(R u65 Z450 65)⟩,⟨Z1410,(R Z5139 u102 102),Z1410,Z1410⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R Z6014 u68 68),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u127 Z3263 127),(R Z6913 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z705,Z4692,Z7813,Z705⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5381 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6228 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R Z7051 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R Z887 u20 20),(R Z4865 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u116 Z1852 116),(R Z5542 u102 102),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u127 Z2847 127),Z6554,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3773,(R (R Z7190 u82 82) u92 92),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R (R Z7236 u82 82) u92 92),(R u65 Z20 65)⟩,⟨Z1069,(R Z4908 u76 76),Z1069,Z1069⟩,⟨Z1931,(R Z5601 u106 106),Z1931,Z1931⟩,⟨(R u113 Z2956 113),Z6670,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z270,(R Z4156 u102 102),Z7439,Z270⟩,⟨Z1296,(R (R Z5029 u76 76) u106 106),Z1296,Z1296⟩,⟨Z2149,(R Z5787 u120 120),Z2149,Z2149⟩,⟨Z3208,(R Z6829 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z512,Z4512,Z7708,Z512⟩,⟨Z1500,(R Z5177 u106 106),Z1500,Z1500⟩,⟨Z2354,Z6098,Z2354,Z2354⟩,⟨Z3325,Z6961,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),Z4754,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5416 u86 86) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6326,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3596,(R Z7110 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3974 u76 76),(R Z7263 u82 82),(R u1 Z39 1)⟩,⟨(R Z1097 u24 24),(R (R (R Z4949 u76 76) u86 86) u120 120),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2015,(R Z5656 u106 106),Z2015,Z2015⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6721 u68 68),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4278 u86 86) u102 102),(R Z7573 u92 92),(R u79 Z331 79)⟩,⟨Z1333,(R Z5078 u86 86),Z1333,Z1333⟩,⟨Z2224,(R (R Z5816 u102 102) u124 124),Z2224,Z2224⟩,⟨Z3224,(R Z6869 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z590,(R Z4584 u124 124),Z7746,Z590⟩,⟨Z1516,(R Z5335 u86 86),Z1516,Z1516⟩,⟨(R (R Z2399 u102 102) u106 106),Z6146,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3395,Z6991,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4797 u86 86) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1762 u106 106),(R Z5462 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2733 113),Z6446,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3642,Z7131,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R (R Z7320 u83 83) u92 92),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4977 u76 76) u124 124),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5708 u102 102),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3075,(R (R (R Z6752 u68 68) u82 82) u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z414 1),(R Z4359 u120 120),(R Z7633 u92 92),(R u1 Z414 1)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5114,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2252,(R (R Z5962 u68 68) u82 82),Z2252,Z2252⟩,⟨(R u127 Z3251 127),Z6899,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z685,(R Z4638 u120 120),Z7785,Z685⟩,⟨Z1539,(R (R Z5361 u86 86) u124 124),Z1539,Z1539⟩,⟨(R u113 Z2526 113),(R Z6190 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,Z7027,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),(R Z4835 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,Z5521,Z1817,Z1817⟩,⟨(R (R Z2800 u102 102) u120 120),Z6514,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3724,Z7166,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4088 u76 76) u102 102),(R Z7391 u83 83),(R u65 Z221 65)⟩,⟨Z1268,(R (R Z5009 u76 76) u120 120),Z1268,Z1268⟩,⟨(R Z2131 u106 106),(R (R Z5750 u120 120) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3162 127),(R Z6788 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z462,(R Z4462 u124 124),(R Z7673 u92 92),Z462⟩,⟨Z1447,(R Z5145 u120 120),Z1447,Z1447⟩,⟨(R Z2318 u47 47),Z6030,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z6920 u83 83) u92 92),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z709,(R (R Z4724 u120 120) u124 124),Z7835,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5385 u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6242 u83 83),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3528,(R Z7058 u83 83),Z3528,Z3528⟩⟩,⟨⟨Z935,(R (R Z4873 u102 102) u120 120),Z935,Z935⟩,⟨Z1896,(R (R Z5556 u102 102) u120 120),Z1896,Z1896⟩,⟨(R Z2855 u120 120),Z6566,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3816,(R Z7196 u82 82),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R Z7240 u82 82),(R u65 Z24 65)⟩,⟨(R Z1074 u86 86),(R Z4915 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1935 40),Z5609,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2972,Z6684,Z2972,Z2972⟩⟩,⟨⟨(R Z294 u86 86),Z4172,Z7448,(R Z294 u86 86)⟩,⟨Z1300,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1300,Z1300⟩,⟨Z2153,(R (R Z5794 u102 102) u124 124),Z2153,Z2153⟩,⟨Z3212,(R Z6834 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z551 79),(R Z4542 u120 120),Z7725,(R u79 Z551 79)⟩,⟨Z1504,(R Z5192 u124 124),Z1504,Z1504⟩,⟨(R u48 Z2361 48),Z6110,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3351,(R Z6972 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z735 15),(R Z4765 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u84 Z2683 84) 116),Z6346,(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3615,(R Z7116 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3988 u86 86),(R Z7278 u82 82),(R u1 Z43 1)⟩,⟨Z1141,(R Z4953 u76 76),Z1141,Z1141⟩,⟨(R Z2027 u104 104),(R Z5669 u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3016 u106 106),(R (R Z6731 u68 68) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4290 u86 86),Z7586,(R u79 Z343 79)⟩,⟨(R Z1339 u82 82),(R (R Z5086 u86 86) u124 124),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2235,(R (R Z5835 u120 120) u124 124),Z2235,Z2235⟩,⟨Z3228,(R Z6876 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4596 u102 102) u106 106),Z7757,(R u15 Z630 15)⟩,⟨Z1520,(R Z5341 u86 86),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6156,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,Z6996,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z755 79),(R Z4810 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1788,(R (R Z5491 u106 106) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2744 113),(R Z6462 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,Z7136,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4042 u124 124),(R (R Z7338 u83 83) u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨Z1236,(R (R Z4982 u76 76) u102 102),Z1236,Z1236⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5717 u102 102),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R Z3095 u52 52),(R (R Z6756 u68 68) u82 82),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4386 u102 102),(R Z7641 u92 92),(R u1 Z426 1)⟩,⟨Z1395,(R Z5125 u124 124),Z1395,Z1395⟩,⟨Z2258,(R (R Z5982 u68 68) u92 92),Z2258,Z2258⟩,⟨(R u127 Z3255 127),(R Z6904 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,(R Z4654 u106 106),Z7793,Z691⟩,⟨(R Z1548 u86 86),(R (R Z5366 u86 86) u106 106),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2530 113),(R Z6202 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,Z7036,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4850 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1823 40),Z5532,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6530,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3756,(R (R Z7173 u82 82) u83 83),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4110 u76 76) u120 120),Z7412,(R u65 Z232 65)⟩,⟨Z1283,(R Z5013 u76 76),Z1283,Z1283⟩,⟨Z2137,(R Z5756 u102 102),Z2137,Z2137⟩,⟨(R u127 Z3166 127),(R Z6813 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z478,Z4474,(R Z7680 u92 92),Z478⟩,⟨Z1468,(R Z5154 u120 120),Z1468,Z1468⟩,⟨Z2330,Z6050,Z2330,Z2330⟩,⟨(R u63 Z3271 63),(R Z6930 u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z713,(R Z4733 u76 76),Z7844,Z713⟩,⟨(R Z1627 u24 24),(R (R Z5390 u86 86) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2551 49),(R Z6258 u83 83),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,(R Z7070 u92 92),Z3542,Z3542⟩⟩,⟨⟨(R Z940 u20 20),Z4878,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1913,(R Z5563 u120 120),Z1913,Z1913⟩,⟨Z2912,Z6608,Z2912,Z2912⟩,⟨Z3830,(R Z7201 u82 82),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,(R Z7226 u82 82),(R u1 Z5 1)⟩,⟨Z1038,(R (R Z4887 u106 106) u124 124),Z1038,Z1038⟩,⟨Z1923,(R Z5591 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2940 113),Z6624,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z244,(R Z4126 u86 86),(R Z7429 u92 92),Z244⟩,⟨Z1289,(R (R Z5021 u76 76) u102 102),Z1289,Z1289⟩,⟨Z2142,(R (R Z5771 u106 106) u120 120),Z2142,Z2142⟩,⟨Z3194,(R (R Z6820 u68 68) u92 92),Z3194,Z3194⟩⟩,⟨⟨Z502,Z4484,Z7688,Z502⟩,⟨Z1480,(R (R Z5162 u102 102) u120 120),Z1480,Z1480⟩,⟨Z2347,Z6072,Z2347,Z2347⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),Z6938,(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z718,(R (R Z4742 u76 76) u102 102),Z718,Z718⟩,⟨(R u88 Z1646 88),(R (R (R Z5400 u86 86) u106 106) u120 120),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2573 113),(R Z6280 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3575,(R Z7095 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R Z7247 u82 82),(R u65 Z30 65)⟩,⟨Z1084,(R (R Z4939 u76 76) u86 86),Z1084,Z1084⟩,⟨(R u40 Z1940 40),(R Z5629 u120 120),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2983,Z6698,Z2983,Z2983⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4259 u86 86),Z7479,(R (R Z299 u86 86) u102 102)⟩,⟨Z1305,(R Z5046 u76 76),Z1305,Z1305⟩,⟨Z2191,(R (R Z5801 u102 102) u106 106),Z2191,Z2191⟩,⟨Z3217,(R Z6840 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z573,(R Z4556 u102 102),Z7736,Z573⟩,⟨Z1509,(R Z5327 u86 86),Z1509,Z1509⟩,⟨Z2366,Z6126,Z2366,Z2366⟩,⟨Z3372,(R Z6980 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R Z4788 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1733,(R Z5436 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2707 49),Z6410,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,Z7122,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R Z7288 u82 82),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),(R (R Z4964 u76 76) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2034 40),(R Z5684 u120 120),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3036 63),(R Z6742 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z364,(R Z4310 u86 86),Z7604,Z364⟩,⟨Z1345,Z5094,Z1345,Z1345⟩,⟨Z2241,(R (R (R Z5850 u106 106) u120 120) u124 124),Z2241,Z2241⟩,⟨(R u63 Z3237 63),Z6886,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4615 u102 102) u124 124),Z7764,(R u79 Z647 79)⟩,⟨Z1527,(R (R Z5349 u86 86) u120 120),Z1527,Z1527⟩,⟨(R u49 Z2511 49),(R (R Z6170 u82 82) u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,Z7010,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4819 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1799,Z5509,Z1799,Z1799⟩,⟨Z2766,(R Z6480 u92 92),Z2766,Z2766⟩,⟨Z3701,Z7151,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4058 u76 76) u86 86),(R Z7352 u83 83),(R Z165 u20 20)⟩,⟨Z1256,(R Z4991 u76 76),Z1256,Z1256⟩,⟨Z2096,(R Z5724 u102 102),Z2096,Z2096⟩,⟨(R u63 Z3128 63),(R (R Z6768 u68 68) u83 83),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R Z7648 u92 92),(R u65 Z446 65)⟩,⟨Z1404,(R Z5136 u124 124),Z1404,Z1404⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6006 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3260 127),(R Z6909 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z697,(R (R Z4668 u106 106) u124 124),Z7808,Z697⟩,⟨Z1553,(R Z5376 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2535 113),(R Z6218 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,(R Z7043 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4858,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1833,(R Z5539 u120 120),Z1833,Z1833⟩,⟨(R u63 Z2824 63),Z6546,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3763,(R (R Z7186 u82 82) u83 83),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R (R Z7230 u82 82) u92 92),(R u1 Z12 1)⟩,⟨Z1063,(R Z4903 u124 124),Z1063,Z1063⟩,⟨(R u40 Z1928 40),Z5598,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2952 113),Z6660,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z263,Z4142,Z7434,Z263⟩,⟨Z1293,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1293,Z1293⟩,⟨Z2146,(R Z5777 u124 124),Z2146,Z2146⟩,⟨Z3199,(R (R Z6825 u68 68) u92 92),Z3199,Z3199⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4504 u120 120),Z7693,(R (R Z509 u76 76) u106 106)⟩,⟨Z1496,(R Z5173 u106 106),Z1496,Z1496⟩,⟨(R u48 Z2351 48),Z6088,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,Z6944,Z3320,Z3320⟩⟩,⟨⟨Z722,(R (R Z4749 u76 76) u124 124),Z722,Z722⟩,⟨Z1659,(R (R Z5406 u86 86) u124 124),Z1659,Z1659⟩,⟨(R u49 Z2609 49),(R Z6302 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3589,(R Z7107 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3911 u86 86),(R Z7253 u82 82),(R u1 Z36 1)⟩,⟨Z1094,(R (R (R Z4943 u76 76) u86 86) u102 102),Z1094,Z1094⟩,⟨Z1944,(R (R Z5650 u120 120) u124 124),Z1944,Z1944⟩,⟨Z2990,(R Z6716 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z317 15),(R Z4266 u86 86),Z7488,(R u15 Z317 15)⟩,⟨Z1320,(R Z5075 u86 86),Z1320,Z1320⟩,⟨Z2217,(R Z5810 u102 102),Z2217,Z2217⟩,⟨Z3221,(R Z6847 u68 68),Z3221,Z3221⟩⟩,⟨⟨Z581,Z4568,Z7742,Z581⟩,⟨Z1513,(R (R Z5331 u86 86) u102 102),Z1513,Z1513⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6134,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3378,Z6987,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4792 u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5442,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2727 113),Z6434,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3637,Z7127,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4016 u102 102),(R Z7297 u83 83),(R u1 Z91 1)⟩,⟨Z1171,(R (R Z4970 u76 76) u102 102),Z1171,Z1171⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5692 u106 106),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3062 127),(R Z6747 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4336 u102 102),Z7626,(R u88 Z393 88)⟩,⟨Z1364,Z5104,Z1364,Z1364⟩,⟨(R u48 Z2247 48),(R (R Z5872 u120 120) u124 124),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3248 127),Z6893,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4624 u106 106),Z7771,(R u79 Z658 79)⟩,⟨Z1533,(R (R Z5354 u86 86) u102 102),Z1533,Z1533⟩,⟨(R u49 Z2518 49),(R Z6184 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,Z7015,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z766 15),Z4828,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1813,(R Z5518 u120 120),Z1813,Z1813⟩,⟨Z2773,Z6494,Z2773,Z2773⟩,⟨Z3718,Z7162,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4078 u76 76),(R Z7368 u83 83),(R u1 Z200 1)⟩,⟨Z1262,(R (R Z5003 u76 76) u102 102),Z1262,Z1262⟩,⟨Z2122,(R (R Z5735 u106 106) u120 120),Z2122,Z2122⟩,⟨(R u127 Z3152 127),(R Z6783 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4440,(R Z7662 u92 92),(R u65 Z452 65)⟩,⟨Z1413,Z5140,Z1413,Z1413⟩,⟨Z2295,(R Z6016 u68 68),Z2295,Z2295⟩,⟨Z3264,(R Z6915 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z706,(R Z4700 u120 120),Z7814,Z706⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5382 u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6230 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3519,(R Z7052 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R Z888 u20 20),Z4867,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u116 Z1858 116),(R Z5548 u120 120),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u127 Z2849 127),Z6556,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3774,(R Z7191 u82 82),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R Z7237 u82 82) u92 92),(R u65 Z21 65)⟩,⟨(R Z1070 u86 86),(R Z4910 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1932,(R Z5605 u120 120),Z1932,Z1932⟩,⟨(R u113 Z2958 113),Z6674,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z272,Z4160,Z7440,Z272⟩,⟨Z1297,(R (R Z5033 u76 76) u120 120),Z1297,Z1297⟩,⟨Z2150,(R (R Z5789 u102 102) u106 106),Z2150,Z2150⟩,⟨Z3209,(R Z6830 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z518 15),(R Z4518 u102 102),Z7710,(R u15 Z518 15)⟩,⟨Z1501,(R Z5184 u120 120),Z1501,Z1501⟩,⟨Z2355,(R Z6102 u82 82),Z2355,Z2355⟩,⟨Z3326,Z6969,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z728 15),Z4757,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5417 u86 86) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6330,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3602,(R Z7112 u92 92),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3978,(R Z7267 u82 82),(R u1 Z40 1)⟩,⟨(R Z1098 u24 24),(R (R (R Z4950 u76 76) u86 86) u124 124),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2016,(R Z5660 u120 120),Z2016,Z2016⟩,⟨(R Z3013 u124 124),(R Z6726 u68 68),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4279 u86 86) u102 102),(R Z7576 u92 92),(R u79 Z335 79)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z5079 u86 86) u102 102),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2225,(R (R Z5820 u106 106) u120 120),Z2225,Z2225⟩,⟨Z3225,(R Z6870 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z618,Z4586,Z7747,Z618⟩,⟨Z1517,(R (R Z5337 u86 86) u120 120),Z1517,Z1517⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6150,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3412,Z6992,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z752 79),(R Z4798 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5479 u102 102) u124 124),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2738 113),(R Z6450 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,Z7132,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R Z7331 u83 83),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4979 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5709,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z3087,(R (R Z6753 u68 68) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z415 1),Z4368,(R Z7635 u92 92),(R u1 Z415 1)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5115,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u48 Z2253 48),(R (R Z5966 u68 68) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3252 127),Z6900,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z688,(R Z4640 u120 120),Z7786,Z688⟩,⟨Z1542,(R Z5362 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2527 113),(R Z6192 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,Z7029,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z787 79),(R Z4836 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨(R (R Z2801 u86 86) u120 120),Z6518,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3733,Z7168,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4092 u76 76),(R Z7394 u83 83),(R u65 Z225 65)⟩,⟨Z1274,(R (R Z5010 u76 76) u124 124),Z1274,Z1274⟩,⟨(R Z2133 u106 106),(R Z5752 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3163 127),(R Z6791 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z471,Z4466,(R Z7674 u92 92),Z471⟩,⟨Z1452,(R Z5146 u124 124),Z1452,Z1452⟩,⟨Z2326,(R Z6034 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3268 63),(R Z6921 u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z710,(R Z4726 u120 120),Z7836,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5387 u86 86) u102 102) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6246 u83 83) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3531,(R Z7063 u83 83),Z3531,Z3531⟩⟩,⟨⟨Z936,(R (R Z4874 u102 102) u124 124),Z936,Z936⟩,⟨Z1897,(R (R Z5557 u102 102) u124 124),Z1897,Z1897⟩,⟨(R u40 Z2862 40),Z6582,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3817,(R Z7197 u82 82),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R Z7242 u82 82),(R u65 Z25 65)⟩,⟨Z1075,(R (R Z4918 u76 76) u120 120),Z1075,Z1075⟩,⟨(R u40 Z1936 40),(R Z5614 u120 120),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2977,Z6686,Z2977,Z2977⟩⟩,⟨⟨(R Z295 u102 102),(R Z4178 u120 120),Z7451,(R Z295 u102 102)⟩,⟨Z1301,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1301,Z1301⟩,⟨Z2154,(R (R Z5796 u102 102) u106 106),Z2154,Z2154⟩,⟨Z3213,(R Z6835 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z555 79),(R Z4544 u120 120),Z7726,(R u79 Z555 79)⟩,⟨Z1505,(R Z5313 u86 86),Z1505,Z1505⟩,⟨(R u48 Z2362 48),Z6118,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,(R Z6974 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z738 15),(R Z4784 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5426,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z6402 u92 92),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3616,(R Z7117 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3994,(R Z7282 u82 82),(R u1 Z44 1)⟩,⟨Z1142,(R Z4955 u76 76),Z1142,Z1142⟩,⟨(R Z2028 u104 104),(R Z5672 u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6733 u68 68),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4294 u86 86),Z7587,(R u79 Z344 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5087 u86 86),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2236,(R Z5836 u120 120),Z2236,Z2236⟩,⟨Z3229,(R Z6877 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z632 15),(R Z4604 u102 102),Z7758,(R u15 Z632 15)⟩,⟨Z1521,(R Z5342 u86 86),Z1521,Z1521⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6162,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3420,Z6997,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z757 79),Z4813,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,(R (R Z5492 u106 106) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2745 113),(R Z6470 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3663,Z7144,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z159,(R Z4044 u124 124),(R (R Z7339 u83 83) u92 92),Z159⟩,⟨Z1241,(R Z4983 u76 76),Z1241,Z1241⟩,⟨(R u40 Z2049 40),(R (R Z5718 u102 102) u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z3096 u52 52),(R (R Z6759 u68 68) u82 82),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4394 u106 106),(R Z7642 u92 92),(R u65 Z434 65)⟩,⟨Z1397,Z5127,Z1397,Z1397⟩,⟨(R u48 Z2259 48),(R Z5986 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3256 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z692,(R Z4656 u106 106),Z7796,Z692⟩,⟨Z1549,(R (R Z5370 u86 86) u120 120),Z1549,Z1549⟩,⟨(R u113 Z2531 113),(R Z6210 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,(R Z7038 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4851,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1825 40),(R Z5533 u102 102),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6532,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,⟨Z3758,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4114 u76 76) u124 124),Z7413,(R u65 Z233 65)⟩,⟨Z1285,(R (R Z5014 u76 76) u106 106),Z1285,Z1285⟩,⟨Z2138,(R (R Z5758 u102 102) u120 120),Z2138,Z2138⟩,⟨Z3177,(R Z6816 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z480,Z4476,(R Z7681 u92 92),Z480⟩,⟨Z1470,(R Z5157 u102 102),Z1470,Z1470⟩,⟨Z2342,(R Z6054 u92 92),Z2342,Z2342⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6934 u92 92),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z714,(R (R Z4735 u76 76) u86 86),Z7845,Z714⟩,⟨(R Z1628 u24 24),(R Z5391 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6262 u83 83),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3553,Z7071,Z3553,Z3553⟩⟩,⟨⟨(R Z941 u20 20),(R Z4880 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1918 u102 102),(R (R Z5569 u106 106) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),Z6610,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3832,(R (R Z7215 u82 82) u92 92),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3849,(R (R Z7227 u82 82) u92 92),(R u1 Z8 1)⟩,⟨Z1044,(R Z4895 u120 120),Z1044,Z1044⟩,⟨(R u40 Z1925 40),(R Z5595 u120 120),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2943 113),Z6654,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,Z4134,(R Z7430 u92 92),Z247⟩,⟨Z1290,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1290,Z1290⟩,⟨Z2143,(R (R Z5772 u106 106) u124 124),Z2143,Z2143⟩,⟨Z3195,(R (R Z6821 u68 68) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R Z506 u76 76),(R Z4486 u106 106),Z7689,(R Z506 u76 76)⟩,⟨Z1482,(R (R Z5163 u102 102) u124 124),Z1482,Z1482⟩,⟨Z2348,Z6078,Z2348,Z2348⟩,⟨Z3317,Z6940,Z3317,Z3317⟩⟩,⟨⟨Z719,(R Z4743 u76 76),Z719,Z719⟩,⟨(R u88 Z1647 88),(R (R (R Z5401 u86 86) u106 106) u124 124),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2575 113),(R Z6286 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3578,Z7096,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R Z7249 u82 82),(R u65 Z31 65)⟩,⟨Z1085,(R (R Z4940 u76 76) u86 86),Z1085,Z1085⟩,⟨Z1941,(R Z5630 u124 124),Z1941,Z1941⟩,⟨Z2984,Z6700,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z302 15),(R Z4260 u86 86),Z7481,(R u15 Z302 15)⟩,⟨Z1306,(R (R (R Z5054 u76 76) u120 120) u124 124),Z1306,Z1306⟩,⟨(R Z2212 u47 47),(R (R Z5805 u102 102) u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3218,(R Z6842 u68 68),Z3218,Z3218⟩⟩,⟨⟨Z577,Z4560,Z7737,Z577⟩,⟨Z1510,(R Z5328 u86 86),Z1510,Z1510⟩,⟨Z2367,Z6128,Z2367,Z2367⟩,⟨Z3373,(R Z6981 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z745 79),(R Z4789 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1735,Z5438,Z1735,Z1735⟩,⟨(R u49 Z2713 49),Z6418,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3632,Z7123,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4008,(R Z7292 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 Z1158 88),(R Z4966 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5688 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u127 Z3056 127),(R Z6743 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4312 u86 86),Z7611,(R u40 Z366 40)⟩,⟨Z1351,(R Z5099 u120 120),Z1351,Z1351⟩,⟨Z2242,(R (R Z5851 u106 106) u120 120),Z2242,Z2242⟩,⟨(R u63 Z3238 63),(R Z6889 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4616 u102 102) u124 124),Z7765,(R u79 Z648 79)⟩,⟨Z1529,(R (R Z5350 u86 86) u124 124),Z1529,Z1529⟩,⟨(R u49 Z2512 49),(R Z6174 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3454,Z7011,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z763 15),(R Z4823 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1800,Z5510,Z1800,Z1800⟩,⟨Z2767,(R Z6486 u92 92),Z2767,Z2767⟩,⟨Z3703,Z7158,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4060 u76 76) u86 86),(R Z7357 u83 83),(R Z166 u20 20)⟩,⟨Z1257,(R (R Z4993 u76 76) u102 102),Z1257,Z1257⟩,⟨Z2107,(R Z5729 u120 120),Z2107,Z2107⟩,⟨(R u63 Z3136 63),(R (R Z6769 u68 68) u83 83),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4432,(R Z7650 u92 92),(R u65 Z447 65)⟩,⟨Z1406,Z5137,Z1406,Z1406⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R Z6010 u68 68),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u127 Z3261 127),(R Z6911 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,(R Z4672 u106 106),Z7810,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5379 u86 86) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6220 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R Z7047 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R Z885 u20 20),(R Z4859 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 Z1836 40),(R Z5540 u124 124),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2826 63),Z6550,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3764,(R (R Z7187 u82 82) u83 83),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R (R Z7233 u82 82) u92 92),(R u1 Z18 1)⟩,⟨Z1064,(R (R Z4905 u76 76) u86 86),Z1064,Z1064⟩,⟨Z1929,(R Z5599 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2953 113),Z6666,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z267,Z4146,Z7435,Z267⟩,⟨Z1294,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1294,Z1294⟩,⟨Z2147,(R Z5780 u120 120),Z2147,Z2147⟩,⟨Z3200,(R (R Z6827 u68 68) u92 92),Z3200,Z3200⟩⟩,⟨⟨(R Z510 u106 106),(R Z4506 u124 124),Z7695,(R Z510 u106 106)⟩,⟨Z1497,(R (R Z5175 u106 106) u120 120),Z1497,Z1497⟩,⟨(R u48 Z2352 48),Z6094,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3321,Z6945,Z3321,Z3321⟩⟩,⟨⟨Z723,(R Z4750 u76 76),Z723,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5409 u86 86) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6306,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,(R Z7108 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3927,(R Z7255 u82 82),(R u1 Z37 1)⟩,⟨Z1095,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1095,Z1095⟩,⟨Z1977,Z5653,Z1977,Z1977⟩,⟨Z2998,(R (R Z6719 u68 68) u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z320 15),(R Z4270 u86 86),(R Z7567 u92 92),(R u15 Z320 15)⟩,⟨Z1321,(R Z5076 u86 86),Z1321,Z1321⟩,⟨Z2218,(R (R (R Z5814 u102 102) u120 120) u124 124),Z2218,Z2218⟩,⟨Z3222,(R Z6851 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z585,Z4572,Z7743,Z585⟩,⟨Z1514,(R (R Z5333 u86 86) u106 106),Z1514,Z1514⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6138,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3380,Z6988,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z749 79),(R Z4794 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5451 u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2731 113),Z6436,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3639,Z7128,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4018,(R Z7298 u83 83),(R u1 Z92 1)⟩,⟨(R Z1181 u83 83),(R (R Z4972 u76 76) u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u40 Z2040 40),(R (R Z5705 u120 120) u124 124),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3063 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4357 u120 120),Z7629,(R (R Z401 u68 68) u104 104)⟩,⟨Z1366,(R Z5106 u102 102),Z1366,Z1366⟩,⟨(R u48 Z2248 48),(R Z5954 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3249 127),Z6895,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4628,Z7774,(R u79 Z660 79)⟩,⟨Z1536,(R (R Z5356 u86 86) u106 106),Z1536,Z1536⟩,⟨(R u49 Z2524 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,Z7022,Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4829 u102 102),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1814,(R Z5519 u124 124),Z1814,Z1814⟩,⟨Z2776,Z6502,Z2776,Z2776⟩,⟨Z3719,Z7163,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4084 u76 76),(R Z7388 u83 83),(R u1 Z201 1)⟩,⟨Z1264,(R Z5004 u76 76),Z1264,Z1264⟩,⟨Z2125,(R (R Z5736 u106 106) u124 124),Z2125,Z2125⟩,⟨(R u127 Z3153 127),(R Z6784 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,Z4452,(R Z7663 u92 92),Z455⟩,⟨(R Z1416 u20 20),(R Z5141 u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2300,(R Z6022 u68 68),Z2300,Z2300⟩,⟨(R u63 Z3265 63),(R Z6916 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z707,Z4708,Z7817,Z707⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5383 u86 86) u102 102) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R Z6232 u82 82),Z2541,Z2541⟩,⟨Z3521,(R (R Z7056 u83 83) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z889,(R Z4868 u102 102),Z889,Z889⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5551 u102 102),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2850 127),Z6562,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3810,(R Z7192 u82 82),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7238 u82 82),(R u65 Z22 65)⟩,⟨(R Z1071 u86 86),(R (R Z4912 u76 76) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1933,(R Z5606 u124 124),Z1933,Z1933⟩,⟨Z2961,Z6676,Z2961,Z2961⟩⟩,⟨⟨Z275,(R Z4164 u106 106),Z7442,Z275⟩,⟨Z1298,(R (R Z5034 u76 76) u124 124),Z1298,Z1298⟩,⟨Z2151,(R Z5791 u102 102),Z2151,Z2151⟩,⟨Z3210,(R Z6831 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z519 15),Z4524,Z7718,(R u15 Z519 15)⟩,⟨Z1502,(R (R Z5190 u120 120) u124 124),Z1502,Z1502⟩,⟨(R u48 Z2359 48),(R Z6104 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,Z6970,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),(R Z4759 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5420,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6334,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R Z7113 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3980,(R Z7268 u82 82),(R u1 Z41 1)⟩,⟨(R Z1100 u24 24),(R (R Z4951 u76 76) u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2024 u104 104),(R Z5661 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6727 u68 68),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4280 u86 86) u102 102),(R Z7577 u92 92),(R u79 Z340 79)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5081 u86 86) u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2229,(R (R Z5821 u106 106) u124 124),Z2229,Z2229⟩,⟨Z3226,(R Z6873 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z621 15),(R Z4592 u102 102),Z7754,(R u15 Z621 15)⟩,⟨Z1518,(R Z5339 u86 86),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6152,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3413,Z6993,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z753 79),(R Z4804 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z5488 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R Z6452 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3649,Z7133,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4038 u120 120),(R (R Z7332 u83 83) u92 92),(R u65 Z127 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R Z4980 u76 76),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u40 Z2046 40),(R Z5714 u120 120),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z3093 u52 52),(R (R Z6754 u68 68) u82 82),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u1 Z420 1),Z4374,(R Z7637 u92 92),(R u1 Z420 1)⟩,⟨(R Z1390 u92 92),Z5116,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 Z2254 48),(R Z5970 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3253 127),(R (R Z6901 u82 82) u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,(R Z4644 u124 124),Z7787,Z689⟩,⟨Z1545,(R Z5363 u86 86),Z1545,Z1545⟩,⟨(R u113 Z2528 113),(R Z6194 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,Z7030,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z792 79),(R Z4842 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1819 40),(R Z5525 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6520,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,⟨Z3735,Z7169,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4094 u76 76) u106 106),(R Z7397 u83 83),(R u65 Z226 65)⟩,⟨Z1280,(R Z5011 u76 76),Z1280,Z1280⟩,⟨(R Z2134 u106 106),(R Z5753 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3164 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,Z4468,(R Z7677 u92 92),Z472⟩,⟨Z1464,Z5147,Z1464,Z1464⟩,⟨Z2328,(R Z6036 u82 82),Z2328,Z2328⟩,⟨(R u63 Z3269 63),(R Z6922 u83 83),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z711,(R Z4728 u120 120),Z7839,Z711⟩,⟨Z1606,(R (R (R Z5388 u86 86) u102 102) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R Z6250 u83 83),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,(R Z7067 u83 83),Z3536,Z3536⟩⟩,⟨⟨Z937,(R Z4875 u102 102),Z937,Z937⟩,⟨Z1911,(R Z5558 u102 102),Z1911,Z1911⟩,⟨(R u40 Z2873 40),Z6584,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3823,(R Z7198 u82 82),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R Z7243 u82 82),(R u65 Z27 65)⟩,⟨Z1081,(R (R Z4919 u76 76) u124 124),Z1081,Z1081⟩,⟨(R u40 Z1937 40),(R Z5615 u124 124),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2978,Z6688,Z2978,Z2978⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4186,Z7452,(R (R Z296 u86 86) u102 102)⟩,⟨Z1302,(R (R Z5041 u76 76) u106 106),Z1302,Z1302⟩,⟨Z2155,(R (R Z5797 u102 102) u106 106),Z2155,Z2155⟩,⟨Z3214,(R Z6837 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z556 79),(R Z4546 u124 124),Z7728,(R u79 Z556 79)⟩,⟨Z1506,(R Z5314 u86 86),Z1506,Z1506⟩,⟨(R u48 Z2363 48),Z6120,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3353,(R Z6976 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4785 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1712,Z5430,Z1712,Z1712⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),(R Z6404 u92 92),(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩,⟨Z3617,Z7118,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,(R Z7283 u82 82),(R u1 Z45 1)⟩,⟨(R Z1150 u24 24),(R (R Z4957 u76 76) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2029,(R (R Z5678 u102 102) u124 124),Z2029,Z2029⟩,⟨Z3018,(R (R Z6736 u68 68) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4302 u86 86) u120 120),Z7595,(R u79 Z346 79)⟩,⟨Z1341,Z5088,Z1341,Z1341⟩,⟨Z2237,(R (R Z5840 u106 106) u120 120),Z2237,Z2237⟩,⟨(R u63 Z3232 63),(R Z6879 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4610 u102 102) u120 120),Z7759,(R u15 Z634 15)⟩,⟨Z1522,(R (R Z5343 u86 86) u102 102),Z1522,Z1522⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6164,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3434,Z6999,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),Z4815,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1796,(R Z5493 u106 106),Z1796,Z1796⟩,⟨Z2750,(R Z6474 u92 92),Z2750,Z2750⟩,⟨Z3665,Z7146,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4046,(R (R Z7341 u83 83) u92 92),(R Z162 u20 20)⟩,⟨Z1242,(R (R Z4984 u76 76) u106 106),Z1242,Z1242⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5720 u102 102),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R Z3097 u52 52),(R (R Z6762 u68 68) u82 82),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4410 u120 120),(R Z7644 u92 92),(R u65 Z437 65)⟩,⟨Z1398,Z5128,Z1398,Z1398⟩,⟨(R u48 Z2260 48),(R Z5989 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3257 127),(R Z6906 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R (R Z4662 u106 106) u120 120),Z7803,Z694⟩,⟨(R Z1550 u86 86),(R (R Z5371 u86 86) u124 124),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2532 113),(R Z6212 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,(R Z7040 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4852 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1827,(R Z5535 u106 106),Z1827,Z1827⟩,⟨Z2806,Z6534,Z2806,Z2806⟩,⟨Z3759,(R (R Z7177 u82 82) u83 83),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4116 u76 76) u124 124),Z7422,(R u65 Z237 65)⟩,⟨Z1286,(R Z5015 u76 76),Z1286,Z1286⟩,⟨Z2139,(R (R Z5759 u102 102) u124 124),Z2139,Z2139⟩,⟨Z3182,(R Z6817 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z483,(R Z4478 u102 102),(R Z7683 u92 92),Z483⟩,⟨Z1471,(R (R Z5158 u102 102) u106 106),Z1471,Z1471⟩,⟨Z2343,Z6058,Z2343,Z2343⟩,⟨(R u63 Z3273 63),Z6935,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z715,(R Z4737 u76 76),Z7848,Z715⟩,⟨Z1629,(R (R Z5394 u86 86) u120 120),Z1629,Z1629⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6270 u83 83),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3557,Z7077,Z3557,Z3557⟩⟩,⟨⟨Z1023,(R Z4881 u124 124),Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R (R Z5584 u120 120) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),Z6612,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3842,(R Z7216 u82 82),Z3842,Z3842⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29133 ok29133)
