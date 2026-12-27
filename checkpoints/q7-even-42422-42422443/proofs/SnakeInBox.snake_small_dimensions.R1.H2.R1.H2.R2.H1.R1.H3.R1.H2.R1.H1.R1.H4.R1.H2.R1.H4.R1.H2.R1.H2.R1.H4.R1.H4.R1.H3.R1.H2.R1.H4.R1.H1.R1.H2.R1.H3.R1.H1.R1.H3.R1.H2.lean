import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s35888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 891820484734795844) (lf 57349)) (node (lf 2214830097) (lf 123156241842220) (lf 9002857882564526833714) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 837755296490520604) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047258181) (lf 1008916280176803898) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187435657) (lf 3506497) (lf 74772159496200) (lf 110511187435657)) (node (lf 1053937981793255562) (lf 131954482479168) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028197556295) (lf 9298140883638609985564) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175112397) (lf 8855419052257054507084) (lf 16175112397) (lf 16175112397))) (node (node (lf 5570453523) (lf 3211625) (lf 846758097832804364) (lf 5570453523)) (node (lf 134702859460757) (lf 900818891184701456) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248672278) (lf 1008919572671741992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028083) (lf 1044957718224109576) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6107389979) (lf 963859940656201752) (lf 846758099175309332) (lf 6107389979)) (node (lf 35738222026805) (lf 783709902341521432) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890977997) (lf 6715425586424339398702) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020102025499227422780) (lf 1098959680724262932) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1335435) (lf 3277077) (lf 1098986074036666436) (lf 1335435)) (node (lf 1368227) (lf 1008913530592428078) (lf 9002893916859104002108) (lf 1368227)) (node (lf 13490512009) (lf 927827290380140572) (lf 13490512009) (lf 13490512009)) (node (lf 16040927463) (lf 1080976068271767616) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3244363) (lf 6272640657369000624136) (lf 11476885643)) (node (lf 16040452263) (lf 1080976071694614604) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412305) (lf 131948911886376) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 8855446079352376918102) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182836931262867980292) (lf 3252619) (lf 990885382684229644) (lf 10182836931262867980292)) (node (lf 1107989974220161190) (lf 7600977371862391160848) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14430052505) (lf 810743593928343596) (lf 14430052505) (lf 14430052505)) (node (lf 8121147479) (lf 122608163454988) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 878304192388087836) (lf 1098959680724140052) (lf 18143888187405)) (node (lf 33538661785629) (lf 8043600154838469885976) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832738461) (lf 9297996781644673400884) (lf 14832738461) (lf 14832738461)) (node (lf 1056891) (lf 990896932522786854) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 1004418179181199434) (lf 13221568645)) (node (lf 10847144907794660253702) (lf 107214598045750) (lf 945863679390908484) (lf 10847144907794660253702)) (node (lf 129206509478091) (lf 7600896313666168111132) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196226605860044840) (lf 1117024657037197376) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 3154255887) (lf 3293521) (lf 7748434226463977652232) (lf 3154255887)) (node (lf 11289920815357093109778) (lf 1080987066810892384) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12470512451469747699730) (lf 918834384642424872) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194345) (lf 122608700391487) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147990677) (lf 878285499884830736) (lf 909834881834975244) (lf 12147990677)) (node (lf 8120705077) (lf 702645109048705048) (lf 8120705077) (lf 8120705077)) (node (lf 104576584825608357357961242) (lf 927841584031383596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147497) (lf 120959097602060) (lf 8121147497) (lf 8121147497))) (node (node (lf 103914654638229) (lf 10939105320) (lf 882796791798988838) (lf 103914654638229)) (node (lf 516155) (lf 1134990677303099416) (lf 516155) (lf 516155)) (node (lf 12986944728738600452128) (lf 8855355988668131672116) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2056415) (lf 1044928579018416170) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 1004423677276291154) (lf 13355835527)) (node (lf 860201) (lf 1008908582051905594) (lf 990907372917112912) (lf 860201)) (node (lf 51132458688525) (lf 981894680399265820) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255266891) (lf 1117010368754810966) (lf 8255266891) (lf 8255266891))) (node (node (lf 1187857) (lf 3178845) (lf 8117459179931387346952) (lf 1187857)) (node (lf 4094074931) (lf 702640711002193936) (lf 4094074931) (lf 4094074931)) (node (lf 1810629) (lf 131948912050216) (lf 1810629) (lf 1810629)) (node (lf 16443662515) (lf 1004396184519131144) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 878287699444989976) (lf 1098999263142838284) (lf 1253401)) (node (lf 103916399648939) (lf 927825091356852248) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 112163608428588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 1004406080929234964) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614215221262) (lf 138551552344104) (lf 7305757423382114566186) (lf 86441664369572614215221262)) (node (lf 1459208065340948484) (lf 9150512885654113337368) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1925349) (lf 1008906378532094006) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 882810542942093372) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 1004413780731969604) (lf 155659)) (node (lf 4362346521) (lf 138549404860460) (lf 9002893911361545863218) (lf 4362346521)) (node (lf 127007486189767) (lf 927827290380107804) (lf 127007486189767) (lf 127007486189767)) (node (lf 827461) (lf 9298167921729048674362) (lf 827461) (lf 827461))) (node (node (lf 900803497552822404) (lf 3195205) (lf 1098953083653816328) (lf 900803497552822404)) (node (lf 3020251149) (lf 112163609141324) (lf 3020251149) (lf 3020251149)) (node (lf 131405532717255) (lf 9298239962830412316700) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554573144292) (lf 9150593979034708475980) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 14161191059) (lf 3391851) (lf 990873288056143884) (lf 14161191059)) (node (lf 134152566751380) (lf 918813493921579024) (lf 134152566751380) (lf 134152566751380)) (node (lf 16577650887) (lf 1117010363385823272) (lf 16577650887) (lf 16577650887)) (node (lf 16443662517) (lf 105013292728332) (lf 16443662517) (lf 16443662517))) (node (node (lf 14698127515) (lf 1008913529116033048) (lf 882786896194338836) (lf 14698127515)) (node (lf 33539064504365) (lf 900818891721572376) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353243) (lf 918844286823923758) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245757) (lf 860285396503117862) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1089541) (lf 3375389) (lf 108858027147334) (lf 1089541)) (node (lf 3020234757) (lf 819754099167117364) (lf 8117477222917199183932) (lf 3020234757)) (node (lf 128106595131529) (lf 1116978477548273692) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1008919572671742016) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582155) (lf 3375437) (lf 7748380183268449107976) (lf 24740152582155)) (node (lf 1425552) (lf 1008919579315667022) (lf 1425552) (lf 1425552)) (node (lf 62127843418129) (lf 1008901980485435432) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943823) (lf 9150593986731289870426) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268876947) (lf 3375485) (lf 882803388063301644) (lf 10268876947)) (node (lf 4362526773) (lf 8043708236831480463376) (lf 4362526773) (lf 4362526773)) (node (lf 2040009) (lf 819754091852234796) (lf 2040009) (lf 2040009)) (node (lf 16712130791) (lf 108858027065356) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537050976269) (lf 918823944650850332) (lf 8560280123490093989908) (lf 33537050976269)) (node (lf 95509714816837451367415836) (lf 9297978751853001097240) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1826911) (lf 1080962874132135988) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 1098983323579875366) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1044957722653294666) (lf 1006706695)) (node (lf 819750800901554310) (lf 1008906383028650038) (lf 8117513256112264724548) (lf 819750800901554310)) (node (lf 120410416439435) (lf 9297996768450533867548) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835915977) (lf 981896882375311436) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5301723143) (lf 3227987) (lf 846751502105542664) (lf 5301723143)) (node (lf 133602945179827) (lf 1135030262339436640) (lf 133602945179827) (lf 133602945179827)) (node (lf 14698569875) (lf 1116992771199516712) (lf 14698569875) (lf 14698569875)) (node (lf 1974505) (lf 115461539487826) (lf 1974505) (lf 1974505))) (node (node (lf 3691192343) (lf 783715955024183312) (lf 1098986069003108364) (lf 3691192343)) (node (lf 4362412057) (lf 8043483061248158040088) (lf 4362412057) (lf 4362412057)) (node (lf 121510733439131) (lf 109963645501484) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130805) (lf 127550328922124) (lf 16712130805) (lf 16712130805))) (node (node (lf 990879889489084564) (lf 102265520603176) (lf 8560181054193896308774) (lf 990879889489084564)) (node (lf 1564847) (lf 1008916277895102488) (lf 1564847) (lf 1564847)) (node (lf 17248821469) (lf 8265105214304626065460) (lf 17248821469) (lf 17248821469)) (node (lf 2023615) (lf 1004410480989077554) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7305658333200028598407) (lf 3326259) (lf 1099000918718709842) (lf 7305658333200028598407)) (node (lf 32438747504683) (lf 1135009371618508858) (lf 1098999263142838352) (lf 32438747504683)) (node (lf 51132458639373) (lf 7896125283639350624284) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958123) (lf 1135026966287581274) (lf 1958123) (lf 1958123))) (node (node (lf 10035172900632860393480) (lf 3375457) (lf 8117477194329896861704) (lf 10035172900632860393480)) (node (lf 64324987412501) (lf 810727101253877776) (lf 64324987412501) (lf 64324987412501)) (node (lf 1613973) (lf 113263120072744) (lf 1613973) (lf 1613973)) (node (lf 16846315699) (lf 1004410478170505224) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330320810210796666888) (lf 783715955561054232) (lf 9002758786880050085908) (lf 10330320810210796666888)) (node (lf 138001394393259) (lf 1080947480969150488) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555816989) (lf 136352864600108) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 1004411578487455764) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564833) (lf 107214463729708) (lf 8560136020396645777450) (lf 1564833)) (node (lf 13758963909) (lf 8265123213309972791320) (lf 13758963909) (lf 13758963909)) (node (lf 1925351) (lf 918844287360794678) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 1004411581171810364) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 945863686705791044) (lf 1204357)) (node (lf 6510092321) (lf 107214061174830) (lf 1098976173398556722) (lf 6510092321)) (node (lf 7896134315035445444742) (lf 1080949679992406044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007269) (lf 119860189937728) (lf 2007269) (lf 2007269))) (node (node (lf 1812045835) (lf 3342661) (lf 6936642379230459625480) (lf 1812045835)) (node (lf 1433647) (lf 119860190797914) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 100059182366760) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 138554573095116) (lf 8265105228598277226574) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 14161240211) (lf 3482023) (lf 846767993437601804) (lf 14161240211)) (node (lf 3691405351) (lf 918844284810657808) (lf 3691405351) (lf 3691405351)) (node (lf 9076798001593970114710) (lf 1117012562409111592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 122606686879756) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698111115) (lf 89620666974236) (lf 7748524305053594992660) (lf 14698111115)) (node (lf 68723570860077) (lf 8264952076524132401176) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766813) (lf 9150404814656219037748) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050869) (lf 882810541465698342) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 1044943972181205062) (lf 4630585349)) (node (lf 1315106069726691332) (lf 109963243708468) (lf 1044938474622943292) (lf 1315106069726691332)) (node (lf 50033081294923) (lf 900818891990007836) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 981902372551442496) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143965709) (lf 3359055) (lf 6936741458422261956616) (lf 42333143965709)) (node (lf 1966224) (lf 1008923975214694486) (lf 1966224) (lf 1966224)) (node (lf 12396716465226540220432) (lf 109963242799144) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16040714415) (lf 9150666047623862812768) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321931657349) (lf 3506557) (lf 1098976173398310924) (lf 86321931657349)) (node (lf 4362526761) (lf 8265105194513416765456) (lf 4362526761) (lf 4362526761)) (node (lf 16711753881) (lf 918833285130780716) (lf 16711753881) (lf 16711753881)) (node (lf 16577880247) (lf 122609103093772) (lf 16577880247) (lf 16577880247))) (node (node (lf 85835946946058649289785356) (lf 981874339434151964) (lf 765703201487142950) (lf 85835946946058649289785356)) (node (lf 139100905971869) (lf 109961363849240) (lf 139100905971869) (lf 139100905971869)) (node (lf 778319) (lf 981894682009878580) (lf 778319) (lf 778319)) (node (lf 909407) (lf 846770194809847850) (lf 909407) (lf 909407)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 122609640030288) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 1135007172595253302) (lf 9003056050843736145988) (lf 8486322024707295297670)) (node (lf 8634058123378647646346) (lf 981870486714056732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621465828) (lf 963883583377424462) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11745239183) (lf 3408215) (lf 9002857859474782650376) (lf 11745239183)) (node (lf 8929061901273753084066) (lf 5756068777307456864272) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2007251) (lf 1008908577555300392) (lf 2007251) (lf 2007251)) (node (lf 7986913395) (lf 127556167467103) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838921751) (lf 109962102702096) (lf 990902974870536204) (lf 5838921751)) (node (lf 11511308769138041061416) (lf 9297861658262689251352) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 138003407855819) (lf 1116994970222805036) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018089) (lf 134155384815628) (lf 17249018089) (lf 17249018089))) (node (node (lf 990895282853224596) (lf 13423370280) (lf 1098969576328790054) (lf 990895282853224596)) (node (lf 614467) (lf 7600977376260437671960) (lf 614467) (lf 614467)) (node (lf 876645) (lf 8855446060660679245876) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 1004418177570586674) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9740061023700435124228) (lf 3473723) (lf 1099000919389798492) (lf 9740061023700435124228)) (node (lf 10994520702001000833034) (lf 113260637044800) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121509793849541) (lf 9150503880653881835548) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943819) (lf 1117024662405972080) (lf 16040943819) (lf 16040943819))) (node (node (lf 10805715081) (lf 3490145) (lf 1044909887320621064) (lf 10805715081)) (node (lf 7852171285) (lf 927820693310341136) (lf 7852171285) (lf 7852171285)) (node (lf 16443482261) (lf 136352864600104) (lf 16443482261) (lf 16443482261)) (node (lf 68727597867109) (lf 74773166686216) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 88520954912905) (lf 878301993096364056) (lf 6936777493816350752788) (lf 88520954912905)) (node (lf 138001260109979) (lf 819738698689380376) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057741) (lf 1117004865827602476) (lf 68725987057741) (lf 68725987057741)) (node (lf 9298289549712696230074) (lf 122605479264276) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564827) (lf 13086752812) (lf 8560199070791429079082) (lf 1564827)) (node (lf 13758931077) (lf 9150593950447406153752) (lf 13758931077) (lf 13758931077)) (node (lf 1990891) (lf 927843783054721082) (lf 1990891) (lf 1990891)) (node (lf 1157563659344281824) (lf 1004418178241675324) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 1004423676336767044) (lf 1204359)) (node (lf 10805780625) (lf 927837191689322542) (lf 7453367414664683094076) (lf 10805780625)) (node (lf 13490512069) (lf 819740897712635932) (lf 13490512069) (lf 13490512069)) (node (lf 7986815079) (lf 138551887888448) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033385995) (lf 3260743) (lf 7748299118475156291592) (lf 5033385995)) (node (lf 11745452199) (lf 136352865214584) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412365) (lf 112155286667304) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 9298167932724164952142) (lf 7584211023) (lf 7584211023))) (node (node (lf 29139004497941) (lf 3195253) (lf 846770192460890124) (lf 29139004497941)) (node (lf 135801968418983) (lf 1008916277358231568) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761433) (lf 1135030259721961512) (lf 1761433) (lf 1761433)) (node (lf 139104664461493) (lf 97862910623756) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944730714125) (lf 878297595318222876) (lf 9002920916466635718676) (lf 15944730714125)) (node (lf 68723839311925) (lf 819738699360550936) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218701) (lf 7600896326860307644468) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980549853) (lf 105014501179430) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 172037) (lf 3473695) (lf 111063492853834) (lf 172037)) (node (lf 30239724216359) (lf 1116991671687995444) (lf 9003056046445689634876) (lf 30239724216359)) (node (lf 99740291179273090748661770) (lf 9150395794262824747036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860044900) (lf 1135026961187029056) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 8117333079141820743688) (lf 81000834017446539126980612)) (node (lf 32439284424723) (lf 1008926176385433690) (lf 32439284424723) (lf 32439284424723)) (node (lf 63228026216531) (lf 1116991671687872552) (lf 63228026216531) (lf 63228026216531)) (node (lf 1657386792662138960) (lf 122605479125012) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10268876933) (lf 3408255) (lf 103359462211596) (lf 10268876933)) (node (lf 8120623145) (lf 702645107438092312) (lf 8120623145) (lf 8120623145)) (node (lf 51133398278171) (lf 837769590141796396) (lf 51133398278171) (lf 51133398278171)) (node (lf 9150697582724241866934) (lf 115461539381260) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663780156267462668) (lf 1080953531236483100) (lf 7231970444888118886438) (lf 85837127663780156267462668)) (node (lf 138551150198940) (lf 981868287690801176) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827023) (lf 1135017069340753972) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 1004413778987139114) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 127558314950736) (lf 10134560903)) (node (lf 2751782921) (lf 918836589504331834) (lf 990902974870585418) (lf 2751782921)) (node (lf 51132727140427) (lf 1134992876326354972) (lf 51132727140427) (lf 51132727140427)) (node (lf 1117024664621449416) (lf 1117005970708299854) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11745222791) (lf 3359067) (lf 8560172030501967134728) (lf 11745222791)) (node (lf 1482805) (lf 8264825971336519286800) (lf 1482805) (lf 1482805)) (node (lf 14832787605) (lf 113254932676648) (lf 14832787605) (lf 14832787605)) (node (lf 7718199347) (lf 122604673400840) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 1008895936393117712) (lf 127550328799244) (lf 12282159251)) (node (lf 67624059232299) (lf 837753097467265048) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029675210) (lf 123151745286188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 860285395295158292) (lf 8389615675) (lf 8389615675))) (node (node (lf 221199) (lf 123156241842216) (lf 8117369126630537445418) (lf 221199)) (node (lf 1663171) (lf 9150503878454858579992) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 9298276004821570879540) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 1098976173398417458) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 84122371432583) (lf 3375425) (lf 747672307484426248) (lf 84122371432583)) (node (lf 129205167055019) (lf 119859854393408) (lf 129205167055019) (lf 129205167055019)) (node (lf 120960038027460) (lf 8265105201110486532124) (lf 120960038027460) (lf 120960038027460)) (node (lf 16980517099) (lf 9150512914241415659596) (lf 16980517099) (lf 16980517099))) (node (node (lf 3422724115) (lf 3260771) (lf 9002956938666584981512) (lf 3422724115)) (node (lf 7852171285) (lf 1134986279256391696) (lf 7852171285) (lf 7852171285)) (node (lf 65426781003847) (lf 1008918473160097832) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936103172250681396) (lf 990866690986729480) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 720660063086346376) (lf 918823944382414872) (lf 9002812830075578630164) (lf 720660063086346376)) (node (lf 9224227824150620029082) (lf 927825091356885016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861196) (lf 1008923970718318636) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727329235005) (lf 1004423673115541524) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564815) (lf 113260637044780) (lf 8560235099588448108586) (lf 1564815)) (node (lf 56630687948871) (lf 85764860084252) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 1135009369000771642) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 1044938474623066172) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 1004411581708681284) (lf 155653)) (node (lf 4362346525) (lf 131952334995500) (lf 882803388868755506) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 85766202261532) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 860261) (lf 1135017069743407162) (lf 860261) (lf 860261))) (node (node (lf 684626317392527492) (lf 3522881) (lf 945830694041518088) (lf 684626317392527492)) (node (lf 1053944578863022218) (lf 136352529055808) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 43435743043599) (lf 8855446047466539712540) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980517069) (lf 9150566957436944203852) (lf 16980517069) (lf 16980517069))) (node (node (lf 10134659219) (lf 3260777) (lf 882786895388639244) (lf 10134659219)) (node (lf 103366241173652) (lf 7527082309176361648144) (lf 103366241173652) (lf 103366241173652)) (node (lf 12618104422856248573974) (lf 1080977167783411752) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114419) (lf 1098953083654234120) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537361555) (lf 963877532842246168) (lf 8117414150532183326740) (lf 10537361555)) (node (lf 35738222026797) (lf 6715425574329711493144) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218715) (lf 900818893197967406) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020088513050675216444) (lf 1099000914557960212) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1597579) (lf 3293461) (lf 1098986069003329604) (lf 1597579)) (node (lf 1400995) (lf 1116988376039227438) (lf 891816085681651772) (lf 1400995)) (node (lf 128106595147913) (lf 981870486713892892) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1117004865827602496) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624369291) (lf 3260747) (lf 6936723444023752441864) (lf 13624369291)) (node (lf 131403384938639) (lf 1117004870861127756) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434513) (lf 136347495268392) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 9150593984532266614870) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836931263069331460) (lf 3449251) (lf 1044928579017981964) (lf 10182836931263069331460)) (node (lf 1107989974220161174) (lf 8265060158517142978576) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843401) (lf 819750793317302316) (lf 1843401) (lf 1843401)) (node (lf 8121147447) (lf 107764957872140) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477269) (lf 89620667170844) (lf 8117513229723985657876) (lf 33537319477269)) (node (lf 68723570810925) (lf 8264961083723387158552) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353181) (lf 109963242897460) (lf 16980353181) (lf 16980353181)) (node (lf 1056879) (lf 1004423674323501094) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 990902975072010314) (lf 13221666949)) (node (lf 10847144912192706764806) (lf 109964250497078) (lf 990899676335702084) (lf 10847144912192706764806)) (node (lf 113813212455051) (lf 8264979100320919928860) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282196226605860028456) (lf 1135043453861691456) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5301739535) (lf 3342673) (lf 8117369107938839773192) (lf 5301739535)) (node (lf 11289920815357227327506) (lf 1080987068958376032) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 12470512453668770955282) (lf 927841584031383592) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1974511) (lf 107764958093380) (lf 1974511) (lf 1974511))) (node (node (lf 12147925125) (lf 734172510832263184) (lf 107757508788236) (lf 12147925125)) (node (lf 3557105689) (lf 900805697581842456) (lf 3557105689) (lf 3557105689)) (node (lf 104576584825608357357895706) (lf 1008906378532012076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926621122665) (lf 120952655151116) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 121508719763613) (lf 95668450738216) (lf 8117450189224807006246) (lf 121508719763613)) (node (lf 516143) (lf 918844285347528728) (lf 516143) (lf 516143)) (node (lf 12987084341976450695200) (lf 9150503893848021368884) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 1044957720505810986) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 1044950569250971730) (lf 11208417415)) (node (lf 7046766601) (lf 1080966176089964602) (lf 1044950569250865232) (lf 7046766601)) (node (lf 51132727140421) (lf 1008916278163537948) (lf 51132727140421) (lf 51132727140421)) (node (lf 8255266859) (lf 1135024767264325718) (lf 8255266859) (lf 8255266859))) (node (node (lf 9346855575561) (lf 3244381) (lf 9002902895471056437256) (lf 9346855575561)) (node (lf 64325524299827) (lf 900805697044971536) (lf 64325524299827) (lf 64325524299827)) (node (lf 2007261) (lf 136347495432232) (lf 2007261) (lf 2007261)) (node (lf 16577880275) (lf 1004400582565707784) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 89620398538776) (lf 1099005860212703244) (lf 13745439023113)) (node (lf 103916399648923) (lf 963853888912687128) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 113263120072748) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 882810540257738772) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319067) (lf 95668450738220) (lf 7453331375972059414570) (lf 1319067)) (node (lf 11953940561512599404548) (lf 9298086838244058185752) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990885) (lf 1080963973643763766) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 882808887433527356) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 9518817189505810874372) (lf 3293449) (lf 107757508788287) (lf 9518817189505810874372)) (node (lf 6509830169) (lf 810743601377476654) (lf 9002902918560800620594) (lf 6509830169)) (node (lf 113812943986823) (lf 963856087935942684) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908965) (lf 112163608428608) (lf 1908965) (lf 1908965))) (node (node (lf 900803498022609030) (lf 3227973) (lf 6124985639985762959368) (lf 900803498022609030)) (node (lf 33538124898317) (lf 112163609403468) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 9298275991627431346204) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957100675276) (lf 9298167931624653324364) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 12013723795) (lf 3285391) (lf 1044916484389896204) (lf 12013723795)) (node (lf 1098981675319574676) (lf 927820693310537744) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14430036119) (lf 1135024762163740712) (lf 14430036119) (lf 14430036119)) (node (lf 139104933028069) (lf 81370235961356) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627475) (lf 1080971123154092056) (lf 8117450179329202356244) (lf 12550627475)) (node (lf 33539064504349) (lf 7527082313574408159256) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853149) (lf 8265060175009817395246) (lf 14832853149) (lf 14832853149)) (node (lf 16980599005) (lf 1004400584578973734) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 872488965) (lf 3391773) (lf 1004418178912763974) (lf 872488965)) (node (lf 6778363945) (lf 837768497676632116) (lf 8560199080687033729084) (lf 6778363945)) (node (lf 15638012041) (lf 1134992876326191132) (lf 15638012041) (lf 15638012041)) (node (lf 16040911015) (lf 1080977167783411776) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888523) (lf 3391821) (lf 8117315064743311228936) (lf 24740957888523)) (node (lf 1966254) (lf 1117005968225271886) (lf 1966254) (lf 1966254)) (node (lf 62128917192721) (lf 819754091852234792) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 9298167939321234718810) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 3391869) (lf 97861903990796) (lf 99516339626131)) (node (lf 3691421737) (lf 8265069165716397735952) (lf 3691421737) (lf 3691421737)) (node (lf 1646745) (lf 837768490630152236) (lf 1646745) (lf 1646745)) (node (lf 16712130775) (lf 122608834625548) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237020685) (lf 927831143905607708) (lf 9003001981259928535060) (lf 51129237020685)) (node (lf 103916399665309) (lf 837753097870065688) (lf 103916399665309) (lf 103916399665309)) (node (lf 794719) (lf 1116991671687970868) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 1099000915765919782) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1543577607) (lf 3162407) (lf 1098989367538212938) (lf 1543577607)) (node (lf 1035927981531652258) (lf 1008913531129298998) (lf 8560235113882099269700) (lf 1035927981531652258)) (node (lf 8634058124478226456770) (lf 109961632284700) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136905372803301) (lf 1008918480139583564) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301985295) (lf 3277139) (lf 7748479262460251439112) (lf 5301985295)) (node (lf 102816619585683) (lf 1135030264486920288) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 1135007169977434152) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105585) (lf 122610311200831) (lf 2105585) (lf 2105585))) (node (node (lf 5838675991) (lf 837759150552727568) (lf 108857020432396) (lf 5838675991)) (node (lf 8120705065) (lf 8264843990133075312664) (lf 8120705065) (lf 8120705065)) (node (lf 138003542139083) (lf 927843783054671916) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130793) (lf 127558314950668) (lf 16712130793) (lf 16712130793))) (node (node (lf 8117414157133615939732) (lf 10939269160) (lf 8560199068592405823526) (lf 8117414157133615939732)) (node (lf 11806492703664705601568) (lf 1080973871933161496) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15101304993) (lf 8265123228703135580212) (lf 15101304993) (lf 15101304993)) (node (lf 1958111) (lf 1004411580500721714) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1122313) (lf 3277113) (lf 1044956066809110620) (lf 1122313)) (node (lf 25841543503883) (lf 13423370304) (lf 8560280157574954451026) (lf 25841543503883)) (node (lf 12249052440094493458500) (lf 8043699236229295472668) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 2056427) (lf 1080987069293920352) (lf 2056427) (lf 2056427))) (node (node (lf 10035389081661512728588) (lf 3408225) (lf 9002920909869565952008) (lf 10035389081661512728588)) (node (lf 499765) (lf 79169132494864) (lf 499765) (lf 499765)) (node (lf 2007189) (lf 119860189937704) (lf 2007189) (lf 2007189)) (node (lf 16309182643) (lf 891787499385962504) (lf 16309182643) (lf 16309182643))) (node (node (lf 84122774184073) (lf 878297595049787416) (lf 6936741465019331723284) (lf 84122774184073)) (node (lf 138001394393243) (lf 1116976278524985368) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605901) (lf 138551887888428) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 909808494965243924) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826977) (lf 100066497314860) (lf 9002857878166480322602) (lf 1826977)) (node (lf 15369576645) (lf 9150566928849641881624) (lf 15369576645) (lf 15369576645)) (node (lf 1990887) (lf 1117002670965456950) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 909830485197799484) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 945863680263340100) (lf 1335429)) (node (lf 10805813401) (lf 109962841055278) (lf 9002956961756329164850) (lf 10805813401)) (node (lf 8486430125394151096454) (lf 1116978477548240924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876165) (lf 123158724870208) (lf 1876165) (lf 1876165))) (node (node (lf 2885787659) (lf 3162439) (lf 7305577260705321746440) (lf 2885787659)) (node (lf 61026049810471) (lf 123158725419104) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998050958) (lf 102258474057768) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1957999) (lf 8265123242996786741326) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 3506545) (lf 91264834125836) (lf 14161436819)) (node (lf 3691405335) (lf 927851484065415184) (lf 3691405335) (lf 3691405335)) (node (lf 1843415) (lf 1135026961187029032) (lf 1843415) (lf 1843415)) (node (lf 136905641205941) (lf 105014769303564) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14698373275) (lf 89620667007004) (lf 9002902902068126203924) (lf 14698373275)) (node (lf 68723570860061) (lf 8855247886883911794712) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305037) (lf 837768491032854580) (lf 15101305037) (lf 15101305037)) (node (lf 17249050845) (lf 1004410480183771174) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 1044957722384859206) (lf 1409392645)) (node (lf 1315106070263562244) (lf 109964250480692) (lf 1098981670956695612) (lf 1315106070263562244)) (node (lf 58829979639883) (lf 7527082315773431414812) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266164902) (lf 1008923970718318656) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217707533) (lf 3408207) (lf 7453250292487068925960) (lf 42334217707533)) (node (lf 1466419) (lf 1008923977362178134) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298487312) (lf 918833285130780712) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1974385) (lf 9298240000213807661152) (lf 1974385) (lf 1974385))) (node (node (lf 99516339658901) (lf 3539325) (lf 882808885621522444) (lf 99516339658901)) (node (lf 4362526745) (lf 8265123208911926280208) (lf 4362526745) (lf 4362526745)) (node (lf 1117015867253129368) (lf 1008905279020367916) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16577781975) (lf 12818448396) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127537679366701088780) (lf 981891931620196380) (lf 8560054953404329705510) (lf 85837127537679366701088780)) (node (lf 103916332548252) (lf 918817891968090136) (lf 103916332548252) (lf 103916332548252)) (node (lf 1843423) (lf 1008916279774150708) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 882810541734133802) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764917767) (lf 3162411) (lf 120952655151184) (lf 4764917767)) (node (lf 335911) (lf 102265520652346) (lf 990900775847329862) (lf 335911)) (node (lf 8634058124478159274122) (lf 1008892084880932892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110461640) (lf 981897981886939214) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13892722831) (lf 3424599) (lf 882780299124572168) (lf 13892722831)) (node (lf 8929043885775664726162) (lf 684626310882066448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728661) (lf 1116994970222805032) (lf 1728661) (lf 1728661)) (node (lf 7852679251) (lf 134155384815679) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893331) (lf 109964250185744) (lf 1044946171204288524) (lf 10268893331)) (node (lf 11511308763640348606488) (lf 83565836828696) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 120410684874907) (lf 1135009369000722476) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284712) (lf 860278798225293332) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 270363) (lf 112161125400616) (lf 8560235097389424853030) (lf 270363)) (node (lf 680003) (lf 8043699234030272217112) (lf 680003) (lf 680003)) (node (lf 942181) (lf 9150593965840568942644) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 1004423675128807474) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9740061028098481635332) (lf 3506491) (lf 1099005860212703327) (lf 9740061028098481635332)) (node (lf 10994736874783114616842) (lf 113262784528448) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13758980293) (lf 9298077833243826683932) (lf 13758980293) (lf 13758980293)) (node (lf 16846250187) (lf 8043708269816829296716) (lf 16846250187) (lf 16846250187))) (node (node (lf 87970662170760) (lf 3514795) (lf 1098953083654373384) (lf 87970662170760)) (node (lf 4094074901) (lf 1008885487810969616) (lf 4094074901) (lf 4094074901)) (node (lf 16443285653) (lf 138551887888424) (lf 16443285653) (lf 16443285653)) (node (lf 68727597867061) (lf 122604673957896) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805780629) (lf 837759151089598488) (lf 7231925398996240449556) (lf 10805780629)) (node (lf 138001260044443) (lf 83567179038744) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555702301) (lf 981897974504865836) (lf 53332555702301) (lf 53332555702301)) (node (lf 2072701) (lf 945837291984273428) (lf 2072701) (lf 2072701))) (node (node (lf 1826971) (lf 13423108140) (lf 990885382684540970) (lf 1826971)) (node (lf 15369543813) (lf 9298167903037351002136) (lf 15369543813) (lf 15369543813)) (node (lf 1925315) (lf 1008908577555349562) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 990895278490615868) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 1044942878508122180) (lf 1335431)) (node (lf 15100813465) (lf 963865988708352046) (lf 882808886426894396) (lf 15100813465)) (node (lf 128106595147973) (lf 837755296490553372) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 927853678659469376) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3342663) (lf 8117233999950018412552) (lf 5033517067)) (node (lf 11745452175) (lf 138551888470140) (lf 11745452175) (lf 11745452175)) (node (lf 62127843434573) (lf 113254932512808) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 9150666037728258162766) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182728842672787832836) (lf 3277173) (lf 882798990016725004) (lf 10182728842672787832836)) (node (lf 135801968418967) (lf 1080973871396290576) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101255881) (lf 1117024657037197352) (lf 15101255881) (lf 15101255881)) (node (lf 16980549813) (lf 122607492284428) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025429) (lf 878300893853155356) (lf 945837291111841812) (lf 33537051025429)) (node (lf 35738221912093) (lf 900819991233216536) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890863261) (lf 8043618184630142189620) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980549821) (lf 122606687223846) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 111057050402890) (lf 4630683653)) (node (lf 30239724199943) (lf 1116999922052169780) (lf 909834882237677636) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 9297969746852769595420) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807751488355205487820840) (lf 1080987063388209216) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 81000834017453136196747268) (lf 3211601) (lf 8560054936911655288840) (lf 81000834017453136196747268)) (node (lf 63225878470707) (lf 1080983768276009050) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618214931) (lf 1135006070465789992) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657395039200723024) (lf 105013293342740) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 12147957909) (lf 3441023) (lf 990895278289027084) (lf 12147957909)) (node (lf 8120623129) (lf 702645107706527768) (lf 8120623129) (lf 8120623129)) (node (lf 67626206978123) (lf 100059853537324) (lf 67626206978123) (lf 67626206978123)) (node (lf 2039929) (lf 115455096930316) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 1116999920441557020) (lf 846767994779959334) (lf 85837127663781805736230924)) (node (lf 1135011022429913244) (lf 1008889885857677336) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1843297) (lf 7600977391653600460852) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 105014769614890) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 134148203995216) (lf 11208302727)) (node (lf 7046766631) (lf 927843788759089210) (lf 1044946171204337738) (lf 7046766631)) (node (lf 44535388921869) (lf 918844285615964188) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 1135020369217814606) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3391835) (lf 9002893888271801679880) (lf 13892706439)) (node (lf 434227) (lf 9150269686876188377104) (lf 434227) (lf 434227)) (node (lf 16443400389) (lf 117653516058664) (lf 16443400389) (lf 16443400389)) (node (lf 16577896691) (lf 1004384089891045384) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 1008913528579162128) (lf 134148203872268) (lf 12282159239)) (node (lf 67623924949035) (lf 83567179005976) (lf 67623924949035) (lf 67623924949035)) (node (lf 8191345281055680184474) (lf 131948912050220) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266907) (lf 1004400583371014164) (lf 8255266907) (lf 8255266907))) (node (node (lf 778267) (lf 131952334995496) (lf 8560090984400371990570) (lf 778267)) (node (lf 1728707) (lf 9298077831044803428376) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 109963377115190) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 1098983324385181746) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 110510650499207) (lf 3408193) (lf 765686706262343688) (lf 110510650499207)) (node (lf 129204361715851) (lf 123156241842240) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 8265123215508996046876) (lf 1695823) (lf 1695823)) (node (lf 16175161549) (lf 8043744298613848326220) (lf 16175161549) (lf 16175161549))) (node (node (lf 5570207763) (lf 3309923) (lf 8560280116893024223240) (lf 5570207763)) (node (lf 103915996995733) (lf 109960826814480) (lf 103915996995733) (lf 103915996995733)) (node (lf 47834326425623) (lf 1080976068271767592) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724918087124272316468) (lf 990866691188293640) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1269787) (lf 918841536568459288) (lf 7231970434992514236436) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1008889885857513496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839366271999406604316) (lf 1008926169741606956) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 14020102025499227619420) (lf 1044916484390510612) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1826959) (lf 117658683621420) (lf 9003001993354556440618) (lf 1826959)) (node (lf 47834057990151) (lf 783712100156768284) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 918844287629230138) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 1044957721713770556) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 909834889686761540) (lf 90119)) (node (lf 6509830173) (lf 136350381572140) (lf 8117450195821876772914) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 109961632088092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 8265060181606887161914) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379382255801213173892) (lf 3547567) (lf 990866690986311688) (lf 7379382255801213173892)) (node (lf 8633913991695749628042) (lf 138549404860480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 9150593952646429409308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980418765) (lf 9298140910026889052236) (lf 16980418765) (lf 16980418765))) (node (node (lf 10403094675) (lf 3309929) (lf 81369229328396) (lf 10403094675)) (node (lf 134153036538034) (lf 9150395787665754980368) (lf 134153036538034) (lf 134153036538034)) (node (lf 14430134471) (lf 1117005965339246632) (lf 14430134471) (lf 14430134471)) (node (lf 136905641320629) (lf 1098953083654496264) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537361547) (lf 981891931351760920) (lf 8560136008302017871892) (lf 10537361547)) (node (lf 35738222026781) (lf 6862999526919656341528) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890977949) (lf 9150395804158429397038) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025498824769596) (lf 860280998456541222) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1597587) (lf 3326229) (lf 1099000917779185732) (lf 1597587)) (node (lf 1466531) (lf 1116999921649516590) (lf 8560181066288524214332) (lf 1466531)) (node (lf 15638012101) (lf 1008892084880769052) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 1135019264605519936) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3293515) (lf 7231871349203642138632) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 1135019269370642508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 138546786959400) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 9298167937122211463254) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321931657363) (lf 3187075) (lf 1098971775351734284) (lf 86321931657363)) (node (lf 1107989974220062870) (lf 8855355968876922372112) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2040033) (lf 837765192095219756) (lf 2040033) (lf 2040033)) (node (lf 7986667575) (lf 107758515421196) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129505521685) (lf 107212853215260) (lf 8560235087493820203028) (lf 51129505521685)) (node (lf 68723570810909) (lf 8855256894083166552088) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053652125) (lf 918833285130879028) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056863) (lf 1044940128051331110) (lf 1056863) (lf 1056863)))) (node (node (node (lf 107762072748165) (lf 3260709) (lf 1004423676739420234) (lf 107762072748165)) (node (lf 100617059360903) (lf 927841589735833654) (lf 1044942872669454404) (lf 100617059360903)) (node (lf 120410282221707) (lf 8855274910680699322396) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803303) (lf 927853686846767180) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301723147) (lf 3162451) (lf 9002812823478508863496) (lf 5301723147)) (node (lf 102816619602099) (lf 1117015863829921888) (lf 102816619602099) (lf 102816619602099)) (node (lf 14698602707) (lf 1008906378532012072) (lf 14698602707) (lf 14698602707)) (node (lf 16175194345) (lf 122609103093823) (lf 16175194345) (lf 16175194345))) (node (node (lf 6641530511650192507012) (lf 89619861667856) (lf 990899676335603724) (lf 6641530511650192507012)) (node (lf 8120606761) (lf 7526974227183351070744) (lf 8120606761) (lf 8120606761)) (node (lf 121510733439179) (lf 1116992771199516716) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034805) (lf 122610311200780) (lf 8658034805) (lf 8658034805))) (node (node (lf 121508719730837) (lf 98966985670696) (lf 8560172046994641551398) (lf 121508719730837)) (node (lf 1564859) (lf 927851484602286104) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095471648) (lf 9298077846437966217268) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 1099000916034355242) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355901063) (lf 3195187) (lf 1044957723190165586) (lf 13355901063)) (node (lf 7046766601) (lf 1116994973108994106) (lf 1098993765584617552) (lf 7046766601)) (node (lf 44535388872717) (lf 1135017067730141212) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 1008926176720978010) (lf 7181262891) (lf 7181262891))) (node (node (lf 18143082815497) (lf 3277149) (lf 909801896888844296) (lf 18143082815497)) (node (lf 3557187605) (lf 7526974222785304559632) (lf 3557187605) (lf 3557187605)) (node (lf 1810581) (lf 138546787123240) (lf 1810581) (lf 1810581)) (node (lf 16577880243) (lf 1004406080123928584) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910025) (lf 89620398571544) (lf 6936723450620822208532) (lf 1677910025)) (node (lf 138001394393267) (lf 981868287690604568) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555817037) (lf 119860189937708) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598971) (lf 882786897200971796) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319063) (lf 98966985670700) (lf 846770193803214890) (lf 1319063)) (node (lf 1459221259480481796) (lf 8043744270026546003992) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876163) (lf 1116992771199598646) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 1004410481660166204) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 107758515519556) (lf 1106053)) (node (lf 4362346513) (lf 837765199141748782) (lf 9002920932959310135346) (lf 4362346513)) (node (lf 127008023109831) (lf 981870486713860124) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 113263120072768) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803498022609028) (lf 3260741) (lf 6272559592575707807752) (lf 900803498022609028)) (node (lf 4094009357) (lf 113263120769102) (lf 4094009357) (lf 4094009357)) (node (lf 131405532717199) (lf 95660598984744) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554573144268) (lf 9150666036628746534988) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 14161207443) (lf 3375473) (lf 1098959680723648524) (lf 14161207443)) (node (lf 134153036538004) (lf 1008885487811166224) (lf 134153036538004) (lf 134153036538004)) (node (lf 16577650839) (lf 1008926169741606952) (lf 16577650839) (lf 16577650839)) (node (lf 16980582645) (lf 122605478772748) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698111123) (lf 1116999920173121560) (lf 9002893894868871446548) (lf 14698111123)) (node (lf 68723570860085) (lf 7600869289869380583448) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766861) (lf 6863008549512073887796) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980598973) (lf 860290894061338662) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 990900776048754758) (lf 1409359877)) (node (lf 1315079681447624708) (lf 98966985769012) (lf 945859281344397372) (lf 1315079681447624708)) (node (lf 1044945627757707400) (lf 6862999529118679597084) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781959) (lf 1117005965339246656) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932939) (lf 3457357) (lf 8560036922513145774088) (lf 42333143932939)) (node (lf 16107552912) (lf 1117005970372755534) (lf 16107552912) (lf 16107552912)) (node (lf 12396716473473078771788) (lf 837768490630152232) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16040911055) (lf 9298239996915272777818) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312403) (lf 3416479) (lf 990889780730806284) (lf 10537312403)) (node (lf 3691421721) (lf 8855364976076177129488) (lf 3691421721) (lf 3691421721)) (node (lf 2039961) (lf 98960341893164) (lf 2039961) (lf 2039961)) (node (lf 16712130743) (lf 111063492804620) (lf 16712130743) (lf 16712130743))) (node (node (lf 51131384569877) (lf 927848736091652124) (lf 9003056024455457079316) (lf 51131384569877)) (node (lf 139100906021045) (lf 7600896311467144855576) (lf 139100906021045) (lf 139100906021045)) (node (lf 778331) (lf 1135006070465888308) (lf 778331) (lf 778331)) (node (lf 974959) (lf 1004400584847409194) (lf 974959) (lf 974959)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 1099000918181838922) (lf 2617319431)) (node (lf 1035923583015338118) (lf 1116992774085738550) (lf 8560280149878373056580) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 918820090991345692) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803273) (lf 1080976074177642572) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731956875) (lf 3293523) (lf 8117414143935113560072) (lf 9731956875)) (node (lf 133603213631667) (lf 1117024662070427760) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810643) (lf 102258876825640) (lf 1810643) (lf 1810643)) (node (lf 17248952553) (lf 120959097626716) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838659603) (lf 89619861864464) (lf 945864778902454284) (lf 5838659603)) (node (lf 8120705049) (lf 8855139800492854706200) (lf 8120705049) (lf 8120705049)) (node (lf 121510733373595) (lf 1008908577555300396) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018101) (lf 134153237331980) (lf 17249018101) (lf 17249018101))) (node (node (lf 990895282853224602) (lf 13086752808) (lf 990883183661285414) (lf 990895282853224602)) (node (lf 565315) (lf 1117002668952191000) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 9150566944242804670516) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 1004413779524010034) (lf 1958079) (lf 1958079)))) (node (node (node (lf 22541666230281) (lf 3359035) (lf 1044957723861254236) (lf 22541666230281)) (node (lf 58827831877675) (lf 112161125400640) (lf 9003056058540317540434) (lf 58827831877675)) (node (lf 12248998395249496195084) (lf 8265060165114212745244) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1925323) (lf 1117015866312949856) (lf 1925323) (lf 1925323))) (node (node (lf 10035389081661512728584) (lf 3440993) (lf 945830694042075144) (lf 10035389081661512728584)) (node (lf 434197) (lf 109960826781712) (lf 434197) (lf 434197)) (node (lf 16443482309) (lf 123158724870184) (lf 16443482309) (lf 16443482309)) (node (lf 9224480056519836713138) (lf 1004411577682149384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893333) (lf 878300893584719896) (lf 765693305882492948) (lf 10268893333)) (node (lf 102816351084699) (lf 1134990677302902808) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398229021) (lf 963882476215304236) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 1004413777510744084) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269911) (lf 102265520603180) (lf 882798990822244394) (lf 1269911)) (node (lf 13490495621) (lf 9298140881439586730008) (lf 13490495621) (lf 13490495621)) (node (lf 1892547) (lf 8043744286519220420662) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 1004413780195098684) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 1004418178778546244) (lf 1597573)) (node (lf 10805813393) (lf 109964250431534) (lf 9003001997752602951730) (lf 10805813393)) (node (lf 8486466154191170060422) (lf 1134992876326158364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 131954818023488) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3211591) (lf 7453151213295266594824) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 123158725681248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998018190) (lf 4295327784) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211051) (lf 8855446074954330406990) (lf 7584211051) (lf 7584211051))) (node (node (lf 7748434236364146507923) (lf 3539313) (lf 990883183660941324) (lf 7748434236364146507923)) (node (lf 7986405415) (lf 963880281084444688) (lf 7986405415) (lf 7986405415)) (node (lf 1761481) (lf 1080987063388209192) (lf 1761481) (lf 1761481)) (node (lf 16712114357) (lf 93464864047116) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043618171440365453450) (lf 107212853051420) (lf 909808493958610964) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 9150395792063801491480) (lf 35738221977645) (lf 35738221977645)) (node (lf 16980386013) (lf 900822192135553076) (lf 16980386013) (lf 16980386013)) (node (lf 17249050813) (lf 1004411579695415334) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 106501) (lf 3408159) (lf 1098987168514957382) (lf 106501)) (node (lf 1315106070263595012) (lf 1008913530995081268) (lf 8560280145480326545468) (lf 1315106070263595012)) (node (lf 99740291233317385855918146) (lf 8043591149838238384156) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1908841) (lf 1008926169741606976) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3490127) (lf 765686708812726280) (lf 42334217805837)) (node (lf 32439284441139) (lf 1117010368419266646) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396716473473078771728) (lf 981883680853491752) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 70926084153425) (lf 9298276029010826690656) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10537345173) (lf 3359103) (lf 891816085010481164) (lf 10537345173)) (node (lf 8120705079) (lf 8855446040869469945872) (lf 8120705079) (lf 8120705079)) (node (lf 1794139) (lf 1116991671687872556) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 6375997452) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 1008895937198424092) (lf 6936777503711955402790) (lf 85837127663781805736280084)) (node (lf 138551150198964) (lf 927825091357048856) (lf 138551150198964) (lf 138551150198964)) (node (lf 1827035) (lf 1080973873812209716) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 882798991828877354) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3375405) (lf 122610311200848) (lf 4765048839)) (node (lf 2751782921) (lf 107214866481210) (lf 1098987168514834502) (lf 2751782921)) (node (lf 1679437) (lf 1080949679992602652) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 1008919579651211342) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11745222795) (lf 3490135) (lf 7748515291257270468616) (lf 11745222795)) (node (lf 8929061900174174208146) (lf 6641512492847125954576) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832787653) (lf 13422297128) (lf 14832787653) (lf 14832787653)) (node (lf 7852679219) (lf 134153237332063) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 918823943845543952) (lf 115454224498700) (lf 10268893319)) (node (lf 1531963) (lf 810731499300388888) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 13422297132) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 1004393986301149204) (lf 2056315) (lf 2056315))) (node (node (lf 270351) (lf 113260637044776) (lf 8560280133385698639910) (lf 270351)) (node (lf 1614019) (lf 8265060162915189489688) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 9298167918430513791028) (lf 827459) (lf 827459)) (node (lf 8658067553) (lf 1044932977064927282) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740061028098951421958) (lf 3277117) (lf 1099005867393450088) (lf 9740061028098951421958)) (node (lf 10994736881380184383498) (lf 117660831105088) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14832738507) (lf 7896134290838605381660) (lf 14832738507) (lf 14832738507)) (node (lf 16846250155) (lf 8265069198701746569292) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3539297) (lf 8117513223126915891208) (lf 1204243)) (node (lf 7852236853) (lf 1080943082922639376) (lf 7852236853) (lf 7852236853)) (node (lf 1098999269451923604) (lf 927853678659469352) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13724936103172250681444) (lf 945830694914506760) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268876937) (lf 107212584779800) (lf 801722102901522452) (lf 10268876937)) (node (lf 7010609527555859234970) (lf 109961363685400) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 1008919572671741996) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084829) (lf 1004418175557320724) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1237135) (lf 13423370284) (lf 1044928579018293290) (lf 1237135)) (node (lf 8412634141899923931268) (lf 9150666008041444212760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1080966172667019322) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 1004423675799896124) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1044942872669577284) (lf 1597575)) (node (lf 15100813457) (lf 981880387217866798) (lf 8117450201319434911804) (lf 15100813457)) (node (lf 110514274869385) (lf 85766202294300) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 981896874993221696) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3162443) (lf 8559955857719852957704) (lf 11476787339)) (node (lf 16040452267) (lf 1008918477656555596) (lf 16040452267) (lf 16040452267)) (node (lf 44535523155985) (lf 119852807585832) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960527) (lf 8265123247394833252438) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182836931263069331474) (lf 3309941) (lf 93463857414156) (lf 10182836931263069331474)) (node (lf 135801968320663) (lf 1117002668415320080) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950551) (lf 1135039055815114792) (lf 16711950551) (lf 16711950551)) (node (lf 9298276040563618513076) (lf 105015977410572) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 51129237069845) (lf 819744752848519196) (lf 990873288056635412) (lf 51129237069845)) (node (lf 68723839311917) (lf 7527091320773662916632) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218653) (lf 8264979113515059462196) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980353213) (lf 945860936248999974) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 565253) (lf 3522847) (lf 122609103142986) (lf 565253)) (node (lf 56628540203047) (lf 1135014320561684532) (lf 8117477227315245695044) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 837755296893321244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282160193960349040680) (lf 1117015860944044096) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1171471) (lf 3244369) (lf 9002776794681489833992) (lf 1171471)) (node (lf 11289668611578937106450) (lf 1117012567442522202) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 12470512453668972421186) (lf 100059853537320) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13577380161132323209296) (lf 122606687084582) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 99516339626117) (lf 3506559) (lf 1044938474622779404) (lf 99516339626117)) (node (lf 4362510377) (lf 6641530511643681980440) (lf 4362510377) (lf 4362510377)) (node (lf 51133398212635) (lf 109963377033260) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528440393833) (lf 122609640030220) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914386186389) (lf 1134996726765027356) (lf 8117414160427787976742) (lf 103914386186389)) (node (lf 138551150149788) (lf 1080947480969347096) (lf 138551150149788) (lf 138551150149788)) (node (lf 53332555735073) (lf 8043699249423435006004) (lf 53332555735073) (lf 53332555735073)) (node (lf 2056439) (lf 1004418177033715754) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355786375) (lf 3408175) (lf 134155384815696) (lf 13355786375)) (node (lf 57727112241161) (lf 963872585778118714) (lf 1098989367538090058) (lf 57727112241161)) (node (lf 51132458688581) (lf 927851484870721564) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449960523) (lf 981902379933450326) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892968591) (lf 3473755) (lf 7453376393276635529224) (lf 13892968591)) (node (lf 3557187605) (lf 9297843639466133225488) (lf 3557187605) (lf 3557187605)) (node (lf 14161584277) (lf 119852807749672) (lf 14161584277) (lf 14161584277)) (node (lf 16846332147) (lf 860278797419986952) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905047) (lf 1116982327450206224) (lf 1044950569250865164) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 109961363652632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 136347495432236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 846758098034458644) (lf 8255135803) (lf 8255135803))) (node (node (lf 516111) (lf 136350381572136) (lf 9002812842170206535722) (lf 516111)) (node (lf 1613893) (lf 8265069170114444247064) (lf 1613893) (lf 1613893)) (node (lf 13060808272824844976194) (lf 918834384642506806) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658034753) (lf 1098976173398679602) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 84122371432581) (lf 3440961) (lf 846751500762972168) (lf 84122371432581)) (node (lf 837765199679471754) (lf 123158389325888) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523139655) (lf 8855419025868775440412) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980467917) (lf 8265105227498765598796) (lf 16980467917) (lf 16980467917))) (node (node (lf 5570224147) (lf 3342691) (lf 9003001974662858768392) (lf 5570224147)) (node (lf 134702859460787) (lf 918813493921415184) (lf 134702859460787) (lf 134702859460787)) (node (lf 12618104422856248672326) (lf 1117004865827602472) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13724936101522781798452) (lf 1004423672310235144) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3959660571) (lf 927831143637172248) (lf 7305757411287486660628) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 1080947480969183256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492372788972978204) (lf 1135026961187029036) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 14020102025499227619388) (lf 1044957719029415956) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8191210140627507527822) (lf 119857706909740) (lf 846774591849726002) (lf 8191210140627507527822)) (node (lf 56630687883271) (lf 810733698323644444) (lf 56630687883271) (lf 56630687883271)) (node (lf 1876069) (lf 927851486883987514) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 1098983325056270396) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155655) (lf 3178761) (lf 909834883244310596) (lf 155655)) (node (lf 2214797329) (lf 136352529055788) (lf 8560172053591711318066) (lf 2214797329)) (node (lf 118211393167559) (lf 918820090991149084) (lf 118211393167559) (lf 118211393167559)) (node (lf 958565) (lf 8265069188806141919290) (lf 958565) (lf 958565))) (node (node (lf 900799099506311300) (lf 3178821) (lf 1044909887320064008) (lf 900799099506311300)) (node (lf 4094009387) (lf 138551552344128) (lf 4094009387) (lf 4094009387)) (node (lf 100949364644899552838074382) (lf 9298167905236374257692) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135039063198040268) (lf 8855446073854818779212) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 12013707411) (lf 3342697) (lf 945837291111350284) (lf 12013707411)) (node (lf 1098981675319574676) (lf 109960826978320) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16577650899) (lf 1008923970718318632) (lf 16577650899) (lf 16577650899)) (node (lf 16980549875) (lf 1099000913752653832) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550643867) (lf 1008895936929988632) (lf 9002857866071852417044) (lf 12550643867)) (node (lf 68723839311931) (lf 810731500105793560) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853197) (lf 1135002771931004974) (lf 14832853197) (lf 14832853197)) (node (lf 16980599029) (lf 1004396186532397094) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 1004413780866187334) (lf 7158066364012550996100)) (node (lf 3557138473) (lf 1135002774548742190) (lf 909830484191166524) (lf 3557138473)) (node (lf 13490495625) (lf 1080949679992438812) (lf 13490495625) (lf 13490495625)) (node (lf 15638257831) (lf 981897974504865856) (lf 15638257831) (lf 15638257831))) (node (node (lf 909820593553129611) (lf 3342667) (lf 747672310303211528) (lf 909820593553129611)) (node (lf 16174669969) (lf 981897979403911246) (lf 16174669969) (lf 16174669969)) (node (lf 53331750395921) (lf 109962840096808) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194287) (lf 8855446081551400173658) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516071190675) (lf 3219847) (lf 846774590507466764) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 9150503874056812068880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843353) (lf 95661806960684) (lf 1843353) (lf 1843353)) (node (lf 16712130803) (lf 122608700391436) (lf 16712130803) (lf 16712130803))) (node (node (lf 51129505521677) (lf 109964250284060) (lf 9002956945263654748180) (lf 51129505521677)) (node (lf 68723570745373) (lf 9150404799263056248856) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811278492) (lf 1008905279020466228) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1007735) (lf 1044957720237375526) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1105927) (lf 3309861) (lf 1044946171204460618) (lf 1105927)) (node (lf 127005875364007) (lf 981884785264377910) (lf 1098986069003206724) (lf 127005875364007)) (node (lf 129207314800843) (lf 9150422815860589019164) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404873) (lf 963882483865796684) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154239495) (lf 3195219) (lf 7231970428395444469768) (lf 3154239495)) (node (lf 100617462112403) (lf 1117015865977405536) (lf 100617462112403) (lf 100617462112403)) (node (lf 16309248211) (lf 1080963973643681832) (lf 16309248211) (lf 16309248211)) (node (lf 17248952553) (lf 122609640030271) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237015) (lf 89619861700624) (lf 1044942872669356044) (lf 1237015)) (node (lf 8120606745) (lf 7600761203478323494936) (lf 8120606745) (lf 8120606745)) (node (lf 138003542139091) (lf 102258876825644) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121131113) (lf 127556167467020) (lf 8121131113) (lf 8121131113))) (node (node (lf 846764701413228692) (lf 100066497314856) (lf 891803991053746214) (lf 846764701413228692)) (node (lf 1564855) (lf 963880281621315608) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450596896) (lf 9150512901047276126260) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023647) (lf 882810542271004722) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13356032135) (lf 3309875) (lf 1098993765584724050) (lf 13356032135)) (node (lf 1400875) (lf 1116999922454822970) (lf 1044956066809086032) (lf 1400875)) (node (lf 51132727140365) (lf 7600977378459460927516) (lf 51132727140365) (lf 51132727140365)) (node (lf 13355992209000575352874) (lf 1117012567778066522) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 44531361882121) (lf 3318163) (lf 7748542312855034740744) (lf 44531361882121)) (node (lf 7852171315) (lf 79167790317584) (lf 7852171315) (lf 7852171315)) (node (lf 2007237) (lf 112163608428584) (lf 2007237) (lf 2007237)) (node (lf 16846315731) (lf 882780300131205128) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677893641) (lf 107212584615960) (lf 747678907372978196) (lf 1677893641)) (node (lf 103916399583387) (lf 1008889885857480728) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 123158724870188) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 1004410478975811604) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319055) (lf 98960543219756) (lf 8117414162626811232298) (lf 1319055)) (node (lf 11953940561512599404548) (lf 8265105198911463276568) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876131) (lf 1135007169977516086) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 891816086688284732) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 122608700489796) (lf 1138821)) (node (lf 6509830161) (lf 95668450885678) (lf 1044932977064804402) (lf 6509830161)) (node (lf 8486466157489772093634) (lf 1008892084880736284) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638241477) (lf 117661166649408) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3293509) (lf 6567707497755597504520) (lf 1138699)) (node (lf 1351112876580225036) (lf 113263121031246) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1071978770998051014) (lf 98959536521256) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554170441932) (lf 8043744299713359953998) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 12013756563) (lf 3457393) (lf 765703198936973324) (lf 12013756563)) (node (lf 1499191) (lf 1116971880478670864) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1080983764853276712) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028021) (lf 105014500835340) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12550627467) (lf 1135014318682636312) (lf 891794095449096212) (lf 12550627467)) (node (lf 33539064438813) (lf 8043591147639215128600) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733389981) (lf 819754092523339828) (lf 121510733389981) (lf 121510733389981)) (node (lf 139105067049149) (lf 1004406082137194534) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 73733) (lf 3490077) (lf 1004423676470984774) (lf 73733)) (node (lf 1315106070263595048) (lf 107214463828020) (lf 990895278289190972) (lf 1315106070263595048)) (node (lf 1663051) (lf 810733699129049116) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1135020364117164096) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 3490125) (lf 9002758780282980319240) (lf 24740957921293)) (node (lf 16107552912) (lf 1135020366734786638) (lf 16107552912) (lf 16107552912)) (node (lf 12396644407632502292496) (lf 98960341893160) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911023) (lf 9298276025712291807322) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925139) (lf 3473789) (lf 1044932977064558604) (lf 12147925139)) (node (lf 8120623157) (lf 9150512881256066826256) (lf 8120623157) (lf 8120623157)) (node (lf 16711950489) (lf 109963242799148) (lf 16711950489) (lf 16711950489)) (node (lf 16577880279) (lf 111057050353676) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569869) (lf 963877533110681628) (lf 6936741474914936373286) (lf 51131384569869)) (node (lf 139100906021021) (lf 9150422813661565763608) (lf 139100906021021) (lf 139100906021021)) (node (lf 778327) (lf 927851486481334324) (lf 778327) (lf 778327)) (node (lf 974911) (lf 860290894329774122) (lf 974911) (lf 974911)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 115455096930384) (lf 4764803079)) (node (lf 1035927981061849222) (lf 1116999922186387510) (lf 9003002007648207601732) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 927827290380304412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 1117004871196672076) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956871) (lf 3342675) (lf 8560136001704948105224) (lf 9731956871)) (node (lf 6863008549520194945170) (lf 1135043458626453624) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728709) (lf 109963645501480) (lf 1728709) (lf 1728709)) (node (lf 1990771) (lf 127558314950719) (lf 1990771) (lf 1990771))) (node (node (lf 5838659591) (lf 107212047908880) (lf 111056043720716) (lf 5838659591)) (node (lf 8120508441) (lf 9150287705672744402968) (lf 8120508441) (lf 8120508441)) (node (lf 138003542139035) (lf 1080966172666970156) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712114409) (lf 134148203995148) (lf 16712114409) (lf 16712114409))) (node (node (lf 990895282651873428) (lf 13423108136) (lf 1044926379995037734) (lf 990895282651873428)) (node (lf 581699) (lf 1135017067461705752) (lf 581699) (lf 581699)) (node (lf 843877) (lf 9298140896832749518900) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 122607492530226) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 79790579942186610048679940) (lf 3391803) (lf 1098999263142862940) (lf 79790579942186610048679940)) (node (lf 58827831894059) (lf 112163272884288) (lf 9003056064037875679324) (lf 58827831894059)) (node (lf 12249052440094493458444) (lf 8855355975473992138780) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1925291) (lf 1135030264822464608) (lf 1925291) (lf 1925291))) (node (node (lf 9731956873) (lf 3473761) (lf 990866690986868744) (lf 9731956873)) (node (lf 958517) (lf 918813493921382416) (lf 958517) (lf 958517)) (node (lf 14832672917) (lf 131954818023464) (lf 14832672917) (lf 14832672917)) (node (lf 2007157) (lf 1004413776705437704) (lf 2007157) (lf 2007157))) (node (node (lf 10268893321) (lf 819744752580083736) (lf 9002776801278559600660) (lf 10268893321)) (node (lf 138001260109995) (lf 810731499300421656) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 1008918473160097836) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 81370236452884) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269903) (lf 10939269164) (lf 8560172049193664806954) (lf 1269903)) (node (lf 15369609413) (lf 8855446045267516456984) (lf 15369609413) (lf 15369609413)) (node (lf 1892515) (lf 109963645550650) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 945859282216828988) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 990899676537126980) (lf 1138823)) (node (lf 15100813469) (lf 918829992434565166) (lf 9003056040948131495986) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 810733698323677212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449944167) (lf 136352864600128) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033287691) (lf 3227975) (lf 666607517010395144) (lf 5033287691)) (node (lf 11142328850567594819598) (lf 131954818703472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 13422133288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 9150593980134220103758) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 3178869) (lf 1044926379994693644) (lf 1220629)) (node (lf 100617327796375) (lf 981894679593959440) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040023) (lf 1117015860944044072) (lf 2040023) (lf 2040023)) (node (lf 16980549861) (lf 105015306240012) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 783715955829489692) (lf 8117477200926966628372) (lf 1286173)) (node (lf 35738221977629) (lf 9297969744653746339864) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101304989) (lf 7527109350565335220276) (lf 15101304989) (lf 15101304989)) (node (lf 141304224522429) (lf 1004413778718703654) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 1099000917913403462) (lf 4630618117)) (node (lf 1368103) (lf 1116991674574110772) (lf 9003002003250161090620) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8264952078723155656732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642281) (lf 1117012562409111616) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000833945388945089052676) (lf 3539279) (lf 7748398197666958622728) (lf 81000833945388945089052676)) (node (lf 32439150206995) (lf 1008926174237950042) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728595) (lf 1008905279020367912) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723048) (lf 12818571276) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 99516071190661) (lf 3383707) (lf 909830483788398604) (lf 99516071190661)) (node (lf 3691323417) (lf 9150593946049359642640) (lf 3691323417) (lf 3691323417)) (node (lf 51133398278219) (lf 1135006070465789996) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 14965932044) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 1008913529384468508) (lf 9002812839971183280166) (lf 85837127663781805736280076)) (node (lf 1135011022429913244) (lf 963853888912883736) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1827031) (lf 1117002670831239220) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 1004410480452206634) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3391789) (lf 127550328922192) (lf 9597689991)) (node (lf 7046766631) (lf 109964250529850) (lf 9002956972751445442630) (lf 7046766631)) (node (lf 44535388921925) (lf 1116978477548437532) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621465800) (lf 1080977173689270350) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13892706443) (lf 3539287) (lf 8117450172732132589576) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 684626312492679184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443482323) (lf 112155286831144) (lf 16443482323) (lf 16443482323)) (node (lf 8255332435) (lf 74773166129160) (lf 8255332435) (lf 8255332435))) (node (node (lf 12282175639) (lf 927831143100301328) (lf 120952453726220) (lf 12282175639)) (node (lf 33539064487979) (lf 819738698689347608) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407790235) (lf 113254932676652) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 1004396185324437524) (lf 8389615707) (lf 8389615707))) (node (node (lf 778273) (lf 119857706909736) (lf 9003056034351061729318) (lf 778273)) (node (lf 1630403) (lf 8855355973274968883224) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 9150666023434607001652) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 1044957721042681906) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740061028098951421956) (lf 3350935) (lf 666607512983797768) (lf 9740061028098951421956)) (node (lf 102816082649227) (lf 119857706909760) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832738501) (lf 8043708243428550230044) (lf 14832738501) (lf 14832738501)) (node (lf 15772246187) (lf 8855365009061525962828) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812111379) (lf 3162467) (lf 8560235080896750436360) (lf 1812111379)) (node (lf 64325524299797) (lf 1116971880478474256) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 981896874993221672) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389300) (lf 1004418174752014344) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10805780617) (lf 109964250251288) (lf 8560090972305744085012) (lf 10805780617)) (node (lf 9224227824150620029098) (lf 918817891967926296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718491165) (lf 1135020364117164076) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558109) (lf 990873288258060308) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1826967) (lf 112161125400620) (lf 1098971775352045610) (lf 1826967)) (node (lf 1630279) (lf 9298275989428408090648) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1116994970222854202) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 1044940129527726140) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 3195157) (lf 1044957722250641476) (lf 1204363)) (node (lf 1008894837687255184) (lf 1008901984982138926) (lf 8560172059089269456956) (lf 1008894837687255184)) (node (lf 15638012103) (lf 109961632120860) (lf 15638012103) (lf 15638012103)) (node (lf 6912794663) (lf 1008918473160097856) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3195211) (lf 9002677715489687502856) (lf 13624270987)) (node (lf 11745419407) (lf 1008918479804039244) (lf 11745419407) (lf 11745419407)) (node (lf 62128917192783) (lf 123151745122344) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 9150566962934502342742) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 3342709) (lf 945849385739436044) (lf 10182836929063844724740)) (node (lf 855784546461073558) (lf 1135017066924834832) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711868617) (lf 1135043453861691432) (lf 16711868617) (lf 16711868617)) (node (lf 2023543) (lf 103360468844556) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 837759151358033948) (lf 1044916484390387732) (lf 51129237069837)) (node (lf 68723839311901) (lf 7600878297068635340824) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353229) (lf 9150422829054728552500) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 1004418176765280294) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 945866978798223434) (lf 10000343173)) (node (lf 10847144912193109426215) (lf 837769597188259894) (lf 8560199085085080240196) (lf 10847144912193109426215)) (node (lf 120410416455883) (lf 900822190524940316) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196222757368004648) (lf 1135030259721961536) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1140973575) (lf 3260753) (lf 7231925392399170682888) (lf 1140973575)) (node (lf 11289920813158069854226) (lf 1135026965952036954) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12470404365078690807826) (lf 109963377033256) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1657395039200673872) (lf 105015977697340) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 10537312389) (lf 95668450910254) (lf 1098981670956531724) (lf 10537312389)) (node (lf 4362510361) (lf 6862891440528599253016) (lf 4362510361) (lf 4362510361)) (node (lf 67626072694859) (lf 918834384642424876) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121147509) (lf 120952453586956) (lf 8121147509) (lf 8121147509))) (node (node (lf 121508719730843) (lf 1135014318951071772) (lf 8560136018197622521894) (lf 121508719730843)) (node (lf 532543) (lf 1116976278525181976) (lf 532543) (lf 532543)) (node (lf 12987084341976450695248) (lf 8265060178308352278580) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056431) (lf 1004423674591936554) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 990907373118521426) (lf 11208351879)) (node (lf 335881) (lf 981886984287633466) (lf 9003056054142271029322) (lf 335881)) (node (lf 42336231399437) (lf 963880281889751068) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 1008923977697722454) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842263877932630150) (lf 3490139) (lf 7748524298456525225992) (lf 7600842263877932630150)) (node (lf 7852171315) (lf 702640709391581200) (lf 7852171315) (lf 7852171315)) (node (lf 16443400341) (lf 123151745286184) (lf 16443400341) (lf 16443400341)) (node (lf 16443662547) (lf 1004393985495842824) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026202252887867526) (lf 1116999919636250640) (lf 1044956066809085964) (lf 7896026202252887867526)) (node (lf 94905178124558541550600218) (lf 918817891967893528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 138546787123244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 846758100181942292) (lf 16980599027) (lf 16980599027))) (node (node (lf 778255) (lf 138549404860456) (lf 7231970447087142141994) (lf 778255)) (node (lf 1459221259950268482) (lf 8855364980474223640600) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1892581) (lf 927841584031465526) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 1099000916571226162) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 110510650499205) (lf 3473729) (lf 882780298318807048) (lf 110510650499205)) (node (lf 1053944579064422562) (lf 131952334995520) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523106831) (lf 9150566931048665137180) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517093) (lf 8265123241897275113548) (lf 16980517093) (lf 16980517093))) (node (node (lf 5570256915) (lf 3178857) (lf 9003056017858387312648) (lf 5570256915)) (node (lf 134702322573461) (lf 810727102059282448) (lf 134702322573461) (lf 134702322573461)) (node (lf 12617996332616565440534) (lf 1135019264605519912) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13724936103172250566708) (lf 1044909887320743944) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 6107144219) (lf 927848735823216664) (lf 7453331363877431509012) (lf 6107144219)) (node (lf 1548349) (lf 1116976278525018136) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 1135030259721961516) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658288700) (lf 1098983322371915796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214830105) (lf 119859854393388) (lf 8117414167024857743410) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 819740897712603164) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852597349) (lf 963880283903017018) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 1099000917242314812) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p35888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199498a52f18dd64bc295cc3cd25714b5e1e092d6a5a30f5496852dd8b6a4b72152c3c90549125e2dc849684fb088c13e428184460a0213fc22304fd0fd61ea83f48ab316d42ac445387b2114a226c3d90899112e1ec844aa50f089494344918b721242247c5b9091d12562dc849486430f1c1904325878e0c92193c3c7064d0df61e2837c86ef0f141bb4375878a0dd2127c221049d092e110824a84a30884128428384460a0a167c225059d0b4e11282d289970f6c26542498442092220ac3d7082914462db8510863f0f1c18f4323878e0c8a16bc22505ad0b4611282d085ab089416a428584460a1220bc3d7082d104e1eb8412881f0f5c207441187ae1042227c3d9089d11461ec8450a6e31a9494945618b6a15822aec5b50ab9156e2da855a8abf16d42af528387b24a0a2e6c5b30b994d7e1eb935ea63f088c98f41d1844a074295dc3c72575209e4918826849b18c41264835906a0782984d30907c94dbe07d8c4691ab23cc46a536d8df64dae1f2888f12394da62c98dd2a6cf0a6c04e8280a6cb208c48e53638cf219fc2fd536183220232151c7cf054607f29afc0670c62105a06cc0d901aa009a1f2c3cd07c94d762f6801d25c54d6e2d587e30b854ba625292e8a65b4d6c9968b5d066632fa996c34926594d6e5d88ddb066e33529acc203070a05f40da5357832203340fe53558c161952418c88510614d061089340a6a708640bc53518eca0dda2e3c5ab0b8d4d3e3138654a69b1a8c35085faa6970f1c0ab831ea6934d249a58b5b066a2d5a9a5c34d067632f29a4c34f06720d2c5cc5345a68a4d240d681af20ed4d2684d81a921094d1e3138650a68b424483e81ab2199354602d803f0105332614c827e988f0f3401d811f26120f925d3ccc9174d30a66a88c57188e0e0c6145343977e2ebc1c18b7ea68316ac3f185c3267f4b64947533187b219dc2fd4d51a66235741c28d5086f30f141bc4de583c607b40bc4cc99bca0d241998cc89bcb338c19b8de4a67b07ac0fb8178974f2e9c5b58331177d4cee99a9336a6730064041533780b6093a99ac62f0c561f3a999c21302f14cc61c7839b1bed4cbe3b28378a65b2e6c1988bb0a657186c027863f00e64ca6482880b91ce202a993c03f02ea0222992c0c1052d0dee1e2837aa6470f143b2837aa643061c0e6531f8cee0294141531d8c0218fa138c09304e14c6e35786ab0bf54c660498274a62f2c4462d80af1ac14a2630083e4a47b119c232845b2479364694493172632363c1a68d90a6330ccc19d8daaa62f4a245ca8b83066a2e1a98ac09b04e9223e473888ea62703ec01c82f925664aac08f482391ce208a465c607119623144858925108a245c988c233261f0d3c37d530d8c221e6c38e530b879a11a40d592b9259a4c26448882590ee2092983c5e90bd61dc2982c5e10bc61dc294ac63125294c0e30586270ec14c0634d880487971f541df8211073a0f2a97fc853107d4bf6431881ca5f71d843f287cea5f30f5c2dc85b7082d4bde04d827290c7249443152f584324bce06980f2a5e3044c26552ef901222221f1c03107c54bb61eb806101ba105a126c22100ce0a8412652eb840a084462752e98956127c59052e790f2216e49b885a83d307a40fc80f2a5cb23ac415c92d10551d863b0875f0bf54b8e110824ca52b088494a52e18c1a1c3432852df82fe150a249c5b901ba124a96ec767098e157296dc60b0cda1a2a96cc88111e323cc47852d78eba06041ae52d5878a1db435087cea5a716d41e2876f0f9d4b4602183f4a59f1c343cf41d18dd6044c16941cf839e078c0e852cd85d203e40904ddd86920cdc6ee52cb8c0608ca964c25504624b1e03892c5908220264938808a5870a4407082aca5831d943e752bf84c608c295ec79d0d190f7e1e683de87cf0f341f352bb8e6e0574191489d913a24944434171913a249441f416b82e205ac0fe52b98c0a00ec1f352b78d8e1b043e752b581f60482959c60705f208d2958c20503c2170c419893711d14abe1e986d301f6130a956c12125572114410c90b10414a8e215808a811b1d8c2ae408b811a003404547ff8e961d443e747f787b219dc052844e820b17fc404880b0fee1ffc48c89050df6176431f4103820a040c0fe484ba546212a249c6b109254aa60ab8178a54f05540fe48518b72124a401c80310a11af63d986bd126a24dc48652a5922e224e492889c8feb1fd444952a3924a23fa456c9111159214e49288528ff71fec46552a18c36100a94fc63f12031fdc48048958fee225294ec8a112422322426c927109922963ff88a4a537249442552998c3a18fa40bc911102d1a4610a81c88d1b1a442f0868c82ab056c0ac802682a705540a98026a52f02cc237529580ce093a949c5b5087e124a0eec1dd03b21d641af8781252321b449b8928a51f0efc1e5480591de201448786baa51b02bc074528ba5160d04194833d19914a2e9458de50656338a945c32f068a32f2944d28925160d1c1978b98a5174a246f2832d177d4a261a08329067e2e9a943c1070dc20b4a942c1e503da0732941c18503121142940c5ff0e8e1bd293fc1e703de073293dc2eb24f549f617582db23f949ee17782db240149e672584ab162149de73584a7163549d619f8341131949ce252849b1ca90f861e683e0a4e300bc01c803520ed) (ReplayFast.packedGroup 6 0x304075541d8aea1f542e2541b873634d2a0cc17d282f1d641af54158fde1732a09c66f04fd50463eb940fa51e1e04485887aa81b083405993b6a81704c40928026a81309a41af5407a6e210fc06d80d70ab61324013540591f6234c28153b58fd24ed2a01c2112759500609f81c8a7ff1f849d145998fd216649ce53fd909222429fdc85b10294fe60fa8178a7ef1d742188542a7eb055419253f38ede15829f8c15706454ede94793b701d54fb634d93a3a786245435d52f78f0220c641889328437086c97b868327454fae0c0875d06bd4e8e10d92f726fa374c1bf8dc327460ebc6d587e304224ecc44088f10b8e08449d9887b10ae34d46cf84a7160a0a9c6c282692722119c147482d905a03aa9d1d37d1ba6370c61c857327454bde9be8dd306fe37643ea8dab04224efc6ec937d1ba6086c9f58dc325ee2c142508dc727da159c6e6937101ba0aa29f7c1810a854bde9f58dc3077a37649be8dd3147628dc10a93ed0ac6159c97b8dcca7db0dfc9c9d37d27254fae6d58dd926fa374c1bf93e98ae24d029f3c15706494f9620485faa7c7016c97153e18fde4e6a9efc7d7251d4f762cb85cca7b306242af53d78d3212129e0c63108294ee60f780f2a74b1d5c2a1421b84364df43ca87f0a72b21dc498421b86fe375c9e093a504360ebc2d28dab272a1f846e98211251e220443c88f110b60ac4953cdab0422375c3f08d351b3e4ee415585c7079208540798a3b146e127c6db8dc700f601fc2dc86b10926125498f8443054a009c94a8183254d4f4e34c93d31b09086e6eb93a5278236ac3f0837f18724f0c10d8dd304064ef461c849f1b8e167c9d185691b9a1d8c21f855f03260eca65cc43f0abd086e9e093a50b3232e46d585cd04364f5a9d2d3c11bae0dfc6ec87d3077a4f3c6e98dab04224a3c43f890f27b24eb42b185671b9a06249d253db842604d40e453a59bb21f4c1da876f0d76157c34c93a4a5ef4bdc6db53d99b56375c65c84ab093e36dc5828dc7042a4bcc04093d786922e529eac443014d4f4e6e393d1887e124a9c5d38b0d7507763ac878103ba24a442d8294a79f085c2cd85cca79b08749e5c5930b994f2621f93c783261dbc2af533b8eae4cea9e2c93111e2170a9e0d3c11b6d1afe9e1887f121e1ae635f87a30d714f0e10193baa783370c6eb837f0a46374c3ef84a51b5608449dfd3b3277b220447885c6a7771f8494753b9817a03446c2869b04d20a529dbc81911014ed62ce9394a7671f8c94753b189260ab29d7d2e5036d4eb63f1928f25b217129d5c6831bad4ea60699370a74f05f40db53a5887e371a9d1c37f27214e860db92e50b894e7e3b1855e922b220c48a539d843a17329cdc21d273316542e65397902e23bc2e3538ba716171a9cac2170b994c9699285c4a727374c9c8d3411b554e3e3ac8780a71b17149c5c8f112254e2634f8296a70f189c99b53858c4a1952416c81710594e0e3fd888ca7031acc158537f921623aa9bec5231b6d4dee3ab8780a6f306246e65377900223a29bac09d014a21429b9c05700b207f297bc18925ee03cc0e480cd019e04fc0968026a6af1f5499dc5c3264b23ac985c90b0f014c0e3fe883aa5ef06241f4807b00fe072423c812d088a009a96fc60b0ca14b3e0f088fc903703ac35d881b12294b363528494a593005c04152b38c0a4db2958c60b268d4a863ea928d8aea170a944c14b174d332608986eb05a90a8e1e482a2974f16ac958493d84424cea465c2ef119524ee01792c89273080494649378b6a4d5a49ac031251124b61108cc892570f0c9924927a6922e9a492c22126050f8e1e683e2924700ec98549218cca4bda48dc5ad25bd24461e792a091e700e495948e780764b3246fc7e5259d0a561e18294887b0f4421e45c58b5617121ffc3cf07fd10161e78404852f0f0c14b443987a210e2442c03b07c113061e984c088030f3c2004403879e100a25ec3d3097912fe1e984be8a8716b42a144858b62121241bc885106d220e44288829037221440d41e191e60782417c8f3105d22be47988ae916b23cc45a487791e6237a40cc8f31031002e43b800a909321dc424481390ee204a406c877101921a643b88688ffb239c3fe48c191ce2302408c8e71021233647388cc921f2444487485f9222217a42cc91110b1234e49188d28ccf24b4333490b925a24aa46dc92d11b522ae49688aa90df24b44374857925a215a47cc93711f1200649b880091b324dc46c48b1926e22c2436c93710d92426485891a91cb242c4724875921621d2435c90b10d5238e49088e2917b248445e48a192422282407c921101d22ee49388ba91ef249447b47f3924a1fca462c92511891ece49c87b291fb24f43d948fb92761eca47cc9350f65199e48486668bbb23e42ee48f791ee177241ec8fd0bb920ee47d85dc83c320ec0f048399072078241bc83d03c120ce41b81e0900320cc0f0400b9002002a3fec7fd00151fe63fc800a8fe71fcc005435d87820d721afc3c106bd15062d6854089fb16bc27e45018b5e140227fc5af09fd140e2d78502890f16c4243443787a210da21dc3d1087510d61e8843489870f4c26145c38b56170a2dfc5ab0b7d17062d585c0a6cf088c9b353618b6a4d829adc21126b54d461e29350811b16d4046533784424cda998c22326614cbe1e2932ea62b)) (q (ReplayFast.packedGroup 6 0x4f4e10784a127a551be1f484f4a8330e9c1349418a8db052c3908500987315dc61c546b8dde0c2a5bcc49f16f151a630483e498730e4c61c546782aa009c1638322a8cb39c424f8e58a75f08140bf8569275e170a93fc2050aea49faa31d4611afa15a461554618ace15d4611545f82ba14425a8c56716a10436088810d03f932062b885730aca3202a2ec141038d516e0e69321030a0a0a59bc1870756071a597d45b166e1264597545b894e127474b54598fae1d5c2b5940ea8af0f140c381fca87b036c352943ca8ab2fdc2b38beaa6ff1684a00937f004d4f7614086a927b9514635880dd09294f560c280d727a94fae1c1826927d551360e08102a8770d7ca16928ea767084413483830eba06049d9943986be50b6437887a946f28dc1f354238cde0a02a0dc3af28754fbe10893b290b31d749f7485584d20e0c147885510b2216c43f82950f464a3a9f2c499094e2c4a65cc187265d206e2cf8763087e32e4342855903de131c33e93e50921196647c94388caf195c2ef865882731f7c107881a825304a409c8026907320e40755397841e4e5c07653778b56052c9bb85c6a7274e4c0c682cea75b184438e53ab809a090a9c9c1d127260b429cac11903fe06d29c9c6e90ab94dfe0c1812d03914c9608382cea5ef170c9bf877e83bb09a40ee527f8faa4c926ecc4c50f7a15726ebc3db07b2156a6e9c4450322157a6e6c0190289371e21f8daa916f20dc45b4db7831a07f26d5c7b50f72367e2af8d3583de2142418c831036d30e60be875925ee06da582c827106528ee3ab891b272a1e0251cc0b91026224251bc63f04fb2404444421b843630e49d5827d146e2c1410a8dab1a6a0e0c9908d9e946f28e451b8dd8947330e49d58dd726fa28e46e94a37a72609f613e8c39042a4eac10d8a3b146e36dc6e1c1cf24fe0734a0d80f284fb30e49d58dd726fa374c582827d1472376213ecb051b86079c13e8daa9b874eb4582427d84fa30e49d58dd726fa374c10793b3110223c42508dc7094e370c9b88dcd0ace4d6a9d6cdd704fa30e49d5937d1ba612846e386a51b6e086c51d8a37039e49fc0e69423227612540c1818501ce102c013803f21994df610b94149baf375c9d68b0526fa371c61c82152756086c51d8a371b6e4bcc0e781cd283700fc03d9442a6fb09f424f937ca75730e49d5939328354eae61c93ab2837168c6ec53ab9b5630e42b187d72756374c108940f0eae162c6e653ab8b2e30e29c9cdab073a34d29c8c3c528594de601f9373004d4da6203848e98734df46d58c3926d2370c2b9944ca6d336ac61c941b26d237649d59393187209f424f8db71b8e4e442b49378a74715d49a05393a7264e8c2b18dab18725136a0d9390a727158c9c98dd8a7bb19dc4285393987236ac1cf9392a75b09f4255937c99731d8c65c53a38b2a374a9bccdcd087e0fa423c5369987236ac953c20327be2204478857526b54a1e2a681fc9b0b243c35b4a3984fa129ca28427d9b5634d49439369042a086c51c8dd7054e36149d19321039a367c0c2838304d209f48f24a399b564da451c93b51ba6084469a9287042a086c35993a32642367c1c1940327664de444088791b8623c442d92a6a7474eb451cd28726d208546ec944d1ba628e49ee8dd694733764a268dd31b564a1c9b4821504361acc346859b1472073c93f8209274603caa26cdab1a6a4ef610893bca75b168c9b453a382ea2e529b4cd3526d2370c61c80b528994e6610e87e927314da661c8d3526d20e6c6d5536998724a1c9b485991ba608146d593ad0ad237343f186832746375a9b4cc391bb24da46e18dd9043634d405a83a722714da69b48c39043634d41d3922f0aea4df69be8dd2a6d330e4a2a820526d1515661c9455283a4da2a2ac8f511064f7c6d5544f91a623b2a1ec40b09294a1ea2794551a6a086c51d8a371b5650f40e794571e6e44e479983831b3e061c3b2837905621f9c3cf86e1250e1b0c9b187350f9d515e5828d350166370c158868328a950f6a279455276a374c3f18b05041e34d410d85630b4a16449d685c51b860e0c47780b31b3e205ca1e81870eca0dec0758d8504f209dc06184510926371aa2acd351bb236ac1ce8b05041a513c10d93bd2272374c05982171b86166c51c85cd0fde375aa29d0f104ae429aa28c6831b85513e69a8b05187202bca26c21b1b560e6c89c544b91b623aaa24c21727bb1fbc9ee544790ee150a981c2170b36505251cc2170fae086c51d8a371472166c0e781cd264205ec0c48183030a367c6e683870eb24a3c89c887910f621fc436890b121e4b5c1af813f09d2134c04980270efa1aec90d922d008e181436a86950d2e00dc0809302a7db4a3c0db882f11014f4e06180eaa7474e8c9f693d2a88b4ff41f2481b8d32030c40d42cb848a0b2c013541782fa505aa21c183030a009a9bcc21b0ac615949bc54178726505aa20c1fd062e0a9241cc817107150fe46d88b2a87b083c10d80c101d6205440b885b11de17143d187d5052a376413382691b3e50ee0c39322a873243435d54378fae0e74a0654358a4e022a9dec7e3277950ce39787cea86310c4a17c69f090950b63b4837928571b943e754298d3e0a529ded3bd0795509e31f942592022102a11c21b0ac6159c9bcd37903995086060869b10354f7e1cf93dea83f) (q (ReplayFast.packedGroup 6 0x550e1b08282aa831e74a9d553f85ee06a495a553d8ec61562a9dc66f0d1d54e6337868aaa6f0a64a1155358e6617eaa98c60305da08d2a97c2f303524ab411a552d8cda113aa95c67708a102461e980ff01221fcaa5cc61b009e100a83fc61d27553e8630d863e9eb3209408f4f4d8e6e517a7a3c03d04693d0601a802f20fd3c5e08082e1058254bc11a4f099e2e3c241708f1d05b252e279cd38307cd3c26304803d09da137c79c86d902020c441299530847b3ff4791803d0c123d1c7a68f171e123c74a9582e501f208d441f88471092218c4118121035a08f47a082c109ae1b6479c4f4d9eb2182401e8f171e123c74a958f4d01f208d436a883f108e2114431882312120b0447383930df93d1e7918ffd1f423c5c7848f471e993e86304803d09da3c5c78480f905ca0c441298233107e218c15f86d909a23ce27a3c6d505ca03e427683c92a5a095ca518f469eb33e847ac82f91fb554ce30386d52a6308cc15f952f90c620faa96c0390c0e54b411953ed84064fb215dc2bb047d54b61e28847108a208c484812129b61bf27d0c2e705ca3dfa789c1010db2130a6c3cfa111f908f61ab8f1301f20f341e383c9035a0e4c1c28f410f32379c6c382bb09da0f141e4823d047620f43f9865b011e0a12a95c28729823c4aa94c66d0d1d549e1c38d2caa4b0e7c6a955238a6e130aa90c42b02ea022aa8fc6c90d15547694d8240aa37059c62354c7884610527fecffd0c123c8a7fecffd298e3d1aa8cc04d02ce01ba137c23d04de23daa22c5e30be21a3a7fec4ed078a0f1c12b8f23007a3ff499282d92889545e3a386fa9ffb3c247918ffd007a13b412b9445a88a4b2a7fed4d3078a0f1c16c82f905e60b443708ffd076a1e7427a54ff8a6e10ea276c4ed293607a4a7f551580e24ca431e55139e460a247d955118c3618f2a87c3c905553e967d28232a9c314cc369873b0df5401604980951f665384802550d85de08caa85c03107ca4bbc0385509899a157aa83c26500622244444880d120201cc19d931caa0b0cec1a68d3aaa0717a43475501901653c2a7fc3c9055153f60e283b8a9f71acc34554f98bbe17a434554f7878a0f1ca7ac10705ad53ce38a8752a94b529465554eb807a53ac11954f1809e01caa77c03902ce097ca4054ed8be21c72a5cc79b2971538e01e94e2a9d7210448094b2a9d300f4a228232a9cf013c0b38072a97b0f141e39021297a3f1aa72c0930171538ea228230a9c30f141e48677014a0a12a6fc8d511f95376a12863ca9ab00341fa54a98cca10e2a13c7fb11314f96301942725954b169628230a5570d7498a4fa18b62032c0f04f9981f20b9495540ad907e211c3f98823015a04827c8c7fd108d3e169f28e55093a2c627a9c63100ce09426c0c03905da059c95544ed89da3d4c6c084e91f213c3e3b986fc9b0336047d094a908c63e626c0cd8105b23e14a6a8f910c1200f411a8847111e0f9ca6a8f911f32119478754d589da13bc7a954a99f0a360416c8fa98c1200f411a8fa5908e223c1f34f9d812a211c40880ba9f1b186c1ff4f898a0a3b7602e841489db3e747c68fa11dba21144848d8105b200e44238823023e13b47c48fa51f513e26a6a8d8105b23e24a544fa59f1a138c7d044ed9f1a3e8430486071f2213b47d44edd9f0a00e46c082d9046a17f430486031f223e9476e8477299d3e367c68fa929ba3e1447954dd9f1a3ea47c486071f3a00e46c082d9108e2114411890929b93b7676e8d8105b23e1412f948ea993097c1194f8d8072360416c84e71f2218247c688471f0a08d27c6cf9d0072360416c8823024206b47c6879b2991537609086fd0ee65322a6dc197299553661c98d46a9af211448486f6a9ab3e14a638fa504c232527c2d4c11f0a0a2478754c9832e0f140d683b91f193e2636a94c91f113e7607d80f91f3a3e24a69c3c5078e044e08986eb05ad53463368686a99f10a4a66c04107e9532e3b983b8a9930f141e386cf0da60b5c0898f9ca98f0f24a5154c5845a530e42180b8a9830f141e4941290cf1b5407c94c1057e219c4318823122e4c3c08f54c1866e0ce4a5fc11f26ca1beaa5ec6e105a152ee04980ba9087203c42154b9878a0ed2955c11f25564b2aa5bc61b009e1012a5ac039023e4aac11954b38c364c72a34c03d28d152c63128414a95f1b6408084c0a93b52ac1194d8d92121bea6c0cd8d1f1252746c054ad846a52ae37d949f921221126c6c2db1b030f1c1e4949f1b020f146c68d2904d2504c7c254a9869a1beaa53c6d50df5528e36482aaa93f527ca52852d29455296a528331066e2e1aa52cb55066632baa51d49f04360cd419c8caea9431d1c10d549fa93a0b6c7c4549d878a0f1c16893250dc23d4c17c8fa8a9370f1c1e4949980b60922a4bc3c10eb223e2a4ac7e1276f08349db5493a926525472a84a316315256255849f1625524e58d8e57094239aa9fec03d07be4ff411854918422083c585542b8dd250aaa47c039045952360588201036d522e3f7939ca9131c1c38b931aa85f032ca1754878e42052c2815485842a0732a41c02f04be181c177948180e651fe9628232a8fb0134018807325de0f82a3dc1930ede157297bc7d525ed51e606680cf004d060e0c2818328ef01f403c8026a8eb05f43ac835ca8e71f542b385c4a8e31594218849924b1) (ReplayFast.packedGroup 6 0x4bf48248b4717da2f8c2188bda968f3df459e87990f3a41d47fd82f720ea2cf427084cd203e419401d860501f61b4c5a34add967a167c59e8475209241640fd85b303d616e45f18bf308fa12848198add179e2e8621080f2972f0d841da4b958b6e16d486e4b8f86c20eca5c6c56917a52e16274901e969b11a41f34b47823e2cfe9b286fc967b41b43e087bb0f8e16d45d08753172e1e7c59e83b1170a2cfc5f58569169d2cfe83687bb0f8e2e843a98b970f822cf43cf83b1170a0eb483a8ecf0b6a1f6c39f8b3f17720d2c5b24b3f8b5216e42b48565168e2cfc5a2875d0d0651545a64b858b662fc45dd834b16cd2cf65d087c10f762e5c3cf87c70ea641d48368ecf0b660bbc5ca873f17221f6c2d485b50b722e3c5c685690aca2cf45c583af0d062e145c9875d28ab1a6424f86bc972f1eec3e38ba10ea641d483685b30b6a5514aa49455172e159c3798b8e972f2e5c1a28b6caa932fcc5c886f317e1551683685b30b6a17740f581f317d305040e44ba1a0da16cc2da95452a922e8438d85dd8bba55345f4857517d955362b4856f17e52e86aa2954920da07ac0f98ba10282072a5d0c1f70f8e16d41d882fd064655345d08bb9066a1c545f5554d8b6616d4aa68bbb17460cd438a8bf0aa9b159c5e08ba9066a1c54a2a5549a0da16cc0f581f30b6a2e445c785670ad22e5c59e84eb0f36072aaa2c2ed2a8713ac7be5531a5fa4122a14c0cb285153fe0f993daa967437427a540f88424aaa9dcc211073a422a084c10909954c4e4848902a1873d2c30090c31e4209849898f0d00760f94448882510924d149dc8f5109c63d140d682f302414ee679082f704654d162db85b501ea03ec07c8f3d1e361bac26553139e96430c790860109ca13ac2698f451ea23cf43bc86d3007a0f94446890905ea1bf286ec3db25e1430e130803d0c024d1422a931325fa221c44888892186218c412884912023d1486e84e527714d1601e860107ce221c448888910c62094424890121ba4d149dcd3b91e194f0617c8232a7731cec3a38f5127724c3436786df0dc23cf478d80fb05ba0afc19d811ea7730b641195345807a18041f388891202437427587471ea13cae795935f1e214c4e22a92fd21863d1427283e5261f00ec78652fd8b6a16e4960c66d08954aae02e8410a1bb18042db85b929663cac9af92991e21430e22e84691e6142f63ea8784a11f1dbc0c9837aa1171f5c3ab940e96a3019c9e048cb875a4cba2eecb4916a22d2a1fec7e725810fce07c86d505d2047c97e82c0829f09f431e40c783c64ee2056c7ed273902ae06386d30052181c465814f05f254bc2ee82b301560a24479883f108e211442988c51046242426192b50dfa1bec0cc81ab0fa21d5c3c08931125221dc43692ab0a8502ae2ee80291196031c0a782f901561b4c1f883f30082010c007908f07fa208c95a80ad05060d84270934487fb181c1fe45dd8052232c0638607029e0be405586d307e20fcc020800f21160a242ee908f85f2181c36981ab02421a3c4118773123a1bf21fec91d07f917762ee80ad05060d541608863122e0ff2845c0290c0e0be4369804111e64c4c41f8847108a218c4118909256a1bec0d585dd06760afa41ec0550481177627090c2829f232c063860701561b4c1f883f30082010c014800f107a053c2ee828d0512424484695490d1e1a2c14182810d920eb414c909d2116095c659483d9196031c30380ab0da60fc402080430052003c41e82ef0bbb08d441f88c5098614d422890950a6e1772465c0c701560bbc36986070052003c021804101f60404847883d046a211448483f107e6181c1fe483d851a0a24848954321190ff637e87730d1d02ae0638041008600a432d866d015603ec84a83fd107e224c78185dd89c2426a1fec6070bb902ae063866d0da60fb402080430052003405590950c0e02541fe883f0bbb0bbc2ee43fd8bd2196c1e988c511ee1fcc26084f707fa55322eec235051219bc84643f9857e0cec37d40ab8156031a056c4e1217102ae055860705f2010433685e90cb61b4c1f883ed07e600a400683d3119e247c41e84c10df613dc39d84150bba186c1fe83f9015a23cc14486550cde42ea056c0ad1c8a1aa424745dd87da00342f484f7082a0be4336804100524374aaf90bc815700a430382f90cb61b4c1e9882510924ad408f88f3046606ac055800b11961774484930e919717a446550e385324b8a465c6d307da0104014800d1196130427b83fd082a42f627090e09e07025423094fe829f0b9c17c908e818f0104aac90eb0086427c07d8f031e0a0fc41f980290026004400783d507a612dc33684510a6a558442988c509863c4c25f85db0ba61b3c862952f0bf64344aa29557217a024c98c82730fe60d5406390e3029e0b5487f82d92a62211c4118121034206640f088732ab555860208043213e03ec01482ed103a04840d59560aab30104021909f00525564aaf956189c243f2aafc09501f606ac23085370242207444988c5087655762ed84c2aab71b5c36c835caab3010402182ed213d438e3138625215e01548715557851242f4aaac66f2a85554e3128412aa5f0a34a975551a56a130c462881caa9f0ba4160554d882a424aaa5c4c1000e1012aa4c68f212e1e74233909aaa8f0bd41468234aa8b19bcaa0947b0505)))) (q (q (ReplayFast.packedGroup 6 0x16cc2db85b902ea14cc210847920aa40bc23e8e789e973bf4594902e9e2700dc27490189e0316dc2dc861d0c3635f67d1935f205d31de337868898471f7c9c54b3d823607ac0f984eb1ef23db40e48461012a31dc7808c2309b63d9c3008037169a221c4488813017606bc59e8f6098473de40f581f303923dd429b85b30b6a308c6bd81af28c23d843cd8d7c9e03025423082d91e0223143018035046a211c408888f01760f9c0d78f671ec2136c17e8f7517c63d6a780c2d9107e08d63018035046931de275811b18ee20fc78082d9006a09849654f0183d607cc0e48f010f360ef263bcc771e030a347b04c77918a18440f581f303923db47bc879b167a0bf47ad82891eae54ec23c84db1eea2f8e29b8f12967b1e6c4628893077613447ba85371e063c4c3328f5b06c23d5a0cec6e1020e0bfc16a411b833a31dc7a58fd702363df4278828d05123fec7e1879b2ab2184423c953a8237046c63b901f1e9600dc0ce904920da3c04268906501f62cf41f388871122224c4628813098641642ed8fc31e062f8a59ec19d02364124268906501f641b47808c77203e3d2c01b85d3167a130a824c4e303393f5e0ce84e31fae412408d81eb03e616d40e48c22a09313ac0ce4fd7833a550c7a5819d03563f5a7a3c6091e8d046e0ce811b1faf138c83644df80224ce208dcc77203e3d2c01b811b08be0f844488825033a16dc2da853720ca0f6c97884df1fae3df407c81ab05ca0482180c66d08a5046e824811b1d9e41b208dcf4b2ab23f0c63b901f006e3c041f08891102641647be8f011e9655647e1809318ee407c01b819d023605842da85b90cda0a2422980bb001e007c0cb81af028a0c047fd50599e023d2c63b901f006e06ac819c28929752cf63fd8b3c9e0331dc80f845508ba54c263bc4e703392f8eaac9048967f015430f840295cb1b4c59f92b4833b41640ce84551e96116ca98419d833a407c5728f4b03d607cc2da842709c2133c274906d20ca3df40e481ab17c6412429b8c6097c7109c2da85b908e6112c2f094cc964316d42dc847d0a6e31da572c19d203e3c04270906d1e9607ec0f581f309d23df40e481ab20b203cc0738ae507d22b8a419c3e9164106760ce80371e95067683a860507ce223448488330da64be40ce82f90df5067683a883325f2045c25b819d07ba13d41788be29d9f11d497e4be38ac616cc2db811b02c21cec369860507ce221c46280fb098214cc0a5888d1212224441283cd1d9e16d495a86fd032e05fc3b987d10b4e059c1a68f01084241648198be30b6616e423e9311174e38a2988c09700a2002a97cd07510661b4c0ce860507ce2234484889110263df498886fd25f24d92988d311068e046aa65c0510fe54c4683a88330da6067430283e7111a242444888130dea4c4497cc5b50b7214dc2b790492ab219b42298fc31e96023c14480ba906741d430283e7111a24244438863023616dc2da906507b64bc47eb956307f31b5430282e901f20fe20ced0750c0a0f9c4468909112220944438863079a046c76785b70b6a4be483283db25e23f5c36a84cd20da134c7be82e911ce03e437d81ff033a0afc41985750df920ce2d985b70b5216d42dc8e9d1d260544a3680c911a620ca9b2c4e520d94c4683684e51ef94be683a860507ce1b4c44689091122212408d82ef262130ce39d853297e7017497c4b298b6e16e45944b858bbe540a08dc11b1e952b766df8c330ad236f208dc11b15ba13448324add89c613ac8369545209214dc56e81f327b616d47be81ab0a563182594c05d083a10421f9c0e708fa2ca208dc11b07e641b2491c45f07cd0fce27290750b6e16d47be803307e6248c1ed92f109aa2fcc7eb901f01f23d6495c4923a0ea3df41f9803320ca03ec2709365203d0fceaa2904908b6416208dd0752a8a412404a84611246046c1f98f7d035602ec408884711e50fce1f98923806600dc5c28f7c823741d408d83f389d20fcc269906487e741d480f8605169a22444068887118a55148248add0b6a1b4c29b84c31e2603d47eb813b02ea14ac2968f0107e640cca788e67068a36c21f9c1f70b6e1f1c2dc935f081e0c942f582d28237158caa290490b6e07ac0f985b51efa07240d5811b203e0f54303828d05f23fecaaf812320ca208c978891d1fae1b541f986fd06aa532a08dc1ab2a8a4124230892325723f5c4488b95104a419407d811aaa8b551483295612a92558e2698f7caac316dc2da85b9089a112c00f955b8be2132aaa4cf4b0b6e16d41ec954520ca4bc47eb85b90cda11cc23a8453203e41b400f892309961b7c83a4f599eb22242aa2cf4b15ba5514aa48f7caab316d42dc9557814a19dc229554d8dc20b52aa4c5b50b724bf4336847308aa4164229901f011e029401b8fc307c2224440982890172039c0ba8f00aa8b03ec01992fd08e6115423a901f20da06ac08d945590422cf644683e0890713ec27c848309024b3a56ecb3d09ca3df42719075099a419407d84e1203e00ec56e845526cb4ae4448882505e2047a5f9c5b70b6a4bc426c8fd705d23df25f1c47520912b762da8b3d0b662b743b985a7032e139427084cd09c63df480f906520ea00ec30280fb2612046a5ebc499093e2f5a5efcbd1094a2f7a5a3c7a30b89032606280c90fe52b7656e84e516792b762da85b915ba) (ReplayFast.packedGroup 6 0xf9c448884904c208cc17784eb1f89121e00592fd08e6115401a811b0c0612ec44883e7090e403a25dc0350236180c42484ba890f16d400585b90cda114c04792fd08e600d408d8603090e204442384bb84c208c2243c77508aa00d430180b9090e0984a6e8230890f16cc2dc84a3095635d2240c28d05ea08d2219c47d167d101613e83e487e71874026825d04810b0e30192be829b180c118404b8c020f9a005c00b09ca012a062c66f0505012e005811b0b723db407f8095009613847b38601006e117c1f388870fea218c4498f7108fa100c59f8439000e011c7aa85db0cb619947ab8299125a09241aa830f05863d6c1b08f61051a098464d404b80163da40258f670c2611dc20c85b70b725354208404b82363da430085b90b6e4d7c7aa82571cce3b6c026950b01ce3dc2005c11b0b6e16e459e800b1ef23db47c185ff00963d9c01b8b4d1112240407f80c51ed24d7c7338f551db609743a3931c818b3e0c7bc8f670bfe00dc5a688871126118404a81eb03e60724062843708fa3dc2062c0ff0bfe00dc5a6888d1212221c3fa83d11d7216dc2d485b50a6e14ec7ba83db25e23d6c36a80c50e7a1d0c47b865d086623f446a814d09fa14040298402829b16cc2db85b91d2215a463a40ff8b6e16e430e861b1eaa4d7c7b440c58daa3f5a025c4cf1eea14dc0fd81eb0b6a3dc406280c91ed22ca476d80f3009503262da85b908fa394a062cf7103f607ac2da85b90832109c7b48edb01e60fca005c4e90015012e0738b1680173c4c59e811b09a605341e68601006e11a4005804b2082413436983e7110e23dc2db85b90c3a186c7cb935f204d012e2348037023618041e684d30b6e16a42dc809501fe3b1c834804b126a0314443889111121fd494d8893101a204c480843b087213e429d8265019240ac9af8f9f0c3a013483f824128fa18fc31e87230d3605243a1853c8193186c02784810192101207fc469006e3c0c07ec89d07cd012e08d860109a63bdc73383e72056221c449843908fa4142005cf13167a053423480370236180426985b30b6a16e42eb85db0016410483480950cba19841f3888d1212012c77b8e67205611e4828847d1ce639d42b392808097134c02580e720a1032631f80730e7a1d0ca6f946c809711a406280370c020f9c448881309f222244808ec70b5202dc0cf8263172e542c39e874300964b3a062c601009216f2005c5db0bae3c4c59e814d08d200dc08d86010b6e16a42dc83e7110e224446288130eee3b1482680c91dde002c2618009000e03f407f80c50d3a121c7cb935f097613e429c85bd81c60994a854539916e121227cc469006e069c07280b6897707ec0f580e708f203cc2168b10890f221c94d825d2a0e41fa062c5b50b722462005cec508d200dc30083e711122404443929b0fea175c2db85a90b721d6c29c800b2972409c9af8f97009a097483f824128fa18fca85863d0e461a6c0a4874301c60394967400b8eb63b1423480370c020f9c4438891079a16a406284bb0016024c24344bb8b6616dc23c8e7c801716dc2dc84bb1fca002c813804d26be3e5a243c69d1d8a16cc2d484791c9614a4744873d0e86199c3d940c58d3a14e43ad8469006e18041f3888d121222444098887118a1fd42ed85670dea1cf43a188f911fa23a445a80c5090e13e427d8ffa818b075406288a50b8d13e645a81e10b7a1212064cb3d0eee41347628f13029a11a401b811b0c020f9c4468909110e23143fa85db0bae0f342d4883b0eb614e47339027160a1a747fd84bb09f213ec0648479203e159c37a874311fa07842de903ca03f16cc72585290e8e3a227fdc5db0bae552a7f2c4bb07f61fca452c469006e15a44524b059cce409c0ba806b1d8a16cc2d485b907fe100c27d805108f240f473a8bd10b7a2c140b44e678b6e16e4a07483b88d200dc30083e7111a239448488911026221c46285b50b72130c00480f51076246623c8e72914b128405b47779e262cf40a68469006e046c30083e7110e231444985db0bae1eec2d985b70f8e025429b84370986001c3bb88a51e0e05d448c87530a652466210903708fa4172452c88912022244424880d006e098c5cb92cb068e01ca3bbc5db167a3c4c0a68469006e046c30083e7110e231429b84c301ea224c04a843717c619944448901111a239448488911026196c2eb88a50e8e1bd43bc8919172e3b8c7728ee10eee0d840078282972f1804131863e92331eec3e385b50a561d4c73348a5812a20ee035803f02ea1d1c3bbc6f50df61ddc16c8145032e02dc2bd84a101864e5a0a6c11b201240943a3814c8eeb16dc2dc861d0c36185e7c9935f2005053681284d3202a1b4c08d85ff1d8216a47fd8fc9029a175c3328fb70c2e246448082610c7d185e37a86fb0ee61de416c8b971fc9053629b86d30bfe0f4478188a3114a24243fd883b0dea12f426186170c32186c3ba8777029a50127fdc6d317c6231448b8fd785ce1bea29ec53d0a764b3a7e1c05b01113df62db85b91f564d7c81b41098b6e16d40844107820e0b52789d045167a046c8388f1309d2406422f85ff07ce22244808f7d0e7614a4822901908be11e478090550b6616e431c8e45093e392a7becb3d208a046c8388f1309d2406422f85ff07ce2224480874702363c042ff863f1efa098c77e4f7da08a)) (q (ReplayFast.packedGroup 6 0x51d29efc20327bd5076102941c9f4f034c966409981323e9a8e3c61b0c3a471aa40d481293a29a41c289bca93b0e1c1cf899ea903294c5428393134551f61da9461877a517e0c3837ca88f18041f1540f99ea128467c54058a8a11426e1c2151b854ebe02e8421264d4e5e306874f08564d3a9b6c6210c461f3a871c62721c54dae30794cea6cb16149be53399cca2c5c2508e52a62306242ae530d80ca104297fc1ed03ca072297cc6690c1617ea978c62908254afe03081fca55b085406781fca5034a0417282f924214a068d082e722e945de940921705f245da940c2e705ca46b2861c25309d93c267848f22a0ff07cc0f89075a8560b52836c22107ae18c43b0506589a2517a4c1c5690b8526064c089830bf54166101820d04122b42824c5ab0b5e3a8a354c6a90bf5371e2c0843f1b8e40ce2e681e303ce157c3df8850a04f028c2a68450a03f086449b94771b6f16d46db4ffb8ad61d5c9bd94591262074ca234fe9842a4bca7ebc17f1fad06d610281b49fcb083c25094729faf08140db4ae580720be45724f9b8daa0afa7cbc5b30b6a399463085751cd12f6e2b38bda9e5703eca914f1181f603e47e8473d8c6a1cf42738f110c06134480a826101f63c9c79582ed1f0d3e3e370871c9f0f00e495682329efb0bb46474f2b8356138c80c4f118c6a1cf4130860100760f94448884917e53af607d86d905ba311c19b82be9d070a641b093e30bd209fa6c0c6110cde3ae25f9c2ed0465120e308930d0f3610ee2f8868887f31f6c9d740998c6a02640058f10813336047c9803d0c020f944468909112220941fc8f9f01323e8c2718fab08760bc436985b30b6a4ad437e81970ee6169a21dc1051b023e4c01e860107ca221c04c8fa307f23e7c2718fab0da63b3c7cb8891104a224c43184550b3e16847888f9b2a7e025423e8f8f087219947c383b917e60d541b0954f1f1502660828d811f2600f430083e5110e231444983f91f3e2fcc75e8f2b01324bf47cb40998b6616a42da85b90a6e117425f8e7f098639cc72485db0dae14ac294843b17a63a0c04c820b0fb6120a795c3f91f3e36047c9803d0c020f944438893118a2244409845517e63c440d58f131f2e55648198f869e2714dcaae8f029b030fe47cf84e709c23e8c08b81051f3636047cb8ec788e64bf2762cc6707d231726c0c5b50b7211f429b84591ca651bc73943f987f2133c7c943f98c0200f41f2888d1212221c43185b70b6a0f6c9788f8b17e613441fc8faa991305846194bf38b6e16d407d80f91f3e43747c54b0591e64bfc4904919893634023bac02d29cd0bde17b8c8887f30ba41fc8c46820b18d40828ec48c2f16dc2dc8616820b041448c8b0504c63602082c0fb01f23b1c3ba86eb02092e5e131860305da360400394ee9233246478986350016045c7338bf31e563fa45cb85e90bbe07ac0f9879b0d1e0ef42d081c89e2718d400580330c063c4c07f82d904c253741194f2b92322e5c2f586350c063caa789ce6717e62e5c31a86b30c063c4a795c00b1d8e3c02789c5df0bd23ae47f485eb0e7a3b1c48c8f01807254ba763c5b70b6a03d407d84cb0ee93ae63cd868897e72e5c2f68f7d17e616dc2da86d30daa1dd4978810497e718d47628f7d0bfe00e417c874704c252725cbc635172e0bb41778ec70de92e5e31a8ec517e6098430180390466211c4478b9707ca400a5cbceb9020a2e543ba8bf3172e139c3698f7c972f0f541308603007208cc4228909107e2e543ba83d31f2a088407f88f70cb6184c2fd86e1172d3ae65f98f9500b607dc3e382b30646093a07fc6350c3a186c07f86f51d723b1e2758f7c81ff0bb407f4ec580162462082c5b70b72041275cc2ef01fd3ab60208fc2991306b43bc8ae498eb098c1194b3da93e08ca49dc70d0779207e404881e926b00e408f41059f964d7c7c540ff8c3a186c59e8b9501fe2c14082802d0eea03ec63a47758b6e16e47cf935f2055041608286350e79041631a810512761bd2082c61d0c363df43a380ff160a0994016816718ea001c082807281ff187430d85cf0bb21eec2d985b70f8e18d449d80ff007224d46448f7d0ea61d1c299842726da1dd2644cb3d172a186c733902b127603fc01c80fb0b9e17642738775191220fc42388c51046223c261812107ce15b42718f00991300e42e78261046524d659e8b950c36399c815893b01fe00e407d861d0b9e058408f88211046223448e8c891efa139c49a4c898b9e1764a8b4b3d8c3a186c30a81f70f8e0c8c49d80ff167a3e54644802d266e3bb2644c61d0c3624ec07f8b3d1f2a07dc3e383230c2a4cdc49d80ff0c36187459e8fcb01f22c1463ac1670c3618742e785d92a36047c3ba882309ce24745cbd5171ef92cf630e85cf0c2a16dc2dc935f081e399c7c58edf083203e40b38c470ee92c162db85b91dda4d7c76f493b89d6187430d85cf0bb23df43a384e90eea00f49b6493587ca1dd248cc5b70b723caa45bd29b100d229637e803d26d5199e37a800b0cce3d1241dc291047d1dde02694808eb7430c793473d89d61bd60058f0c8d3b1acc3b9868c8ccf430c2778f26890f121c64445bd851606bc05d453d864a4c9229cc6d30df513e600f81448977013449d44879d5a15a4759400b806a002caac848705123d5c08d92fd08aa180c23995591f6e) (q (ReplayFast.packedGroup 6 0x98c12a91b2abdb098c12a91ceab9f0134963c02f258e08caa62c03b256537ce36986f69a93024c14494c4988b35246294c3f987e312c6aa838f1bdd2d2e5a58c449a9337cc1c78d58987f30fc1cd83851a9130fe60f8383187d4e2e0be93eca4e71f7c9394d4f8fbe082c9c54c45abe657b2613cd4f184e0e0c6225273894a4e2a735d2731cd525c64b895ceac4f384cb138e14ac63180c4214abb937215a455d53fd8c124ff2ae6c49f1c8925c64b8834d2b9958be3f086baac5b1c6cb15c79f09ca0c32ac3c3b10f7e1ee4ac356298642057ab13c49f1c19589624f938aac470d3419a896ea77f08446a6c7e3277d310e6a68c4307063092b10c7b90f8a587e3878752ac3b1f8435b961b922a4eea6a7c39b070a353a6a6c39b070a3532421c289108556fe9a895bf265d48a60f281f501e513f639084fca43348a42318459243148a6914845724392d2eaf9820904062d2a704ce09070e0e7c6214e099c120e1464354658412080c5a74e6da8ca39b2ae7d5cf1319054e0f681f5014e054a9d0c20f016215cc9d0561989423832b0bc431229d4dde0bf9376ac2b33247a6561380aa090ab08c141039d583e058856d22754a363e8928cabab16bc39092cea82f5754a0b55fd8fba57f274ac49d1d29583617991a095c308240ff8ae0ac1719a43434c518ace3142b04c2110b8d2bfe485877a95ab2b5457f8b0f068e2b5a57fc33f06822b6a56ac21b15fe0d3456a56079f0a2c42b02c13326654b160f185cc80e74b140395603881601a2b00c1cd09ca071aaf4ca952bd22a3aaffd425045d25c6ae6833512e157f63e88e3eab9f2a0c1998a4e9793573c5e455fb98a637cc1c98e3eabf315a470e5509aa121582afbc0d3092157d601792c7045957ce108820504162d02af8c629081d57be62c85691c7149d6af7927504360d344b655ef945e2a0c1a38974abdb2eec0ff8c52abd70d341a08b889c433884af58e290936387aaf5c49f094a386aaf4c4991515579e2bb856f1cfd503ea078af109322bba06fc00d001e037a167c10f06c60b3aaf2c3b90605578e2168521082d571e0a995c7004d578616288cb03da0c8aaefc4b728f5577637584f4a8ff1c6ca3f53d99c264f6470555db94fa29bc24c8a72abb3165ca45459d8b3a522aaebd4192bab4a449c74dbd8ae2159c6de55d38ad205fc5d355d191aa2202ae7c49f1789569e2c595a6ab9b25d419d8a40ab9727d44f985fa87030e0464955c98c42194aae3c12702f1571610784a10b8d570e19f821aab0f1c6cac34c1b9836305c1c28d2a98370e5c1c08c1aab830c8c190815b25c556fe0c78280ab7b0c9c0f6837cab77131c21f8558ab7319a434455b7830e0eac1628378ab6b16840e755b38442089419055b18c421942ad7c6210c9d56b6334868a8d531ab435455ab8b364e72ad4c3a51839569e2639310ab4b064c1dc46eb844a0f6c37585faab4725944b385fa940f281450385faab430b241914fd78faa3f5aacfc18903913f5e2b885be8b8308142e088eb016a20ac7eb559d813a0a02a1fd3f7287e50c2acdc86f10694f6624c8e0c8de71bcc9ec5599869a32ba9ecc7d1217b15c410590bc8b2316449ec559786c209faacac7db0b8d564e0588c1eab230574193540f8b76129ca0753c583fe1f442ba90bda78a42f2972c5730162455a74dd2e51d35563e2b98cfaab1b1f6c68d558ba2b21d1c8ad558980ba1242ac3c5a30f3d4e9e16288ca9d6307b41934e9b840a0e3c9d34e8d9d363ac424c8e8cab0b1f7c2e355838fbe16faac0c5830abd51fe1d8879e80df51fc0375545809e5514a88557f898a14caabec02f0586013c963557b82ba0c9241ec61f107955960879564aaf316849ed5577893e327a421c03529ca210c118483182fe20c49bd5575893233ea1ddc3bb0abd06ee1b08308837306e40e981baaae72cd403386b125e109f613e83deaae32f0c705834d1c9d55be1b083b8aadb14cc2668510aad70d3c5de4cc796d233841998cc69c7701642884e2b96ba04646024e219c4238ec24c8e2aaad3064c1be4b3580ce4b8a425c61d07e6212c31e4b2d965a2cd424c8b248777064c0c483baaacf01942858414aacb0d8c16a5563900e01c2ab0c00f002e0222aafc72302924b3aaaec05b00b20c9aaa5d54b1a8a0ca46ae5553868e323a10fc21f03f954be007952eaa9f0d9c141554b865e0d0469d554982060512aa2d32900e1550e08684caaa7f04ec18652ef80624bbaa99c42300ba554a977c07125de0f8aa98c08f0171354e4479446871b0e341cc83811aa50e366a3838d1abd54be00b8084aa4700c402683f3116f22dc038551b842a071aa8cc05d0825545e68e839d19c1541e36a80f90581540e0a783e6a9df33941d38c028013048400480baa9d703e47cd54e7994a2fe41cf8c949ff71f5c7fd4f178db23c5a433c2f110cd4dde10593768597089416554df8bfe545a784cffd1e1116f604985bc84b30964a8c54dd85ce54ca7ccc0391f31535630094ea8273128c09c493da93624f297cc62125f141fe087907e930708144c14fd78ad23f5a63ac60318e92fce01c8bf29d73184475c4923806e248a1fec3c507f9533e019953e969b00dc5a65431819650c29fbc18127ed50062d09400a97718241ef50658e6e4192a4ec39b27850b0e01782c29e8300f47a054758726) (ReplayFast.packedGroup 6 0x3ec25f48e18b6216b42d5861307ea3d3c23b847320de412c0d580950af610dc44988e0808f011cac256c58b6216acb624047ad8e011c78285b10b5652ec44488bb2d875b0c2574047808e5b1e2328f4e808f00fc2d885ab2976221c44487f5117612bc0708175010616c42d7804700ba100481a56c5a976222c25756b38b6216acb5956c381ce3d3aac2c4e920451b6636c82bea89f00ac0384503ab0a513c28156078fbe17129bac6a526ea508a7c2d6071f0a392c2508e44ad830f1c39687ceaa570294a9556bb80ce5aea322c64b0c8a17eab5fc7ef0d4a17340f38494a2e70be41739172ab2702ccac9512d85ce44b2b5ecb8900da2c02b5dc63108255ae62f485e10ca952b630394ac8dcf1b9c37187cead6f0be47c356b58c260fd2b59d4bb111612b2948d29106bd222e45e888aad631b7436d87cead5f08041d380af036d56ee3b395baad5b1d941be56ab841a5aa61ce928ead4f04b409f80d8ad4b08341c1928ea713032c9c456a38c16193ab50c7290e4e17eab4fc3f728a15a763f593630e4e1c043a9569b87ee140ab4cc69909461aeab4ac1f509295a463ef820f0956171a03bc68301a63e9c7f4805d00ee1a94428867925064c9cb47c2152a361e740e4567f804211425d0c21501e501de7d380d3042a2e8203ac077000201d22bed67f0af935a66aa834b1ad159be31687ceac674db4327540b826204941e480d903fa0614a05562584420a92b10d31f054901860308410abfb0834947525fa4be49bc29b926cabf717cc2f286889b7357ec6d1839d1b7157ee1ca83a31c31569e34c8914ab4304d40e549f393e627d401355278bbe17a4344549589465252695cd2b2a4e34daac7c05d010d20c610083a7015e20c2a1dc66b0d1150be386875290bb192c322876083ab0e0c13487e10d36217414a81d503b250ea42ec85d10b621bc43c835f03a64eea45ad429285e22d4430473d8e7a046a7c8c609024703eca5a411d8246000c08e4eb39f2208b2753c1d909092e8e1a483311745382670495fa9c7f38fc2b78e3499073a9c759856f1905561e10c81330306071a572c60715c909660168258ab031f6cafe4ae1840e2b82abdc7632b0155ce39895a098eb00bc63a54418ece569a2c8c7630b21501e39b957a966b18c459a4cb9875e32e29cdc3c9288139b66eb94069c77017471d4deb8e360c326edc6b10d4a0aaa315d66f0c560ce41a58dda8c5737ac1988e168547563cb2196212c4a1ee43e280f10d860aac9cd82a32c661ac49f3862b2cde5a5c736834b2c4d18ae130966e85471efc3e587b90f8a5584b4689270a665784abd815d2b0e18acab993e3054614442628194ac871b04b21564f8f3a1e64186562bac9e58acb488e22ac570d2c1a78bb2ac531f6c2e1558f8d865894b14871b2b1d58a62159620ab1f563c31092deab1f148cac755dd806a095c6a4558fac560aac35796332c4a03c407784270cd201ec040879d0a2a563c342968f2c525774184568f81025a52ac7d625010258cc15586b107622d2c1bf86932b1e0984b47969784a6473ab47ce212d1e5874746558f9232563ab14c7cd0f961f1417d81032c515a563e29693864a249ab15c7bf0f7258aab48c34917b15a3e710834b12315a36008801901115a2e6778ced094a339ab44c01300360222978c05d25e15a1e89e828923d15a1698f8478ad07016cb2556818af259fe471888aacfb11748a7567b894a2012b3cc28923c959de3048fa5807a3e9264dcc9b194159961468287221e095c891511b850e0a3488d5575a372095c90f4919aaea59942528918960b0a24582567586962fc2b12c6c32c49560e10e92f2900b1f7c4029582a15742ac131825523a959ce315824a9bc3378419b8bba9bc7378c19b8bbcace31f7c9c6d38d0d7559be66a8cf1066a32fab36ccd519e20d345ae566ba682345ab34c603009e4b1a660cb5f19ae0ccc6605667992a2d4cabbc34d194522de01588b6aaeb340caba8d14993755dc64d566599f2127c67a4c4599d233b424f8cee9887310c6225663982259861cd8ca0ac4b589410e82ab01a203cab2fccdf181e0e6c64f565d843203cab2dccd5192e0e6c6024915922a4eeab29c2112ca5596666f8203181d594e1028c02ac4b594cb1996432c421a4c15586b1215a58925e4cbc917955736ae68e4c922b2454b1754a9813652a2b2bcc271ab5443e1468287221d3c5e1ab8f16a0f70a1c83d5361a6c254b2ac7c37f0762595c5a596592c6e563c68a565998464ffc66f50aba156095c87d56579672303c6088c090416127c611565584aa445ab29c7c52c6648a419282ab01a203cc10c96518a52249a850d65105124282b28d07904ae421a623c0fb0c0a311ab27cb5f19fa0d3466b564d86960ce469d50ad84be098412990acac9718ac97156498c560a8497155cf84ae4f92a91c25d2a4542ee12a95cea14342ec12b90a0ac8f1b4c37e5645ac8a433c12b90a2ac8b095413191be913b227421c4e0199d212646764dfd870637f46fd84991c01590e31096418c16194ab1fcf4d0a6558f66738cef093633a2b1dce4f0696382a9c5c385271539ae7358e4aac73327c9a08c94ac6f34549a08ce0abdb382c1a48bc2a14f097c8535453abda514a853c253214d58966788cd519de33a467687dd04225892b1ac4991cad58ce15082aaabe7))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc04d42e39e8605c477d409b8136011a0b8c5b10b560b8a04dc5ad0b5613a4267809b11923e0479d905f207e3dcc7ea81ab114623942bd409b8b6216b42d785ab114205c479784370136023c78a9423018a124c9e38e930a263a3a0b8c8e3114216b42d58fd5208656147b54043808605c2460c66b0cda156221ac66d0bf50fb645e8896808702a402383ed086a010c02084e1099e3ddc77d905f1e0a3fba21ac3f508321384267902d1dae417a1f6c047015216bc2d583ed07ea106429184cf0a2a39f42338f3b1f02231c44a88e11e510fb602384351f020fb423384cf1e750fb62d58e4707da144c72544358082010c05480470b6216ac46388951176238446088cd086a3c2a460c8c108323baa466c8cf10923fba21ac46705c7039c257417185c605c207ec03701fa3f52171c0470bfe02a421a846508c6115c17144b5899a40fa171c5a91e5e3adc7a1866d0d161a3c3f387730f3a1e2c78f88e7096a0b8c371c6c30f9d0b8e36786e30dca3cec78c82e31f021bf4466891c91cf1f9c75b85a90d461f3c316873311ce125404f858908a1239e2d885af0b56112c2c18e90896b0f6499885fb1e2a008411294051e323cec01e82871e2d10d605480470b6216bc2d58d6d096a39ec25784ad01c21acc34595ad0cb619b44738435015e4c5c633936918d1239e2d685ab276a164473f44358bfe16c42d68f2f086a224c4734e7b8bfe408a26cc4211f1112d602385ff0b6216ac34686b309b105c679281711186212473d41719cf605c40548e7b1f6a3f8c1468d6d08b6401c33684b50d153ed67f58fb501360a248038d6d0cda119c347879d202d3fae2d885ab1fd539ee73d80469fd754e4aa086b3202e119c2564e7b8bfe39ea04dc5b10b5a026c332843c9deb1a2c34786a50fce1d8c3e7872f2a693b5e47088990ff63e026b2c2f129bd23061fa94cd1dae02ac46040a98c2602a2460c4cf1de912f602e841d01111206020841d2b1d02a602380a9097a3fac305901d1e4a116c80388c11fc6120441f87f511c240046b290130c1640747f184811e0b3c1441f4d658a8a14147f348c18c16407479284550bfa1e743468e7b096b1acc2d885ad0b5620fc42387f51182238425a900101ce02cc77384212b26359c9b28d649fd712f405480471e4a3fac7f1860b203a3b0c2ef85b10b5a16a42d58481107e211c3fa8893118223847ea84af2002401c07384751dce10847228e4b1c92559c24585cb250d35b62d785ab1ada358428d8d6e9fd7182c80e85fd1e4a1e742d885ab1cf620fc4238893118212b43598fd50d1a11d48034e7b806a1a76130950c897b02a425e860b203912f60549017008e12f42338f24897b405c2d885ad0b5e16ac34e90130da612f446388c9112a22ec47188e1095e15ec8008f2501ce06ac7c68ee68d3b405c7f5869d1ff2238480085051cf63f9a7fccf250b5a16ac44c88e50af63d960d584d31ec91a762d885ad0b56391c282900111c2226444b88e5117a15e434e84ac9fd7401c79284791faa391c44f8505112a238480040a981523faa73dc43f1cf53fae7f5846508c63d0a7f3c5ad0b5e16ac7f34fef85f231d27f5d6c520ce5aca7f3ce5d0a463a7273dc5b10b5e16ac72885231d21391e2d785ab1c8e148c73e44d9a04612b2054c0a9008e13642fe803d20de23ce2668f3a89b317f401e906f08ca0f9cb6296b3110e224435987f51126212447084811faa39ec81f8feb0f3a1a342c385ad0b5613647b588f3015e164c2d08c7a9cf711d495e85b10b5a16bc7f78fe70a8a392473984071cf53f562d885ad2d9902a602380a90c1617f477f8fd520d6118c81a80e71e913f562fe803120de13348314fc18b6216b42a2904708ae0f8c4438893086e02547a440a98152011a473c88707bd077e14882ac8153412cb6296b30c1652ec443889110922094449806b01523dec2fe803d20de134c83140a98f6216c42d681d703be1e9447986b7122620640748939051202a414688e71f8210dc7fc8fd506c24c7c823504b88ca412a837c3e527063e02825c60b1e9140d62d885ab095e408e44583de9f1b4ebc7b24f818da616b42d784bc9e9f016c8714f058da616b42d788c50979151e10e8084808f011c2a396c72045151e02384e11e9e119c83744d58c26109ca6643ff8a4633e2023c3ff2046011c7c08547117e13547a745478a8e3c142d885ab2d8523862d885af1f19151e1ff90230082011c7c0842711c10ffe2a380471f0200ec2d885af0b56412c1f385cf0c0241cc20f842b206a3c141ff8f4f112e039c45e84aea09716c42d5904aa0cf1acc07082b08a8f16ac2d880471f0200ec2a385fd07ce412e44488bb095e03849c084ac9dab09845f94547808e3e0401d85ad0b56151c83783e1111a23942bd81ab1e9d151e0238f812d92419c2d885ab2d96221c4448893117612b43598ed50b5a16a42d785ab209639247258e470a8e160c2e485072c161f3a825c5b10b5a11d48258f4f2d9b025421b56cb808e3e04b64906700763b542d885ad0b5e16ac1f385d10b9e180483996cb08ea412c7a78435113e225445d83ff095e40d407386250a0a3b7478256cb8b5a16a42d785ab1c92392c72385470b92147428392b72c655b2601d83e1270612fa26ac5ad0b561fec47284bf20ce13548379585835615ea25fc5ad0b5e) (ReplayFast.packedGroup 6 0x24cc441928e91731a9442886110f3211d4a9441f983f207d42d487cf11720f5c2068407000216ac54986110a9922e62888551091d225e57984a91a29193e428864f0d4a582a378c6ad081a125221ac3d90c2210d2327c6110001172e3f794d0831b063401344b583de122c2b043edacfe17ea10fc66d08a102a60fa8510808f15642ad87bf1a69010e0c993f28003087c00085b10b5e16ac02383ed00863a4474c84c50b1254f2021c21f0b5e16ac02185cb1179010e28c85170152000410f851507da011c2d5957f0086214424781ef07ae156c32785891591010e1f6821f2afe011c0008043015216a42d587b90f7e1f3435285592c6613842c3858911723a2a1f6c21f07d9011e10f85ad0b56011c28a8e65043e011c28a85b10b5639540548001043e011c28a85ab096a123c1eb8a930c9d12d60548001008e1dcc3df86a5098a15642c3960a808f087c00080430152011c2d885ad0b5e16ac5598e9d1d222ac445e85291d461bc444b87bf0d52131c25a856103de124244bc5af0b56087c45e8ab10b623a442d68e9d1566000402180a9008e214424781ef0832102425a8897098e157c33585fa917b16bc2d58e5f043f148c10f47678fd21d9a45cd04708ae407244bc043008e107c21084b5203a3f0477f421f8a26225c2bf821e912f144c2d685af1cba000444b8dab2065225e28985b10b5e39423b3c583258a55ea327c48f10a2141420681ef0ac215363b3876b0bf51516352885080031534289864f00863d242d885ab0a8a0004021864f20d6119c73a85ad1cfe111c54e8ed10a9a0f6405485a91de9193e2a685450b56193c28a8e4a8c9f15342a280a90c9e118c23388969143181c3bc82f52c8d225e1ec85a91e4a3adc44b464f8a9a151400083d9015216a4766864f112f10941fa800f002619b4a968ef508a1193e000901708ca3d0a2a6c5ab0b5e153472f85ab0b5e15342e5c52b0a522f9c75185af0b560d34719454d8b5e148c70785250a4e39841a68bc68a8b11c421f85af0a8a16c42d58e910a4616c42d7854508e210fc72845458a2a11c428985ab087e16c472a44719fce144c1f644018c0a2d321f6cfe70a2a151a0b8c0d3092900062d685af0b5605c400083ed0b263a721f6c5b10b5e16ac2c0843f1d2100060b88043008e16bc2d583ed08e2151400084010c9a15fc2958ea31a0e0d3c5f3440187da011c02184710a8a4b6c000c4b50b6216bc81890630a9a109c80e860520de3e0400084008a9b418c25a90310b6216bc77f804f1f021006a138400896b1064210841f1dfe4074831803109671814837447182e23f9a1f6c1710b5e16ac1f6857f1cbd0fb60b8821f8b5a16bc72e4171808602a42d685a90b5619b40b8821f096a0fb42258451001e027c28a83f5203a3b0c23884950966172c73244718b5a16a42d587b90f7e1a94b19851d1cc90fb610f80430b6216bc2d5845508e24074792854d083e10ac8008ee701ce013c25783ed080115360b885ad0b56144c73244b5843e05c43368043015207bc051845108a611c480e84b50a9a1a9424a840d0af3145c32a454d8a8e1474ad7864f0c4a12522a3c5ad0b56399225acf250b5a16ac28d842b1dce031c25a44898f8a1224288421f899a139410f44b581ce2cca259c50b091607f210fc04702e211d42d685ab043e3cec23285131cfd087e3028f810ff6223410f82e388ca00dc1f3421f8c0a225c78541718a2605c402380a90cda151c2c3854d07b216c42d485ab09ca146428b858b0a2a16241718f81118e22ec25a86b3114222e475d88bd153a12cc2bc821e917b119478548b98a8e011c1718605112d228602382e309ca010c2a386051ef6225e01d906e896b02a434342e38a2a162c28b851902e215342a585450cda0f6402180a920c6225c171864f2b5e189425a42e387b2225c76485a905c6087e070821e912f16ac5498578843f1a9410f84b485c73b2436382e282e302a4021866d0a8e161c2a583d90b52113c0b8802108ca3d2475b8579256e162434345478b0e16c42d585130a2a39542c4866d01521a1c05483d90cda010c2a6851309c2407428a85ab152615e4761858b0a2e14642d486a50a8e12d4070821f8a16122c10f45798c461cbc2fd45478a96144c2708ec30086407428a85170a3219b41ec80a90d4a0b8c3db9385096b5a54ab642e38d4a16a42d5936d0f9e1cbc28485fb1f4e25620b8c5b10b56144c73a409b85322cd2021c043013605c423c8455008e0b8c79290071faa228c3fd8f81099a404a171c043013605c423c8455008e17fc1ef8887118a3e0447980fd096905c60218455008e17fc05485b10b5a16ac336847502e20f7c443888d11121fd447288bb11c212b435982e30af240b2171c0470bfe11541ef8887118a3e0444488bb08ea225c76682e30a8e417a44bc4550b6216ac02385ff07be222445d84ad0d662234472866d015216b42bcc8a10af105c60238043013611d43368455015216b42d58f25202e225c80088e71dce05c445c88bf118a23947c0857b1eca404a44bc5b10b5a16ac4708899112e239445e88cc91cf11d480b8ec308aa16b42d5854720263e0446488e30af606ac7c6454780ba10842d685a90b5e16ac28284d9255617ac21f848b1d3a132c08685270022151a466c4ad0af21acc450c7730d11026e021845508ee)) (q (ReplayFast.packedGroup 6 0x13b47fe8035200a03ec1e4822d107e1fcc11d8c8c8b97172c27683c5079216a469282391925172e1e283c71a7216a6a60951289e708241068ad889b7024c3f9441b8b6e16e420d821687f711f467442c189b63bf41fd86df08563d1401a82c107f61b7c2e5901909b63bf42dc9533205e182480c8f450b6a16e482a84650b520f94448830109e6204ca9845cb8b72136c77e82c107f61b7ca99902f08523b1c82a85a9a08a16e423e8d6289e716cc2dc80e10d92524a1fdc4f320320fec76390448a8f12ac68043fb89e640641fd860709ce41c21fdcf4509b63bf42799019165240bc2a384e707f641c22a3c4e91ef10fee2e582c1006a08c44228909108e208c41f88c510a602541e78ecb0b6616a42dc854705f21ff478094b502421bf4a56805300a23fd40ff8199100220d4474886f251a0ceca6e8fd328ea2e5498a90611f7e13041b083fb1c0d13ce7a28035058218241188847111e248c82284f307cd136e7a284db20e21fe4822889d1d8e406244ed5591f7e024c303803505822274279883394720f8a3fcc4db20e2181c7a28035058216dc2dc80950ff21b7c12a8fa326be189c81788332032117c466483380d63d140fd81eb0b72183c44e880f20aa03cc22d847d1065203e36486528ff31fe401a82c10462211c405889d00e1136e26d87f98b6e16e4026804f1af9136e7a284db09e6411422d905489e7115497e44db9e8a1fe482295591f7e024c473901909b641841e984f28ff33d141e8809511ce4064279c7f90a8e13ca3fcc03505821fe440788c691cf00d41608609119b0f8c4488813118f02e444ec0e720a90b06160873d1e8a0b04144828d1f7e3fd4337879b0de113ce2798f7885830b047df82891e891c0e22b889d2975193e22b9676858341c42e586072ab24114381864f0a8e00e417c8f45012a19bc46390191246221c448888d10c6212448482c104661bf449687731f461bc412b811a918f19bc17c80390a8e172c30381f70f8e231c41f823304a63e8c49682992a6e0d8400b83230491231eaac904507a2218c3f982c1125a3e8c02a804d1e950b061aa836105823f4a327cf790cde193c08d860b0d921a2caac84e908f122fe09a8088917b181c59e96468f63013412a92ee8c9f18d432747039fea0a347a246f18c161b24344454781f603e42a346df84c2046a327c00b1e89172e36a86d30a8f3f4c5ca9060896b1294b03448d8c265342244c60304c60b0ca128fa088e32cd406e96ba874b15d410292f683b70f2435787ce8003076c00085b10b5e144c2918e50842f189420741f98b0602320c6c1910319076e2d580010b6239542d580010b6216bc28a8e9081531e6c3474047917a1df2000c001008e1d340fc847101521ee43da87b70b56134427181db28f6157498883d9088e07b40f786110f22085c28c86f10bf608841128ac514f60c9cb1142178b5607e470485af18f21ec475241f988e2371c02387e90fde00042bf88e71b5502a602380010dc207e405487ed0a261edc2d685af1d3e16bc2d68e31117e0cd49f88dec815316ac0fc85ad008e1edc3dc80010dbe16bc74e80a9080e151a0fcc0010dbe011c3dc87b503b610fc463947b2622178c00087070b96000438387090b5e16ac0fc8ea51cfa31e46e48577074a0edc7f941f980021c0c38387090b56146427381f9076e38247f184631fe507e65ea8dbf068e3a220edc48f096a2142054c0a90929011e4638217008e16b42d58e650a2a076a023c1db03f2131402341f983b6085c24481ef091a37640fc4489887e111c0ed80010de2122436e87630c9e1e962f3868e8c9f10d4000448983b616a4262855d03da07c424487cf0a1212520edc217000216b42d785ab1d3a2acc55881db0c9e3a9438387630e2e1aa46cf84470bf623342d585af042e00043278ea50b5a3a740ed87118ec607bc268855c8c9f076c10b85ab0b5e2ac455985ad1d3a00043888ea10f4a193cadd843f0c221aa469a88b88c9f085c2d785ab0e223a843b98e7d09522cc4069864f042e16ac2d787110ee616b474e800111cf111c3d5c6110d0d1e962d685ab0b5e3a7435687a5087e39f42548e5f166210240b847a58b5a16ac2d78e9d0f560002388c77303b6085c2d585af15622acc2d68e9d000218443888c792882062445c88e70f4a17a400086110d1d239e35285ab0b5e079c466c4950812397a45cc54d0bf6111c2af47a5a80239b2388c1db042e16ac2d787110f4a1ec6a6d85af0b5616b474e80011fe615dc73e843f0f57134402347a58b5616bc00082170b5a3a743b986a5032e1ec430881db15622acc9e393c9088e2e142fd41db842e16ac2d785ad1d3a16242c58ea518f2076c388c3a71af1076e00082170b5616bc2d68e9d0b12162c3888c790b0e39f475285630dde1eac0ed87a50efe24c4417948d1662034c45c47b18b5e16ac63c8ea50b5a3a742d487090db65ac46e492d3074a0edc75f4711842e16bc2d585ad1d3a161c73e85891d4a00042b186ef0f561e9475084a90ef62cc449780d3121e193c68387b120921c44a6847b18f621e9431b86b6842f085c463c4e30001085e2898fe7273a371c46382171c8d231e2d785231629085e2e681e3042e231c058800103ae1e942d7852309a20234a3d8e63187237fa463c5af0a46317a45fc5ad0b5e38c41a68be4917b) (q (ReplayFast.packedGroup 6 0x170c47488f111fa525c76b439381da28441eb83d90d261a7c2478a7282a33bfc2928a7d0faa0e4c53c851714ea03b450883c32ba6052c0a8897514821cb49ae93e69dff03b450883d707b2030406589bf129d0e4e28b8a750a4a29f42ba87d5072603b450883c307ae0f641ed80430b0e29542ac8dd702fa1efc0f7849714e6032c296928912e90e4e773877305fe0f5c1ec8ec714fa08143ea8a6f0aee03b450883d907b629ccaed85c511d223ac458890b286229e4021839314a93bf61eb83d91d8d26feafb8a7281db3bf4afd82a701d9237623788dd137d3bf60768f0b1dfa29e43bd858d1e093bf677e89a51dfe29f42b482051d9629cc0768a6b1e0a3c2e1538a809e0b17942f994fa94d71a0c5358a809dff4e640764efd81da0a9cafd80ed054e17942f983d507b21a2c2d284789df7162c7614ecd87b20f6c52b804315212fd61319654968f0f5c1ed81490296292c55fcf4d156529ae34c87df093e4e32517c2e5242923765658569157d22b683d907c905b44b48b0477b87b20f6ca9e45618d32308a237c46f0ade15d455c446f936e159c4d940ed9d9629cc2b080ed14aa29bc1ed83d9008629e4218894f093a29ac8a740ed8ef629f44a78ecb14e61584537849d01da1d9c54340ed88de1dec53e894f1d9629cc2b08a6f093a03b49be89a5016215dc8ab446f8ef629f44a7856114de1654543846f0402165c4d2446f8ac63b2c539849d018611bc4d280b1105a28ba237c5631d9629cc24e858514f210c49fb88dd115a11ba517c0b117e922a61eb83db0e461c845208f4d14e91dee4548a79145e1dec3ea8589150d1dee4a78ecb14e61584537849d145e158c1078b470ef617125a3c94f0ac229ac53748a9945e158c4a7820f1d9629cc2b08a6f093a030c21888a908df11bc535c0b313e122a645488ad116223bc5a38484945f3b2c5398561129e29bc24e83d928e229e476192e51349158607689cd14fa29ac4a78ecb14e612842b0477b91de205c9e94561841e0f541ed868313e22a1c3ea8ecd11d6242c2b089a51d8629e42b3875726f61dec1d186ef145e3bd60a084f48ac315d42b04ecda83a51cc7664a6b9d9629cc4a780ed139a29f425085630d0627c454385610b4226922b0c20f0faa1714475882b07b20f6c1d396af106249fc0bd8a790eaa15824e6c59307aa0f6423c476794de253c1ec93b50ece269453c80b12c2d16162c28ec287270e4c9c740ed929e03b44e6852b14d503b65408ecb14e6128c06180ed1dd729f4773c52314d503b610780ed102e23bcb484ecb8d623b2a76bca550eae3b460218a789d9b29e476189a49d970f5c1ec80dd092d27364a7897500da2732764c3d707b21a9424b4ec78d4a123a761c1891bad3afe9e993fb28513aee98195fa9d6f0b1415c41bb83760c32752c2132b3d3a8e1a7834b17813a860e781949d3f0bac9194e9d8c221a2a748c011001e06fc0ca4e8f8f261e2c3e74e7d88ea214273dc393282d222e44584b09cc70c94730c62d0e6e3b7272fc49f19d139761c3938e997b1f94a17432d867e0cb465e46698cd219ac3e74e47868e32ba719c60929c538c666e8ccd27ee3362707d2191c1348bc90d84692271381e2f094ec9bff0bb46b64ded8e021c2c2fd4dd9867e338a05cc0950171372624e8e289b8f12746804dab81a603342274d7d8c021874a81419b833603dc0904d7988ea53426b6c60929d134ee06985449a7310c405a846e9a6b08142b485c49a4f0ce46c74d25841e5652691d3090239348639b95908edb1db41be4c8dab262bea325c64b2d4119de0528677050131e6a80884698d31fd4a5c4c5fabbe140261cc72d27cd30661c293c297eb05f41c981b697df585495d4be796aa02045744be584c655f25efc5eb0bc619525eec47726d52f662db943297af50ac16b4bc7894624525b8c0b527d92d3636980fb297d2cf614f92e28a1f143c20b4b3386c60b5a598c6072a8d2ca63048b4c962b03ec78082f30ba6554256ccad917de2f5424d8bdc95b32f5c5ef4ac983da0de2562c7d702fe15bc9f64ab18186525254ec565086228e2536c731064928e62e2944b0a85279e1c293c302fa50e24bdc4a7274125e6a9392de92b31f4c9c749338fbe5a442559300925f29bc5368026924725ec4bc8026923b2474ae18bd8923b0d04479c34d17151b6608086d891cf180c11748cd82025372463c46508be40e23d2c5f50f4922761808478906b45cc90482e523191ff61a5956a8ff32fd41a48e408dbf10c47fd465186922fda2e5c5e90bc219422d4c5ef0bce194217fc5f30bca1a1a163c2232c490ae63968322856b0b1c18f426fa886071a11dc3c70b9616a41378f23200a00d415a8f6304763f1ca5e82f90dbe34a211dc4ed078e0b9417f823b1a510ad67918035200a16a413785cb09da0f141e393251f8e0bfc11d82db1a5108ee15c82b5047208ec4f38eb285ff0f1c1e48d21056a348a137c3c70ff209bc7e3831109d909be16c85cb09da0f141e383c902263ff4808803507a61ff47b182fb29ee0bfc7f086cf0be24084129827f0c0e08b47d9883f108a242441a889d04de349a44ec387066a1bda41ac2d9078e34ec1c2838718321bdc099950516e11ff61e382d90dbe1fe664884ed07921fe236fc4ed07921b7c3fcc25705561b2480d46df878e0f14089901107a6) (ReplayFast.packedGroup 6 0x4e8c4cd43a58bee17940ec871d07aa0f6c1d2856311ba04d427a43a5a6822b1c1a08a3483b3076429383a489731f54b5592d92b890e960ec83a5092f14ac54d43a5892e12e41d245858a562a6225cc4b90422054225ccefb03b21f54012801d004600542958a910ace170c475890b13e63bac9bd43a583b20e9429589a6874b3b440ec813b092e14ac25c8585074a2a422c2c3d507b613d42f285f30b0e1a3a25cc575040a1bbc97b87590eae3b3224bc1d908df14ac54a41d992ea076424b846f115226da24bc49708de12e4afd451192be2ab406087668973148c25c89530a4657644d344b98a4625dc0708efd003a00540428a8f07b2269c2cb858502824c0c5488a8b086215ac8cb816721d111be0ec846f1596125e4e68a87154911be0ec8a8708de26245638a9f092e256c6c38a2111662aa4065869f0971125e24b84b915022b0c77e8aa90d3e361c51044b98fa207fc5a38a8307ae0f641ed84b91572161c6eb855902f607b43de87550a22575455944b98fa207fc5a38a8307ae0f6c2d6875702fe0784aaf88fd14961c8455f44978186030453e446f8bca17cc1ea83d90d1e164c23c41d988de07642ba87d5040a170c47a888327be05421d2c5750faa081499d41d988de1f541d28025003a008c1ea801507b6125c4b0814109ea158c2d0858b124626143ab84b912fe126421885bf11d222c446c9431274a25ac0ec93d713161ebc15389408f5f1f542df88eb11564a5c4b344b9931a16ac2fb85e50be617b41eb83d91d9625ac1e189770a2a22cc4c089410e42083c2e1899511d1125e23783a507aa0f6c77f89bb028213d42b185a10b162a8c55e8497156a145454c449784161f542e188e911621d5c0a584970f5a1ebc3928a4f09722ab424c8a9d08623a9a25cc20b0b563b2c4598a2512be0304400818114ce0eac1628306892f1f542e188ed11a61d5c47485ab07ae0f6428084b9092e2ab47658a250786265669a88f8892f0b6424c843107aa0f6492e9195298a48ea1d2c3a508df2b3c4c7834f13c10e9637789ff09c611bc24b80ed133226541ec83db073e15d41d2834d0eaa1d5c2ac898493330f641ed89bb073e15d41d287550eae156455e449793fe138c23786ef0b760f641ed84970ab223740a8935b11d6242c4cc89bb157a0e7c539499993320d344b04999873e29cc1a68984892f16ec24b8dd711ba1bbc3aa83a51da2265224bc7bf0eaa1ef43ea85ab07ae0f641ed817b03da07bc2888497134215d44b089bb133226bc4d6820b0786052c3908a6a93431d5437783a502a20e7c4b0834d137511be37789b30faa16ec2d583d707b20f6c2ba846f12c226ec0218dd70ab2082c4d0817b03da07bc3de87550f7e0f0424b8511135a26bc0a5872114d626646c3c34d01d929ae34f8d8693671f541ec83db13660e9c764896100863b9a4d9c3d907b60e943aa87570ab22af44d993c5130927fe37785e50be629ac76189ff0ace2af477f898493ff27fc76b935b02a13b5e76187d511d6242c76b8151073a0d345398abc9daf3b0c4c287571dd61dfa4ffcec30faa17dc2f285f30bda568c76b89fe9dff0d340a84eeb873a05421d2c3a525ee082c4b04ee793663b5e10587570b862bfe57f88ea9da30e7c0a84ec9874e0e444d04ebf81da25aa5e3c699178d3aee1eb83d9093e57dc5474ac5873e2b1269ac693091d2b260698496950f17cc22a85e50d1d2a0e1df83c301da2882540c6990d3629f65548ecb144129e63ef849f0d3223f44788d3494eb167c49145978b2e269a539c7570fae1dfa13ac0950512199413a4a6f8f3a1bc2535c5a10d1d29560f987ce948300f4304845d1e722f8a508c72d064127c60c38374934b025ca6549758bca17cc347494f8f321a3a497c7d52ba5236e1628321063e1ef456448b585de35b23bdc60904611d9e7658a248b1b187cb0942ff8aca50fa0a8cee714fa0bfc0a88a87004a00740118015116629cc3b3892f0ef616344d2820514d516362c6802307aa169444e477b82a22a1c00e8015004a008c17f88b30ece24bc2c683d50ac622722c6c58d0ef522ce1eb83d92bed1d9e0a88a870ece29e4402c5890ef51d9e77384552bb629cc53e8151150e03b45088565086250c4a1f88b31162295446d88e90ece2694a0d826711691d9e48d87a11a690bfe07682af02a22a1c00e8015004a008c17f8683125d0bfe17f876714fa253c4ba820f01da28441ec83db13e202cca0f8ebf102a09a44588a5528623b423b3c76702a21654543476788aa253c0a88a870ef629e477e880514e629f424e8766937f083c07549758956128454082ff9dfa29ca0a8c2ff02a22694454c3d507b20e4e2d0847885ff0bfc54088a907263bf4aed4393915229f453782ff150205444d283931d8629e4402c3d91dfa51c4539439394de20144548a7d0ae21f542df88a914fa15c417f8a810faa05444d2839301da284447488eb1162242ca18878114e60dfc76481ef03ce5802402c151134a162c53c42ff915229f417f856312ea26fc0768a110d36201217fc6b30ee60f541ec847905fd26fe1eb83d9093e26fa4bac0ed14221a6c4a7820f095659c2454c151134a1dcc75d8151134a165c0a889a50ee64df417f415182a23baa1c9c3d907b61d6476b41518726054454187d1115203b450883c307b20f6c2d582050aea)))) (q (q (ReplayFast.packedGroup 6 0x12121fcc22504420d2c1988349063e2934297896e86270894110822312ae27e4538820d01660fe41df9437102a205c557886d10fe55ecb568aa714b616b40c0875d2d4a0e0c41c835d0fba0c4c5558a111489245e48b85231519245e24e88dd8a4625423d0c5f50bce23721f6c52315110aee2f385f50d1509b606e86b1058d02fe1558971141e0fb43d08949041a02fc6a68a1e817f278c15d8a170f42252405983ed017e24fc112822104461fbc4b087730f361e7488e912b2226456c2e686c90c0e1b5417381e322b21bf4b56861d122e283413688f692c30aec3d247a1857602fc3d08a1f29161e743d247a187da0aec50b8971141e00842fa94030ae615c42b28997144e287403b844f0b210fb600a82bb142e278c50785f90bce17d42f787a512c2287c3f184a70932252450c8d3b00ee0fb44cb85e5016a1e8215dc2bb055525a634c849f2c5d0aee3418a2712da28742f28a0d0eb202fc1da89750b1e062450787d712e20aec947887b121621f446993db028225a450983e913321bbc3be499989ea145429484b7143651b4511496d92ea289c2f385f512da159c50f93030d1125b65138a0f12e225b24c2c56f211525d64cb8a27017e0ee42f28a1d141e25c42b7896da1160aee5078209042225d44b440bf941e26144cb820312e2278c4b682af12921acc36480af132a0aec3418a2727be220440c80be8577278c4c2899712e225b44a480af055e1b2489e86030442444430e8225224e088c88c89950d6624fc2fa87a52b7e18f450688ff04da4a6c15d88f692db25c44f185e70bea25b434586c9133125b64b08a1f12da289c4c7c683055525b64b88a0f27de21ec48587e3130a265c11282230aea17044b6875506ed26164b889e30bea26144c786f11333270c4cac221131a444412b913c931f0aa49da8a1f05561a0c03b8a17093228624c6c22104460a248d7825723d126164b889e3044659e44c2498b8d3226261088914930b25c489c40e9acf244e205fc221222244f430e86030c7a212c47f80e9253602fc120497193c6283c1c1839d072a283451389711415260e112923705ce47fa4c0c7d30ef925fe112897782760c224bac527143d17960c985e492e3089411183ad26a125b6506899712e225b45134971941a265c1c285992682287a4b6c203070a25ae3ac941092c3148c50947a1942e287c4cb8a0d0ae64e2a3c2c6ab054904c600a8219026251e407947838f0a1e843c1485d802a217495b495f8b46254e1d8961092830054ac349339d1239e424f8e8c924714145a848678076181443348b385320aaa455c7490e9a1f3a454ce6f18c615bc732480596a239849f347d1875e072a3d7c61d0c06095c31f45f78082021a2f9d139245e06ac8c045ed840a080c1008b0c8bcb0894111876f06f917062ba87808b0b06a458a451182ba1cdcab644978c161a1a237c60507c90e9610784ab284105463648752802b054400a83a50a5a25da1fcc0b301d50f6e3f2961e87b31b2485643d78f7e1e7a1eac3ab042a4c820a8c151069227441d2c52900290bfe396832483b31f542e141b38f7a1e7a076c17f0ada0e6c5b8402583a64a42011c49905fd00560a88015004603b45634023804600540d98511155a257c01284ab1dfa2b320d9c0150046257c06181b3158e128401241b3802a03b62918a98804b0efc00a8025131a07644028abd07ae0f6c3f1897124ea3d344548ab526ee26ea011c01501da008c56340eda7320762011c0150bee17942f985ed140e03b400a8025131a082c0a887e32c12008c99f40ed802a07641eb83d92bee2ab424f8499159a1a0c5514025802a1612011c01503b20e541cd821b115226ea00ec49f0ac100560d9852708de0e940d981d9004a0074011801507f2125c4a985c113e603b450a89330d062a5a076cd2511ea220c3ed80ed2d4a4fbc52b839b066a1d944d383d52b6e290a2e0c9531a4a23bc40b820f100a2a441ec8a8b13ea02cca0f8a151d96585c54744978a5606ca1fcc52b12a612842558a8f1dfa2a5a1d2c1d90366149c1eb83d90a560e94afb95e90d062a5475d8a96874b06cc2958527152a06cc0ec852b074a28cc1a0815087ab0d0451943a5900a0f541ed871b115204ec0a884f50ac6167c2958a8b1522269c012801d004600544f9839b0b8106ce0ec8805004a0074011801507ae0f643e888b31dfe25b44c28961092e26242b4895b11d622ac0d982a3074a0fe449187af159225fa3d7c5f70bca17cc2f68d392b450fe60ec83d507b2167c23c43a5804a0074011801507ae0f643d795f7124625fc341849f131506ce402898512c2256c475882b040a15a40bf871b004a007401183d5002a0f6c4a083a503660fe408b84a714ea13d21d2c5f70bca17cc2f683a487f32504402898512c2256c4778817040a17dc2f285f30bda0fe4ad1941f07363afa24bceff092d259e3f4939c92b71f6c4c148ed918a245cb2348dd854e1a2a459c1d924ea22a62d183d507b61c6c77a47d185b249d23d7c4a709322504459897e892f148c4bb43a5815e568a0ecc1d9074a28f45678497068e263a3b3d1d905ce47ea24bc497074b07641d292748b2f0d0c1a7821a874b07641d2815107320e744f443a5874a05421dbc1872c010e960ec85f70bca1c74293802507b20f6c1d280431df60b541db927b146a) (ReplayFast.packedGroup 6 0xa442429119055e1a0c8f281b5015e02d44aa41b5936a26a4253894281d702f414882a901d6158c0da948b0f4106d60dc80eb07b225840da80bd058e0fe4134828f0f410fe64cf857514c10b1e4d1857514f50a3e4b081b901d625bc3d283d9086206d405e87d7017e21e442d886d28524ea452d9419135506e60758563086225840da80bd0bce17d411181b904d21d643d2868926062524a42817b22320d7c378898d10da27644e58879079506e63d280bd07b203ac2b182910bce17d4344930314c2245c0c49485055103ae3d281b5058e0f640dc8a5301d610c44b0828f07db0a2489d428f8b360a3a163c3d90372294c075843112c2179c2fa822323ce1a243d29303051f163c5308a5f0422422a0dcc43112c206d405e85e70bea088c13482c723ce1a243d284770d66115488c91df0de2263430491e90c3a053ca5d40eb87b210c44b081b5017a03ac4d1899f04d200963ac87d71cba0094a0840eb87da0f642188961036a02f40758a5304d205f4a0c887310e221b4417885f12525abc4ac894d14fe0a3c1fc40eb836a02f44b093df10f2216c43d885710da5064075890b110220bc2a1843112c21e0c37783d9036a260c14481b91455150e1f685870f490a3e06993710f4903ae1f683d9086206d405e85e70bea50a452d828f0d121e949d480ea87db06d44b0843107b20fb405e89a31362267c3ab826927d606040ea887310e221b44dc887710be21e42a1942912ae10bc69d89aa87db0f642188961036a02f41f68a7714be1f5caeb43ed87b210c44b081b5017a1d5c0bf83ed14a609a4a0c887310e221b4417887710be24a4b57854312b225342178a7f1a760fe6a148a7087db10c41f6896087b310c44b08225044617941ba83d9030e25b42e08a4707f226724b7c9710aea25ba2e0c96d12c20894111837503c60ddc3da8755030e179421885c12822080c19889908b831f5c2b185cd017e21ec48585c112e326c42b389b48b831e042e0896f8ade2ada4b6c431036a17d43788995139510c64b081b5044a088c1ce83a7086227c44d14961836a08941118a8512c20e0c1cd8a6913e226f24b0c1b5017a17d411189df12c208e452883d914d209a412b86f123d125860da8221044625768d782892221255e3eb95fd27be250a0dcc22503721e0c08b946a92a3133c2ac4949817a0a44154452f844246ec12b86c924610a4e0b8889c836b0a4c0da80bd0522264c15480bd052257641554293836a14bc05e82910bf2179c2fa85ef13de28244e0899313da28043eb838727de21e442d88dd05520a4c9c489f91f4e252420395ca92933fa449fc01b0bde108420a429390b602f4112801b044217bc111823913d6348414982272852095c85889f923d2531c7d34293844a088405e823913d628042d58293292e1c7c190491794d2159c52f477f8426568205fc22504424a3c9f7820913b202fc4c341b58a5e065ca408a09122e08944f789ed14021f5c9ef875902fa15d4440887910f620bc436890b036a1dfca3a4917941214bc0cb9481017a0a4411289ef13da1f5c9ef8759110221e443d882f10da242ca3a88dd0552522c2b193590eff1dfc08b82e90dde0c2c4f248dd817a0a44155452f941208941118375030e14bc4c9487f8a46169a297c52f073e27ba297c22504460dd40c385e50a5d20e610194108a5f27bc4fe899307f315bc1f6c20321150f66112822104460ddc1ba87bd1d610b1e05e8221044609a41c891ae84db09a450242278442088c12a91ae81d7267c057894a817f0cc49a58a48817b02fc11383d9017a03ac43f84a1128903ae13682a713aa127c4ed40bd87b2089c05f80bd128a0a9c06882c71382272c4ed86930f7e084407589c907062452075c5e507da14bc4eb837f132215a4a0140bd817a089c4e540bd817a02fc11383d920ce0d5443f80c301d60fe41078d4c81d70d543f1822104461a9c15289c103de079c1c19403276e50342b180af13a6264434181cd039205041da40bd844e02fc05e837f07da272205ec0bf044e0f6441c887f044a0884111940327de220447880bd0d4e272415285e503de275cb568fe513bd02f605e82250bce17d453185e501d632e4344487f84da275241cc20f04da089441c9403178e296c2f28aa70ad2159c4d58cb9155d20e6136837f07da296c4f6828d02710f6611380bd13b1089e11383d9102b1b2440a43d9817e089c15383d912a214a4153894d069625721ecc0bf04da089c1108839017a2a4c43f83d891635ab41d9487f844e02fc153801b002614ac041483989422a3453883490a5625f240ac26104425a5a3d0c5e70bea1a22113c2b10bce17d434480bf01a20b1c15187a113de089c51647a1817e034416387c5044a088419e8331064228a2297c2250446517a075cabb158102f605f80bd01d6034416387b9279912162428993070a27b2242c3830736267a218c9ef150a0e4452943f9940629fc1c18a6281d702fc05e80eb05610fb6112822306ea0ddc0f787bf058d03ae11082230d4e1fbc15281e7279502f605f826d0442088c1f687a105761a9c15280bd03de07d407588dc86270a248f840eb8bea00842278917062603ac4f780b3229e10c453b957b0f4903ae2fa8021089e0894111820d07f22704059943701d6277c40a88172af65ab4458887f13ae272421896a50f46)) (q (ReplayFast.packedGroup 6 0x59ba492c5a1087e11e200ac0151bd9192e00a864a9173005445c454d802a15320c6c015031909be00a826e92370054b534917802a510a47dc0152d39237600a96a0917f0054a054873802a4fd2322c0150c89054e00a815290e30054ae346a9802a1aa2430c015203d217e00a8dc290af005497c4855802a5222413c01528ed060e00a818290370054a3c4815802a519a094c0150251200600a937e8fc7005498d47a3802a206a165c01505951e0e00a93788ef700549b14761802a4d32392c01512491c8e00a92fa8bf700543b04155802a0552013c015004d17d600a85fa8bdf11d496045e78b163a922f2c5e50b3617e42f385f50bde0cdc19c95a30a5a281234ec43f037117962cd85e513d627bc2e0834d140917962fc85e70bea17bc4f585a52b4517061128221142116961128221269516764a884788b37166c05e82912945166e110822304c216461299117051246ca2a1c1f114a914be0698e7c81fb117c07e451f8c061a72287c03d0ef513ce316850e891b043c5994485806a2cc2218c6031da90fe610884f2856b056415a43d988e61232000c0011edd0f0e000900c874b0004778435b8002415a163c00120a50abe0008f34852f000481d42958002413a147c00120b509b6000902881b3005414880bd01b106d63ea90bc82d3161c7364149806a3522075c2632cd102fe0ff928c8047036cb01401b817a006c0b488dd004609a416380bf01d64ed44ec8149036a02f40b4802304d2088c00d91e513a612644a288dd017e03ac03b89d4836b02f40b4802304d2088c00d91e5094e05244e94023938203ac46e80bf004601dc4a393b5140205244fb84a7003614ba011c0eb017e17d40a48021089e16440b480bd13ee27e44fe8023276a28020b4c94911ba05a434180ea82d30aec112822301d64d4452c801b017e00842fa859d00ee298422781b514a6164452f85652805006e00d81690446088414788dc836b298452d849914b105a600d822301d608949a889c90706272a0a4c0eb017a0a444c7401b803617e42f385f50bde572a00dc949017e03ac00d89f70b4a52140638225044202044e089650292348419b89ea829325944a480bf01d6006c4fb85a5290a031c035814913f5006e05f80eb00364ed45008949094a1264501807713f105260a580bf01d6006c9da8a0104160894111935113da00044a480bd078608842d29485250a073c0c4811713fa05a43ae88270d06280c34d87df11f61c7c3928148803702fc4a480eb052a1694a4280c7044a088c9a8826d13da06d40c489fd0eba166450087df0b564a1405e869b078617e42f385f5044217bc32c871f064e27ac392872313f6281c28f80eb017e16940e780bf0036004c45f4295836a1acc15d41b5836a2704136c22303f30a34143911c836b07e4112822301d64d4413681b50442088c147c6c92cc909b605e82231406298c134828d223907e62f385f508aa205434541b981a621420a4c32713d503063ef83a4817f03044d181b901d602fc05e8291029216640fc41498292179c2fa951e829305240608993132a26420fcc2ad0182250c112822301d64d444cf80bd132609a414741b9844a088c075935109090526112822301d64d4406084851345030605f80eb01824f8446e40c18182089411180eb26a202f44a381b91295030614b80bf044a088c075935106b607e4060868314b21654b0740c183f20abc14b80bf07b205fc2d680bd04020304112822301d64d441e1814910020784136887910c221cc4f595fd25ae1e8c188892a82930894110814913d6348421841f9852e07e42a18294829305241fc429581d608941119351044228fc4f680af0529150e15783d903f20d6c14b80eb044a08844f5868313ee02c414ad127062244420fcc2af052e080405f8225044603ac9a880bd044234840fc829504da16bc7d88a5d04d227ea14ac29507b210c64fd814b07f3149c4b243d9840202f406080af10a90a56075822504464d4452e814b0a4e25ca0fcc0eb0fd20894111935102f605f452f87630b0607e4268879e84db02f406083c3044a088440081e110f22184afe87a30fba0a54508826d14c90d6e96180bc855f0384112822301d64d4452980bd13de06e613481b8852f0a5c1c2838f13dd0a5e112822301d64d442428a52844f4fbc9738296817f089c05f8225044603ac9a8848513dd02fe1138a01044a088c075935113da02fc1108949055e46d41ad899301d602f411089ef27de220443c887710b64e244fc80d311ba34ec21783d913fa4dc44fb85730b1246f21ecc56912350abe12989c0844f02fc05e8269044e089411180eb26a223744e486c91329089e112822301d64d4405e8269133e0e6c52941b58d0627da05fc1b5044a088c0759351017a0a4411089ef1402270415482ab090a1f8c8d780bf044e08e443c90b113d6216c6909429127e3e9c4fc41b5844a088c0759351036a294c2428223017a089407593510522272416382aa836b0abc1c781b5017a0a4411182ab058e272c4ec93ef276621e44eb885b285227549d489d3016a4462163c223044246bc12b86c923d10abe112822301d64d4411089a3090a46bc1298990836b06d40dc89a2851f03ac11191190d0602cc4d441b981d602f41488223071e446405780b512aa1a0c15641b5844a088c0759351017a) (q (ReplayFast.packedGroup 6 0x23e43183cf021211542da85b90fe6023c180845d0eeb1b543ba94ea88bb3c1c82681671eb211723bac6052572205c446833b1b19187e0fb87c70ac6072c27a8b950646207c1e785b50b723d9c8128fc905e203e441e861f1dd2013c0b3811f103a1fcc047830120120254793461f81f20bc440f93871f26187c02a83111f36219442682530485072e0e58775107b3d9c0198f268eeb00dc987426b84d600ec0188eda84d73d9c0168ee88397072c7b384d1202a03ec3a7881f079e16cc2db82ed0eea14cc0b0933d126a4e5c40e88211f264a6c422805504a620f4a4787f3052209ac04794231f6d1dd6176842b1dd2097c0b3877483971d3c268810908aa072c4ce860907be3e94443889110c620944d4842b13c6278407d89350c12097c2cb8ebd05fa3b8a4f0c25f1ded26a63a7860d09a207dc2d985b70f8e14cc9a78bdf02c20c944f0893501ea3c4417e82d2933b072c17682d90e9e183416d8f5b0f363e3a0e5c1cb05da0bac7b041cb83961d3c268810908aa18241ef8fa5112220944ce89e304a64e5c7aa499d8b2e26720e5c56303d607cc0e5874f0b6616dc2da871b060626a429985dd085635b44f1892702ce0d3c1628c291dc9278e12f8eda9353158c0f581f3039614ac4d449e184a63d524cec935023a03ec4ce481f933e400c08484550c1200f41f388911092207c5f98fa51ed20bbc2759036903f267c2b181f70b6e1f1c2da825304be3e54776842b272e4e1c02d8323264e52ca3bac935103e1dd24efc9df06860cf45d849df96ba0cfc66a49d7a1ba40aa4eac03f028910ee2f1843a93a317c437849cd8d0604224e4c6270ca5270eaad84529383189c4dfc6c925bd26f6ab0889c93771b2432b49b783562d224d8c567181926be01d9455024126a62d985b511523e5c2b4856718c9269e2da85b7135643744d78f74933f16dc2dc841f042d262e80495591f6d25a62db85b51f9a4374820491d82120fa417c8039268a08cca5a884502c2242426785b30b6e538479e490f803e132a40bd2b900763d623e0c6c912f1112e7e68fcf08fa3f2a113c0392b9d032e065869f044d0ba64778817137d0426084844b0a520ba2225c44b0b66392a174c5b30212112c70f8e890a560d345ea41a58782032cacd9408821304242da844b034a1f0417495f918991f065c68b4485d3112c2da834919ee15a46034109834a112c2da81090a76232c1a485c68213069422582e90212054648e8e2317660d1c6d2410982121eec3e3870d02a10ba62b187c10f7651fa0d2c2e90349232e70e85671c49171e67f856719ed15f600b808685d3158ca7f41d58696301a0d2c1a508960ba20d2c44b0af904262258109034a07542bec5690b6a14ac72441d58b663a1c2968e8903aa26a408d41d58a5a14ac32b41a58212065c4cf81a5022e112c2d985b503aa35bc73f8e8717aa05fc34c81ff1c3e52741cd8881105e06c42e3800a83ab04240cb899f089616d44d38569040a158474041098d1a06942758563089606940ea814109d204b43b987c10f7616d42dc879f258226841bf83af1316042416a857d05ce41a48128a41209915f678d8fd11f9a3f2459485370af9171e31a961c8a772f6c5e941d5889616cc2da899f18da31bc4d381d5168a0ba62958c5a83ab112c2d98c6d0fbe267c10585c711de243c4b48c4c834b112c2b181eb03e616d40e4899f034a269c0ea8c6f0f8226ec3dd8563133e1a64174879f06fe112c29d8915189914ee225821118990ba622589bb0e361c344d88c71068a301a0eac56303e607ac0e481a50b6a112c4cf89a7136e06ac79b41a58ac607cc0f581c9137626dc4cf844b0f9607ec2d985b70b6a16e46b78e7f1d0e31b434c81ad034a06ac79092c113421e6c7988f510a6e14ec79e8b9509963c6c00f82e91b7e232c70f80c51c0a075448a961d1b1611f41528237020926ee22585b30b6a26e47458e7f0ade31b24dcc9b518e6159c63549b78ac607cc0f581c9133e112c2da89b71e1a1bd422585b31ade182c345866f05123d5a4dbc9a71ee126d62b485751d0926ce4c78dc49363112c2d985b515b926be17c9068935726b47c182e71eb5262e2d985b91b8236fc6dd89ab131636924d6c2f905ca3f7a4d5cdc1093e36ea4d4c63719f1269e24f8c6f0ad23a024d0c5f10bc61a2a4cfc44b0b6616d42dc8e731cea15a4633499d835a3fc2225c9a10b7216d44cf844b1339268e026804f0209267e4cf89a188b2118479b499f8cda267681e84671e61266e5ca8fc88b07160c9ce499989da095c7fb495da21e2572492d3f7093223644748fd682d306240b483f112491b8e36586e2932f19ec34085f48e2719f434288dc8e0b1c4c38285f488bb00ec22e83e0932b0bc40b38b4c914b1824452499385ae0b4c17e908e931f36f46df856b1b95263661b856f1b95261e25385712805260e112822305b647724bec5e513a525d62f289c092e7163c0c4869092e3182c344496f80ca4afa418c56f106125b63c181c892cb245c0e447d1830e1f424b0c383277d256634182b092af084c6f281c692ab4d0466d495181b6009a4a6c39b28051dfe2c581890efd252e59a84932d7508be30382ef04c2537ca4f822e898703ec26149478bca272a4a2c7c50f721d4a4a1c2eb045d04c609281308c87132401346418c86173c320493f8c52) (ReplayFast.packedGroup 6 0x2de1358e672006403c3ba900908fa042481285b91e4e116c364811b016e391429487471cf102de1358e672006403c364811b1e4e00d43ba900908b6106c23e8ec101ea16cc2da85b90d0602dc6ba82351ae635dc41f88470faa1fd440889110176014c02895d2816f0324341808f0d92199c08b826b1cce400c8078f27006a1dd4804845b08361acc23e86170b6616d42dc8289051a07ac2568e931c523a64461908b1026083410180b683d709ac04781eb0b6a16e49a08e271c5e1f543ab8781126224a4478886d0b86074ca4892eb04160d7c0408b3717590326341826b1cce400c8078775201211f404785b30b72032472a8d631cb64ee47064775811e3b3c160461784d6399c80180f5011e0b042dc87750856185c6d747758eee403c1358e670eea400a3bbc11b021240943a380f50b7236bc294821a8c2f185c8074775811e0b0430bc47d1d9e402220dc0950126262a135c6170236106c135877504a6270476f4775883607dc77486f581ea35b230bc6170836042478380f501fe1d1c13093e48c2f106c04782c1007a1bd2135c73b0836023c16084e309c213341358f070da63bda20dc10904be03d404782c109ca13846b68f67204a059c12f80f51ada023c16086072906143c00389a3009e52d408d8617083613bc7b446fd8da6229237ac4e11dd109ae774803d04d5187e3378a6e8a7b098c6b6450f805e09543bb43f195b60d2c56b433981ea3dc482e9051188e403a135c0f51dd24acc78341fb972a3eb20fbc08f09c20b020f9c00d1b9903d604782c10212139407a4197811e13941604109811e138c16040f585da0bbc7c1408f81ea13ac0f980f509a613a4047811b0c0603fc084845504c23e9481290150e8e1b4c0cb863e83e707cc07a84e9011e046c30180ff021211541a183470c7e241444783df05de40920cbc08f0236180c0848455120a240c447890907be537c81240f583e605840cb80f5172a12dc04787c70f761d4c08d810908aa269c18486030b2e086c3a384cf1f4a40920f9c08f0e7a023c08d8603021211542b181f304c207dc08b82ed1f3213d47d2899a83ef023c37a800b03ee0bbc7a841f7811e046c13081f30f8e1eec3a98603021211542d985b51f4a40943a3821b027605045a78beb0ad22fc20f9c08f09d21bd408d860304c20bb42188847104604740d5891d1ea1065e047873c81eb023c08485630f7616cc2db87c70ea651bc299408f8212158c0fd81f70b6607ac0f985b50b72023c1f484e901ea05e419c8473039203cc0cb826b02ce17744e69493207a3cdc29b89b684d7065c2b181f3011e13a40f58109039211cc19c80f5133e3bb47778ed907e23bca0cbc56303e6023c27481eb03920ce40cb826a87e306ac5904339811e13a42678f7501ea3bdc0b381eb03ee05e42b181fb03e6072479e80f320a206ac0738ad081eb042404783e907e20fbc28784cf09d2139c4cf8339206e3da48158f9505e200e407a825311790ce629e8109011e133c27484550ac607ac0f985b908e60ce40e48f3d208241440d5847d1d8914f604784cf09d20ce47ba450f80b64d3c2968088867303d4135c109011e11cc27484e7133e11541358f691f063c347b88f6d05de181c23e8537012a591c952843684d7158c0f9808f09d207ac08481c908e6139c4cf826b03562b9481b904d16424172135cf511e621b4c30382f911da3caa07ac0f50a5a09aa0cbc08f09d2267c08485b30b6a16e47b484731eda3dc429b847d032e2c82135c08f02120fa44dd41cb9126231478940f58212023c1f4856303e613a40f581c909ce0fc43e581fb03ee1f1cb468fc3064a03d40e58309061a0b5c1b082a52945072e04784e909ce16cc2da826b05a626aa07ac109011e0fbc1f485eb101d023e0e5808f09d603d481282ef06711176017825f11790ce640f80f51dd2013c04784eb204a3c9c303825f258e039c807426b931a15d42b38c3481eb023c275881f02121154304803d07be2244406884901ea3e9428782d905de0b6c1758fdf1ffe09ac783804f00e23d44073905c84d707dc3e38f5105123f141b08e830a7903d60848455011e13ac129825f01ea0bbc7d481cb1dbe3b641448ee121c60a6400b94228397023c08485630b6a16e42158175137903d67838fab0856016c993408f8ac6072c27a8b950c3e023c13589ad04d600ec0fb87c7172a0c8c9c3842b0212115407a8fdf1f560c441f080f90b6e16d4443889110c6209415f811f0d9e0584b4684ca81eb2e54215810908aa16dc2da860525722234484833901ea132c2f586cf0bc61bec39d86548673042422a833925722244412803b024206ac78d4339a572221c43180f90ee909ae0fb87c7172a0c8c9c3842b021211547c18f5b1eaa181416f831107be1b542db85b5110e223443189091f361bec07a873b17be132a047c61f03ee158c0e584f5172a207c08484550b6e07ac2da817904d6023c7c18edb1eb6181436a82df07ce4acc4438891111a218c40689090dfa1dcc19c8f9b01ea2744265433986760ce4a7841978aea3a4a047cb95135a2e5408484550b6616dc2da808f01ea03e42658ee31fbe1b3c0b386052572348c446819712123c3c2ee408f8212115422e881710c61dd4783804f011d205e0848455103a221c08f92b902ce3c1a22ec10908aa3b8c7ef8167102d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed43a9498b9352262c62549a9873a0e6c63245cf806201342e749a7a9de0e6c1ce8c148b9f01c497788070b9e54724d1c15f0209253e308894e933f03ecb5b499d8c3625b2407c80f2465266e46e8198931b1e44225498b874e38624b7c50b082125b63009502829f18040a782e292d3013430e9514927f05bc0bb8104927b44dc89a847d227124ee3a3913e92670ce42fa405780ae5622498c715127515362a68452925f552c6948d2d066a086a476c8ed15f524761de956f061124462a68558801300cc41188110011240e085815e91db358c2508d6691d7181c01c93c090cb19bcacb40b9806a02e240ec6d32955203e17c91808d9b0ce4169442997ba1b2421446c5876a2fa41dc442990ca207407884292a1e07ea214c4e90c1e10a436286cd0c46203a362c6c52b911b36214860f11d61b3432b86530fca17a437848eb83e2219408488eb0b6e23b437844538ce6114a476c019002e1e343b28ea091d707c408487630ed61bc22aac5550a8523a62ab8452919f2bb42508ce891875864583481d8d9210a442e808a839703ec0d580330396207409048bf99924f1c86e48ab9036009c26588a5831a1114053488d86be0ef2442c4450ab521a66da8daf093e36ca432c42900820224364885d8a5a195a426c5750ace318241ec18f0316009a415cd2f1b4636c46c18d95276636ca412c0a308a1207e3058d78822b056408a4817873636b23ffc81b01e51f3e0f393f88f970f1c0ab810486ef51841bb40d9824e04dc06c47c784320344082454199de2bb467681711cbd05fe3ae82052c5223a446c817f0a8223ac415886d06ba4e54a5788cf10d20cec36c47bb898a161ca3d478384ee423a3c0c0d905491dde14c86768eeb018c02f81048eb717fc94c473d81e204122dcc03f0b711c8e352885109265672381c0dd25991bd60508104889b113c22686730ab91b9e305872528751b8e3e2862d0372104a35ad28b1956086c19a8cae8017002c4b74669801624fa333c00b12d9187e00586e28c2f002c42e45ef801622aa2dcc00b2a9116de00586688b6b002c74745b380161ffa2a3c00b17ad076e00581da89f7002c83a44d7801658ca258c00b117d12b600586e68897002cb58441b80165b020b5c00b02d50ff600592ac87c3002c9b6435f80160ff219cc00b28550b06005944c857f002ca2b410d80160432135c00b0f05089e005939a83fb002c9c841fb80164dca0fbc00b266907ae005893c8333002c391419780164ada08dc00b25a9040e00581028213002c3e74105801607f207fc00b0dce550a07ac49327b902de00582210f0e1e4433e93350be902662ff86fb262618fa047cc811371014607b81990241012e31284d88077175c21c400b8076012c00580b703d6119401b80f5011e0b04304819707ce22444248f4705120a347ab861f1ec1012e01d808f05821394786403b811e0b04767809901f602dc02885b904d6012ca99803b03d60f3407a808f058216cc2db85b502124134769903708ae11f41f089af110e10ac7298e511c8a395427d859f134a24bc72d409980a2023c16080ff00a2046c05b810520d22e547ef8099110e221204cc0f903d601442dc826b009654cc81b847d01ea1fd44318893086602647d581f7057d0416028811b0b7209ac025953303d6023c16084d7205611f411388870fea224c04c810503f63f4204cc5db0bb20262113c0510236221405b41fb81f216e4135804b2a6640ac0f580f50fea218c21982bf1f3e07de1879386823707ac05b808f0582115c07fc775044e135c820405183d602dc07f805108ae1dd408d896881ff02dc302804b04d603d42d985b70da64dbc2158c892989014605b860500760f9444388930fea16e4135804b2a6607ac04782c10b6a041408d8fcb0bde25a407f843300a23d3c7c5411b816e219c0fb410591261fd42dc826b009654cc0f5808f058216dc2da82b321ba40ac2f7896901fe10cc0288f4f1f3d03fe0f585b70b6a25a4a54844b08fa275a04cc439000a100a028c1fb1f79012e04782c11d9e02640f580b70076046c19c804b111222ec4488849110e224c3fa80ff03ee0f7407a808f04ae3d1c082873d08fa100c002800700a601443818437135e176c0bf875b015e12c425786b50c6e53147698ba68133046c0fb82570e7a089c08d8099016e00ec19c804b110e218c1ee826b01ea3ea43ad828d05123fb47dc866f1d0624b47e683552a0d0ce605b81eb08ca115c3ba8f30844f023c16085b50b7217bc82641eb816e07ac135842b0236180404782c109ca3dc401d84e3099a0f9482e9051111a1b4c4848d6483d702dc1ee826b011e0b042d985b703d614cc0ba84e3099a058419c41f78dea02da0f5c1090e76023c16084e5099a3dc405b80f520ba5314369905081932cbc73c8b2709423a2205bc1f7011e0324793841b08aa02dc07a81eb0236199c019835f01c212b41448fb7044e0aaa256d4c30469089e07f8109204a03d414c8f930e8e089a1afc08f1e4e07ac08d900f0cce02dc1358e6720061dd4804847d021240942d985b9055a0a445828fb705323e4c12b8d030a8e2bc20f5c0b704d6399c801900f0eea402423e85b90856182c674865304a6189c7c940c9816e09ac7339003201e1dd4804847d1e4e16e42d9826b08b639dc722842b023633d431b85291265) (ReplayFast.packedGroup 6 0x1b0c36580f101de008469d86810cf61a0c36489270e620c940ad815502ba01fc20886330ed2286a4a3c5a109c620d618483bc8e674f34299472f8e6618ca2c5c72f132d0086340867b0d06003c00b801f004229b4a608a7704fe29a40848731140227e439989968087162c213858b00fe01ec07780f10d961b0c49383c7036a290c36f80430cda0294051868f020a18442108fa7258220d436292d30636297241ac3c70a96042418d837d29fa2aba36fc3c71486009c0aa8ae5020906d64a3859b12c60d344ee404381de162c03d807f0042249c5218a6d0cde29dc153827f282603c4a9d86c91a765424308959706fe58ac0da8043291620d454986df04c23414a388d1095271d1c533923d229120d6922923d228d010e02181c5166e20d4202c21b160a566454b41b5ac561b242c5807b124e008452182a701de01fc536941301e254ec30885fd0cde565c13f837f0d662c545908405291635b416c8a95067e0d1c54981b51c79101602181c5166e1012590c26104a6475a202c03d152e35b41a38404962b58ac58a95b7008622d4130825323aa118c8e74b1585de086c45a8b05869e0d2c5c340438a46010a572c91703160ee2536c0a7122e063c1dc458b8b16293e30994cc8b175a24536803f124e290c1e380ef01e21b2c3618a4f15ca187c192892506ca07b41dc93050b161a42572c3c706720c6c5728104949f5584b4489271486501c153942306420c7c29987bd03da57645274a43878e1b2c361867914852abe1848a5d076929b6b4480f10112016449383c7155e29b40fd87350ef62b9418f4af1a2b60a248fb4ae5aaca0d8c17d82fd077206fcaec850695b72afc3e54ad18f4a2afa567c3c502092a469458a9080df00bc0374acd87720ef4565c2c506f92b2601e861d04ae25b2065c3cb19d2329c66a8ced050e032a563c6031575144628885329587262c0c38a8a957700bc55d43cb99d2329c66a8ced079633ca4b4c25d12d12b0617e8f8e955f3f0c5574abf80f2060c31cc83d077109f613e8638879750a497383ca957b18ac04089269577098caa24ab98502028449f9560932b00b44ca4ab78c121ec255ac34f0692315a4e9c59b07d2274a559c34f0692385a557d56110e508e611c8de8955b166c4e74aab99ce382caf68331187237a2547ca8d151e30f41c88c5895530f1c2fa873106725702553c2c5063d2a96b3a8bba954733549df8cec953f36cc9a08da2953b1c544d446cd878a0db43664a9ba2ba0a248fc4a999a324efc672496f99f24efc66b400b801625bc0824a9796aa2a565ad834116d52a4e65d8b6d068e347a548c6b504360d2c693437386e6150a438c21910e24d4a547c383073a3122546c39b074e0e3c6fc4a8b951638641c88dee95170e741c18e02902f0e9c40b4a89872a0e841d18c58950f19e433f85fb147d24963c6866b0d1d1cae7068e191c26382c6f789251c21057e395815e950b39246c48e4b1c164ecc6fd46df9d6a3a5c75486df1c792a0e17682ef2341191619c864495031cc41914a7f8e624fc253ecf41117929ee9688683026a04ec1de4a778142553a509c44b142516c63058674834b182c345417d9a02334460785b102fa06946544a7594e20ef2539c0ff09e921c609b887089af182cb5195270f2a1e3426b4a71858a0ee2537c0cd1001121e24385750ace31f23b4c3c50212046e08d876894d704bc0134a69a8460d9ca6080cd0209299e3a3924694a31f9c528810894cb24fca97436b86d6153c7484a638aea3142530c45722a119d62db868884ff19d413f4a5f822613d2366c10502161b3252ec76f2ad1296e2db87708a0f141c2994a598c22381c3444a578d0a19f43984a5588964eb24fcc01713f1294e005841694a319a420a872f0ef50da695d8b5084ff0da413f4a4f86fa0ee2526c44310a1292e1f4842c9493002c20a4a0d8eea09223c7c78f1419291e3f38a470f1a07aa523c6a7052202f41e48a458cf21f9c521c67f0f1a28fe3988108947b1ef41b28322946b1c143a94a3387720a8c1d940438772169c2668042945b1cb41ed4a2b8fca106a379cce3195e2d6c3798cd694530ccc6654a2799ca2db41a68d1e944b07dc1274a23821207dc398824e944319ac3b4c7690be9287e5ec87330be910168bb8835080a190250ec5672771141e28384f4943716841dc4a198942386a50bc6a7052202f41e4867f133528561058ad6924b15c44924a13895a13d2507c015128928363cb8108941719a420947318e6a1cc42fa4a098a124d7a503c5150e7128160e081fa94074ba450146738ce60422501c4a7165928060828bd902bd27fe382866b0bdd27f633785f493f70fa434649f9803e057a4fbc79d077927d6286853293e7139423c49f182120df419c873885830b040e081bd13450d9e1b380a1018927be3c68795021103660f381f501b205e24f6c2a32b7127aea03853293d331541c78df493cb084c0e3423f866608fa4f1c03712d9275e4eb913893c31d1c910475f8d1e1d7c2fa49d7a45e489c8c081cb2459274646e8752939b02d40598ae2938305b40b98104903704ac40d49bd8f3e1ef431985fa937316dc2da868e8a17142c21649b7a3ca116c8f1493b927644f24d7c99b0d1126b611b84ed06720c642db85f49117093c48b815502090f8e44583e29357145c5a849a98f7a)) (q (ReplayFast.packedGroup 6 0x148c013817d0aba236ca09455d814e06440c785a7151e109c534417d8472000c4cc80ef01e224c401f85231696006c03d86c90d962e1402183b5054e4f8c336867706161a3c0828613028e108427284d31f4e27fc9608a8f0aba1d544a38a2702fa4d5c2b8962a928f55d4b15895d128e095c232913c808708e44cc80ef01e2000c4988103007e0a9c5c293e30036010c52795610112508c135805d12ba3e9ca9684e504f9010e11c899901de03c40018931020600fc00d807b004e010c27583048087511416b818f0a2a010a4ffc677211e4b024ccc003047224c41538b8527c61b2c364801b13fe26641da830d280e14cc271948a933326644934a078a4a169a4ffc003047224c41538b8527c6511436586c9003627fc1da8a07061a236c54784e309ce29a6707962a8627251c12b83132279281e00d8435061927fe0018239126251145c286cb13320c34308868f140e16da4ccc003047224c45c286c3003627fc1864931878a530454788ab9e3a0a247d7430b831a209211cc0f10006006c18588ab0cfe19e411c80f10d961b0c001801b1262168c0e69321250a41fc540892692630504b2781ce915703c4001801b061624c445580f1000658041538b8527c61b2c36181ed030e41fc18f932c91570504001801b128222acab0968d288a2e1411c80f12a36073c59b81891332087c69d95192bb214424ccc2d7060522ae001801b01e201ec03f826f828209ba22bc54b0ee10ede22b9152847303c4364800300360edc11c864f8cf219fc46e8cbc876f006c185c07900fa05d413742399262511407886cb0d86000cb46823906160f1c396841b0b6e0edc1e384fb0ee255740c49327038d0c2e498932c84732e1436586c90006006c45582d900060a9c5c293e31262558452794450d86006c18584350e0a34ec3359519047217ba185c00312625a34a2280f102820c2a13ecac31c1e008211ccfa72a5a0a9ca1186c9000608ec11c827d1e5a193c799430b86162cdc16b493181e2000c00d807b00fe217c272826e91570f1c1dac72d0b6e28d211cd6651331000e11c852d000508e636483b5115608e411090ad139d08e61da82390d0219ec00187eb0d922744500893094a7339419b8de6947b10247d34a1ba6ae3392500c21503d248a406380f307fa29ba400c0c70d210ed611c86810cf61a0c00187eb0d9222acb44956113a21c541de83b5042a061c1e281fb100108e6001852d0471274e5b38cdf066633124d1c0c703d24bcc5294947918e095c8d882892225231e8fa828922b10c4e22d831288c7119c22c8463228108e611c88ab8a52000a11cc6c900061fac11c87bd124a20d630887528f4b450c14491ec8ed31da423280208ed30a247dd427d847613b47d3952d118e008211cc0030fd61b0c20d932c808707ec4d1400384fa010c00180c70ed21a0c11c87bd2af20ef41dc827f858a4fc211cc2a70cf60864079959d018e1a0c13f822506fa08e213fc21901e6033c06680c7245255e441a427d80861da413e87a50006055c10c80f3019a033c13f883590e20ef23b4c0430dbf14ac315427f82624cca13ec0430a5609f4021852b04fd1696274935284ff09fc33f8043000629ec2cdd22926a5162e14491f2859b339c7008aa284ff1b243f3878d0086086400181e901e64bcc067862b085a19a4af140639a1a15b460740438006249c02186810cf61a0c1e3827f0e6248a40318a810c3e0d9498383b9076a0bec4b9427f844208942cd40638bea48a45409573059a0ed2021c0430a46000c4938043054e522c3ce86c906fe018c13f41b5a5c6031c3ba4043924e06d449383c70086184c49280030c3e1cd4153858b25c60c6418e80c709ce13a41fe88348b17138427480c724521a4453a831e8087249c00186c9008610b40da8b85054e2cd4a03858b082e3fa41de83b9058a166e914831e8b170f1c0ad80c7063e0ff453a4453a6ea508c00b8416836b06d45214043924e000c3648043054e166c5218063970a0f1c85692e3002e018c063942307fa0ef41dc8a3d1595010e4938aad1486010a208c577181d0f5610e80c72b06294a13fcb5d19ce3354679820928b215fc675404386fe339c66a8cf327d233b2001c0f101de000c03e80430f9609fc34185a5157d09fe07880ef0f96020403e8ad104fb2ab45214239aaf20ee2021c003010218aa010cce704723622001c0ef01e21b2c36182a70d921acc021822100b6526c59a93e304923e9c2ef85e90bd6185431781f7061e290c492827f004211cc23a841100fe1b7c00f80a3088a0414983831702ba22ac00142298c0209f2001c35508aa08a41ea8003057b165c115833d068a2efa115cb050435000e0018a97068e3762114c3bd05b2000c130822b04522a6c22983e7110e218c36c91db051244ba001d67708a6180c31e88ff120e218c4248233000600d415e912888a747bc144914688235584b46845311d209ac4b992d307710086153804327c6177ca4d86cb03ee2494110805b0492290c07780f10d86008436f8041007e11e41b58105062e251a021c6cb0d860a9c36480430cf61a0420884752916249c0da8731155218cc210832502ba14ca208c411097a010c22a858b13a65a2225ec0410979162e021841108ee522c02086c30d92109c2678533011238ec397858a882306d40218479054e) (q (ReplayFast.packedGroup 6 0xdd222cc15511d20412115c2a702fa4f8c365949b03ee01ec124807f01de03c4010867b0d06000c00d80e107aa041418b822b0a5211d44f984e3061a49ec5f383fdab32086a115c6cb02fa0a9c9f18003003603bc03f807b04920084a4d80f10d0619ec0fb83d5020a0c5c040852908ea27cc271830d24f608aa1eac5eb0db6153c013818b260d0d7e0f680a702a9071e40b8a89185e0e7461d417d8006071c010867b0d921a040be801b0d961b0c15384210c662aa2166d4c11155071e2948abc82fb006c46e87311579010e2b28573181900860be861300420f1c02186c3054e000c00d80c7038e4b441fa951b001e508c166867927c24c8c398861f0b6a1d8c10f8c3f08b22a12166c2a702fa184c0e383f5001e508c0068043018e000c968951b00420f1c36586c9170a1a3c971866d0b6e01dc69d86e3134e339c2ae8ce8838f010c063817d0c2600841e386cb0d860a9c001801b038e0f5433c8a870e6228f41af861f0b6a504c3c3876329164b041fe84e9061a0b341ca8389074230f2166c2cd04fa114e1c78c2e87fb1164294852b2c550f56001817d0086031c0e386130d1e0f54337866b06f62a3a0e3c01b042a217c27781c687ab008436586c302fa184c347866b083619b433780432452000c2d2962b09c211620bec0030d92010c153817d0d8619e4010801b0cfe1cc41af9413078e16d4a45861f0ec6031c1ea872b00ee2cd47d392c1150a383ca428c3e87ab010c91480030d920a9c0be86790042006c33f8731085a2cd4192417d82fa0f5420283d5008648a4063817d170a00841e386c9054e000c66a8ce708a62cd49718fa7002e0ff4674952d0abb301405a893c88a7339c91480c7078e501c17f8cf1069a2d7410c87cb25ea292406694232a5a1c3a1eac0432452031c0be8b8500420f1c36482a7000642b459a92e31f4e005c1fe8775284654b44c582192bda097c2ae88ac82fb2e1401080430d920a9c001842d166a42b4a03845302f90c2e1a6839d16d905f6a039445170a0f1c914830b13460f5417f8215134e289cb15817d04d208e4272830d152e10443798cde88230d34b35430b843214844d142698ae210420bec01b086a138c7074077ac8a4284af9828b17e90086185821902fa19e41f68043054e000c0f480c701e628349b38dab12ba4c8c03b8021199e335465382690706157488c430b82fa010c001801b03d20c2a03bc17d07da010c36480032c8a514c61f8077276a37f49ec472b999e33546538ceb276633b2125d2290b4905f60be86c900860a9c5c283ed0006086412590ad003648a407980cd019e21c465f8cd5065232c2387d6450aba24f4674440599e60e7466a43ed8a5659421dac371021e0b5a185c23d124d0b366cd8d971b3a51c46cc427d87060e6c616423d8cfe19e436586c911ba27443c3861e84730fb48f340438d961b0c001801b01e203bc02182390cf219fc13e83c70f961cc453f835f0c3e41fc3c3953e8477146495542398476010c0408a4f047203bc07886cb0d860a9c001801b170a24c49f1823d1a7609f40ab87cb10c24d2c0878827031e2a3c83f8175061a149c27182cd0e56383c1a58e4e84fb08ec55e423d800608e4498804300fa01e4077801b061508ee0218081149e1b2c36186c9054e000c00d827d0cf219fc46e875306be1e1ca09841b021208ec1da8f09047909f60218081149e01f403c823901de03c4153800300362e1449893e318720c2c189815304fa218450343138cde2ae213ec01b12ba054c13e8104861719b4185893e80871b2c36182a70006006c021817d078e1014b4683130cf219fc5438731137217ac30f835f29161e1c3b182d524f620aa189c04300061c3c15384052ac2508c52780f1047203bc0be83c70b721b245c293e3280e3b747d3952d06251c3e0be86cb0d861b24396841b0e1e1e1c3a9470f82fa0f1c365872d0b6e1b2441a868e880b010c078823901de05f41e385b90d961b0c001801b080a19e433f87310c3e26e41af87870ec6109c2108bef14e51016213817d0086000c29482a7170a4f8ca038405288a4eb4078823901de0f1c2dc86cb0d861b2418994232826028437e80ff10fe13d237ec76f2a110c4e1898a890456269a189c95d2c560c4c2ae86e5a20237fc8994405854e14a4a228043275a000c03f807b02fa0f1c07780f1003619b4185810502b210847d389ff05aa49ec20246db8322063c3b8417daca24cb2021c23901e21b0c001801b008619e433f817d078e1cc41af861f0f0e1d8c36d95612d1a0654135830c8db7010c0be83c70cf219fc001801b0e62187c3b187870d8616d4153835f28261b2c54386c9145a1dcc16c8a3d2582109c18684d314d2446c1468287224a1bf488f44598aba44e489b84592275157614489b682fb010c36582a7000605f43e194c1124e1c3c294879f09c208ec1da84e504790ed63b484ec82fb0a9ca4c80430cfe19e436586c30d92000c0be83b50aba4f84299871b0e5e4ebc186455d80361c3c4e843b58006010c0be86cb0d861b24153807b0492108431987bd2c5905f633f86cb0d86006c2fd877b02121b9436d8304808708e436586c90006006c5c28931133200fc02183b502fa022402e84e509a6522cb1f417d8006006c36486cb170a08e44988043076a266407780f1020600fc15393e300f6) (ReplayFast.packedGroup 6 0xc321eac12700060f5438286a287ab16041ea870f867a0d2c10d43d58b021a7c10c812706fe000c4ba894102664aa41ea47058a561a7a379c3852a491b8e1cf8c16827b1cb4a79412b825604f401346db8fce2a1a35ac1f10a86061c52d46a39ad60e7c60f46a18c2611cc34783f50ec6003c10f43ed87320e5c6154127824e000c64b812700060fb42958b5287db000c0938c952aee000c0938529192d049e36483ed024e15421f6c69f010216041f6469f8006160409b463984be094c85145a58e9e0c322c0c5290a5a000c6aa834916e91546130825f219d15361308253237d13be848825522c91116274840d89ce0c320dac18b104d049e0da8003081a328c0938c8f00060d0464a440d8a5a000c09381b5191e0f2e64a833f16a506d6364812709de0f2c85690c30432000c4ba82a7081a06d40ab92a90bbe17a42f586a30e6a04c4540888d020d0f2e277844501de0864001897514860f2a222c127088a000c497451191620ef2277c003026e111609380030a52355419e8d2e87ab59346ae83311a890b361e283d4824f1b240018127192e049c16683ed800635a21e5c07d15b5049e1e583ed024e000c4ba84e709c213a418480c7058a1a4452183b887db0f2c0938003054e10b459a90ad0a460fb464f96390d0648a4652831f0ace15d417d8c9d12e62fe21e5c2cd000602041e5966687c71cc431943cb81020b340018137826e35741a48b7e826f0d2c1a78b72824f000c4ba83cb07c6111410c859b026e049c3ff44458006355469e833316e9103685690c3018e28321f1c52b07c50fb664f8c992c7215c42b98ca507622fe21f1c2cd124d0f6e48b863887972af4166c6c9000625d43f582cd07962a7420d43cb8a5a14a49964327992a2d4c1998c90862723ec39483da859b1a843518705128907de27681f6845311cca94417d8a66501c49340cb95662ec41a58bcc80ef0c7c49340218bfe25a2005d243247a4512001c17d00421a0c001800b00ee031c914801b13162a2c6dc82152a360afc09e881a80ef000c010868302fa002c078801b1586262c5458db92a360f144a0813d03f60222005c17d00421a0c36482a70006002c23984771a76522c03b80c7290a032c1339413278e0f2c2a781539152213463285691cd1032eb43823903fa098c1f640778042002c00182cd02fa19ec34186cb054e006c07880ef0082032c55c80768197016c9f194991f8617ac0fb87cb0db60634013818b0ee101de001802100161b24b43801b0d9619ec0be82cd08e603c4077868100821b0c4ae807700f2054c08284e7264e0f54296830d04b61ad483f8a8080ef000c00d86cb004219ec0be82cd001611cc69d868100ee010436186c9011201640658731064e18cc49940cb82fa4cb203bc23b0979002e00182cd02fa0084340867b0d06115436482a700361acc00580c70196522c23c94850cee1164b43823903fa01dc59a8fa70626086499687310c3e0f8c30a82290e7614cc7a690652afe134c18685970bb90f8e97180170a990c4e15380030d92002c01080cb08f219dc341817d2916031ca42823903fa01dc166801b01e628343ba80cd062604a4954431380061b2400582a70042032c23c86770d0605f4a4580c7290a08e40fe8077059a283459a8fa701e6033444e86810cf6006c398861f0aa23d343ba92e30c2a5a1c22c84550d6630cc11441fd99e633b42ba8c048197000c364800b018e0b340be80210cf61a0c22a86cb0d860a9c35980e10ac611d429780cb03fa0c4c13394232b3a005c079824925c6087410c8615079610342229225246248ac867847d0c120f8a222c2290e761442206d0c704c6487a189c4592d0e18041f68abb09dd07f6b22840d04ce56741e581dd843a03ca065c68300362cd4b228cd5194e33a467987d70d3e077466781fd132e19a43aa94110422080c67693031809002e07780f102fa0a9c18994990016508c05087cb2ac1002e18982a7046e1b2c01093cd00061b240058fa702fa1a0cb43826101950c4e01080030d9203bc166817d08aa0a9c3598313081b1164b438ac912b9002e0778003059a05f4010867b0d06115436586c30d920a9c00d86b300ba2cd49e6800b08f2111433b84592d0e257430e8601264e284c4cb8669260e0f54007802900fa22741f3840d111214cc480873b04b618ea1eac089107a24fa005cb3500ba03bc07882cd0a5e161ca8c92ab14164c1c005815d1a420dc4082400baa324aac02e80ef01e2006c00583d500fa145c49344458006008423c805d01de03c4166817d0cf61b2c9d48445141623a4005455d803607340e7803f122d05f601083e902f9153e8668263246913be89a828923c10fb683e8289216108ae1468287224105f601086810cf61a0c22a86cb0d861b24153800300361acc0be81e9245210b459a83ed0e620c9c30f8339132e18542a780770456217c4d384ee8457000c36482a70a9e01dc00d802103d21b0c3658339132e1a0c1158a01134d153e1b79412845718543aa84550d665914115930706de13be22c968712da278c01888ac88b344cc14491de8457158c2c0858f0456594cb2c422b845650449a08d188457286c66f417d804219ec34186cb054e000c07880ef00f601fc0be949b27c609240fb8a3d08b208ac23c44598bd6006c33b84590db611140829307062e)))) (q (q (ReplayFast.packedGroup 6 0x2aee57680af18092ae606881dc952f5aec54b4ab3818650da551c8730561233e4678cec905b596c5514767905a0a243b34aaf85b20ef2387c24505510d163878e17068a368a556c2fb171d04ce38781331a5909ee13d82a495532dec5bc8b7c954b0f842fa4a9d8e620c9254bd407081e4c343168324952b54e4ad682a4952702d40598ade95171154346484f87e6548c42780b31aa52a163588a849513339c543caed094e33b2542c0dd0549212e301884a95032b4c57b834d15d529eea0381f525da1cd41924a798ac64d02535c299055123be08486690e711bfe39883208df30aa415880d105490ab6a2882ac832b0db40ca45d38dfe174c37c47db828629aa2e5c5cb034902fe10587db0aea02fc1d393c526ae23bc3a387a91b090cb61fb850286530cb41944a758cda1aa2195c32b14ea2e1c1988b8294eb0d2419b8d8e8d531aa40dc4a73893e2e7a538c00316012836506859716fe0d145b74a6f8c4a194a536c9b512e1286e3f582b08797042c16a433d94360cf41e54a698d920ac245fc8bf0cee423a530c6a9091d0aae1e482a985560aa252dd31f092515262a4855308f1294e6798cd5070e333a524c475204d290e3538003129219ec2798731048e18ca4efc1ab00110b968fe82e52301272e17a960c893312a474a446388c6129c24c8b0a88c73724586400b8016118c4e589de947f17a499b878485cf493c1739204935f182c32489ae947b440422d917e8557000c15543b788ca0eda514ca29228a06b48814a29835e06a48c54a278f221e1c4dc4a1faa56124a4e5c4692cf9110620484410be91b8e249935e8387070c0df81048667274c663849f0665042e08586e292c727744b1834d139527a661389e92cad0d0e498868c86532d5c1948b5a865b0d0c1964a198c2216dc3c386888f571eac50c46738b6e19ca50dcd2d16de0d246474a1997160d246d242d1821e042c56782d0942f086c65886371b69284e3388450867b0d0c19e8b7286570d0c19e832b17312836651955316a5282e3f28752912f2ed45de849f17751eae1a1833d176519ce38687aa8ce319c43394285912e0a12503ce070f55277e8a184612475225e9748b25094239da3bac897094e129457a445fa48a117c92d472f8e5e277c3ba8da294034aac76e86ad03710af615e8a9713ff27fc1a695c293ff391c67149f3883628924f6c19913de006a4f2cc9906862dda4f1c3c70e5a16da4cbc9970ced271e3f289d0938b26d40d246a38d4635524dcc3c7147d26de9179157035246724a3c34906622ea222fc45f22b10fb61f685808ffb2df41a48ca08ff31fe45b4894719c11fe63fe87f8936b17a42f08652934b55847e1872a933357b467346518ca2390a4cbd4510fed264e1868a7106110a165918e7509463a1a0c3c18705092446ae68e4a898f131c488433396c2330c1998cd88d6b1ad4660470989c61c244bac43508f12576354849492af33ec57784ab19f1251e1a68d1a9283032cb36493d8c2611cca66493389c611e2498c6110f2216dc345492f99ca298c66f48fb8e621caa474ca5711630a8c4f744878b76121a05bc685016d1176177845c915b126cad343cf879e2692258c213096109f613e8c1a854f2a2415341eb8f6e07aa13ec39504f91a8633686a0915719e450b4051800627b2019c03300a122a62b989b4911b1b844c94885840a4a820c8c19111091f1e1e487c68b071fa42c144f390fe265a1dac6e90769019603284f290ff000c4a448738cfe19e400189490be907de11b81f690e3000c1544833806220ca42fc5ad14f100961c380248b0b00e42c2484b84ba212a426c01b10bd2056ad98814906b5694566482b9612286470f481ba81e33e23b0c7610c65205e1a78b0e8fff003c9644137826e599a246c309091a0c322bec00f0af91ad66ee86b48eeb0d245c447698eea1da23eaca8104420c7a231c00b24b2455c22f92428017118c00547cb8f961f541a0870f19f91f5666b83451c451f2e659870f1b4919163f582250d8219123bdc34b06922f823bacaa506920d3c71e476999be345c1a68b668e5f277c658472bab6621ca382d5eb1b451b8e08781048d6b2ecc1988b9c8d3f27144e38329139517163f5875286f31b841bc458194a62f021f6ca2916d90f5692c924322ae117cb3b428581420a121d6c7d515fe1712005c00b247a29821ccc39919490e068778167233905fe2b4817e866b287c08443279a6e1b8c69642d7871a34aa153c3ed2b52357a11ec309075a0b5a0f5c2210f7a1cc40f54133868a1c3c6ae41318c161a3a093c1890d69000e00182a7024e0dfc1ea8c95026608f43828ca5064e0dfc4ba869f0262323c0c38380847b000c1ea823d16a50c9e5fc8385072e324c64786790b0108f61ea8003192a08f419f8c8e847b000c1ea8c95047a329409983c712ea0d3465183130e5a185a11ec00307aa3254093837f07320e7c1c38c8f17f2324c10a818728b904ce1ea8003024e32541938705194a32444ba813317f20e1464983c5047a0cd4651413387aa000c0938c95064e32441bf81330652323a099c975026625044ab470584320e641cf8387191e2fe46498133166d0c9e1ea8003064d04c610c87cb01de04c44f2469f82ae2504b0243d580060f5434f852b1aa9160616295be87ab160438783d5024e1c6c34f813b06fe) (ReplayFast.packedGroup 6 0xaac33a41bd855616dc1a04145837a05125c6c2ab06692e2e54282a89713457c1319084909719ac42585b691df12b447741db8e6a076a1c4c3a107123002394d0591681165e2cb8728904b20944ca4b83802a23740ed4a93961630da4d9c7b71525263e46585651c71165e4d9898f0aca373a134c26917063052047c597011e31b4643856b18f52e1e7188cd6970715cc68c482591ee29fa22fcba31bc10ede22f8261076e20925bfc25f04c243c222fc26108bd2cbe12f826121f52bce1758b2e95d710b459a80d8954346148b590912202180c5794a35811a087a4ffc6032bfe18fa454c86b06a5041e593810724f51b6e1e386da8b83170451a475b84b61d6a2cbc8a915d50e362cb89fe82d321fc0b4413f827e0e3213dc7d72d51035606a827a93fb088c4fe49f19292000c55049db9292000c4ed4411869210421e2c3c513e1222e110888a86170d2c1854a358e5a28d24d6c20b24e523de11289ac8627006c18946958d2a1a5c47b4b7d936e44fa596cb2d16e12dee68885691a2d29366bf8d7b0ade3092358c6b10817102c52649b7851247aa4a8c9b7190a322c2b38c7e8817102c4a84ad195a22ce25bcc3d72b712dde526841696eb4204131915896e70e2c6494b71acee486a5abc91703992d261d0827d071230f2427d13b219a48748de884f2469294e529847889f334dc60b85751a650e8e00784f8827f0e541c483a31bf104b609f812d004d294e98f80a50cee51ec1808027081651424dbca530aea15a475745f38be626da5a3c35f064527864f0921e968b19bcadf9412966f02c464c4a1f943e2a120fccbfd191e0e3c65640e983f203a2229c27d1b26114c6964b33815e34c2567c7e101d908e61698acf043d08ae11582388eb71d1c3ad4b318aca2fb2597c2ef246d1bf63db86fc95ab2afc56a84a702a12cb61778e9e96571e4c27a4b2994420dea593c2ed05d60bbc8c34a6794ce4912592d19908b64432591cda9069a2e4a590c041015643dc12b90a895d7579c5754b1fa10202ac8764b15a3060be491b4b0f830a029a585cadd0aca15cc61a449190a212443568414945f28bc8d54b09848a275a2fbc05b0bed123e2498b35091d2c16931919f24ce45640e5925a8be70b942f9495192a2125257fd157029247ca526c02712a2293257ac6031e012bce073884295d73a2c2b68eaa85cb06b40d7910485c30b9417982e122e92af628a8c0a94a7294c75a4a039a3e345c2ba8c128b7f2af493b84a9094a2c62174c2e90b7d1b8e371842c922339ac48884a52c69123e248848f01b6592a24cc50526bd0a161428a0309312b9604f952c92af14549af44ab95da33bc2558cec89331264595849b16591dd63ba895692a3035c4a84adba93e174a569c05f09292b2e0f98416957b49e47264abb892a035c10f43d78f720f5a085c10b0a8d018e021806295271ee431941b38f6e06ca4e5d3612581261e3058a6e91b74a5412689b8904b48fc22d914687970f8496f4371820a0dc41e5480f8352457a3e4c26321911dee7d4921c8e53263c6ea45618416158237ec7bd0f8a1f2419a42d38cda2092168c2d105a512c6a28929515090d0633485f4848b272c4074157848a055a099c1330681055e0ab84b126651b7e3bd8e2d069e261a09eccaf277e32da06cc0d90a5a04f206cc0d9027a04d409e80d904264aa454940d98e52036409e8003129219fc33c89950c550cae0c986fc8537318c2508c5c81b304f42938abb0d8604f415582a906560ef41dc80d906ce54ec14d836113821844184432b95761b2409e80030dbe42b4394832b11b60d1255dc13d00062524340867b132a2a4e394862a9503230c64c4a499576325a418d581106112e666a8cf319da2bb464b84b919d10d0664a8ca30682323a4e6c66d1491265639893e68deb0ee417d8a5c813b027437a40d981b20a92394c52b02790fc63949316827b04f429283f093171d1c2ff899487e30fc44a0436386c60c7a425c50911dd10162028c968d47262c3514729939a32321f8c52302790dbe16486fe84f30fc45404159a2f2463416d9676827b09e4364884b0e5a28443f58753027a0bfc0ac954d03ca07d40f683c70d86187c1b7822705510e6655e8c8f07323252393c7530e4e1ca4279413d8d9209e43f5813d1097212c99640478fae011a53dce5b163e128473748c39526301c0578aee909714a413cc27912810e4e4618e1284f309e436480030d6642b454082a9026e1da405984a705224564840884b222509e615e8acb0d9210b436586c300062524154962b124e1a0c3408a7b054a09e41c983b886bf07d41af4ad198260cec5ff4acb8d9210b436189b1055258ac4938acb08f229ecb10491b83ce246c0e44acf813e04121c9d31f07252b0e60383a119312af655e8ce5072a32ea55fcac3159e2afc5dd4acf868e0cfc71e4acb924e236c15e4ac38436369c1a68b90957f0d045f84abd87460e74657427984f226e4398836f0641206e64a93bf193d16062c0881a94a715bc75449b189ca138c18647178aea26c211ec23d06191c1e38387170be9205e508832887e30fc41a48816930f1dec5da482b860a53d4186446388c620aa1a2c34519aa32c41a08cf08657339c6768cd515da33cc529898686530cac19494a4928f345c66f8341196d1606a078dc715e50fb62c0894707d9)) (q (ReplayFast.packedGroup 6 0x13a404440e590060222048d21108ca44c2044c089241202448bc830905da1094658409180e646dc12a8429218902268bc803900e646dc30483e51122212403ac25317e501ce03992170c4e0aa41508fdb137e16cc36486e680e70aa414c91dd01ca0aa414c91dd01224314131860305223f747ec82c3107e211c4208853111e240464b80752262022413985d70cc6197c4ff863d0fb21d04039865924160b8c502407581224314154829923ba0a44161883f10a6210448088471016098c3018fdd1fb244c404482730bae198c32f863f0c7a1f643a083470cb2039c03a40918c060aa414c91dd0522098404882d905da45e48988089051208c441f884110a6240413985d70c7e1cec0ba8a0c8123016c154829923ba098404880870c060a447ee8fd9226202241448231107e211c4208853111e240413985d70cc6197c31e89ff0fb21d0432c82e3084e4822072c2892261024601f913122f20c241448f7c80e70b0c41f87f5005e013c5f2848900e652e4a5b80e501c61f64390814b0122244cb4c409191aa0784048850080e7180c131804f00e5281620c920891371cb45054089812a024c44d920c810f021c03c808891371ddc8ee4803884654823d7c1ab023907ce16c8019001a3f6c93d82ed22f207cc0a28a048e7b03bc39e40a381462992121c61d11361fd4401884911fe090c119832f0f5d280651089fd11ee0df2402c949002200644b241cd8c1e27220c2c1cd030a2012498c7c50f9a24c41eb49e9806a3e7411849cf8c0e0bbca6b823293872dbc10d834d1a5926de3f3860d0f0e19e4360898d154926d60e8947b2725037e14f80de92ff1a9cadc415f8836057a49fc0790561243eb4d94509207307c481852b1675240e5fc834918391f7e3368e9c8a7f14fc3ef958c8a7f34543ec8d168847000c29f8423130d172e29485ca91e701e40018ad906923882474d5b306421b842fa43c7878e249a3d5c7ab19ae2d7c19f8cb28a7f000c21589b5034a01e421480030a7e10ac32b95610e9623a4b2182ab0b6616d43b1889c91d3000c2158a6c902f0c244c989028cc3205c15e44f1800613c423c866d1d7114fe21580ef2c861252261c4c3181e346468384c51725130e26185750ad2342c2628d128987302c60a84c50e2d08c601a823080e700bc039443d8cc214fc261929d087909467a98ad304a1128e7268b110946391245fc0110032021a055d0f501564212430c56f2821215649184f4904f01c49948fa0854f27a4621801d054d201600d812c8f93183c1fa47c79b7e34cc6e88da7186e2b3c6e5479794ea1a2a3c7c8bf09e90fbe03c88f31b490e2e270842c854f0a9c1c58c410706313a1c5c38f073637c213ec27d07de0e2c229459d80f2000c554459ba9b2357a2a9c61d0485150e3ca868c825304a465844f98cd21052193c3271c790f6e5bd8c12859b028c16685428743296c2584389980a33a46778cd52cb6243c67341f983f20e245b98bf8872f006c59443279c5a127c7204219843224ea183c30515210bc6051844e859f1d3c32b42cd8aae1142153cd5718420e146a54219ad0e1d1c4db41f180fa34cc27c93411a59060e07485f3048a305a040cda92682374203ccb9f055603bc03c8081127e0b3c0c141c78f9248c203ec2a700f9042e0858c1f072e35520bccc3f265e1a8a094cc9707423012085c3950742312a03cc10b003601e40fa80cd019e04a4077935280fb071c193407980065974085801b02ea05e403c830d0e361a34a93870880f3597403e852b0216006c03c82cd02ea14b4293851900060aac49f8a91100a006c154945103e22c9c3088a5910aa1e44513907f0cfa244493e41f18cae21a450b8453246106d652f830682db1e74005410b82da042c0778195855624fa0b6c59b021605b43e3413b85e25282087c2532389042e2a980c700fa01e40f881ef03da08641548291017a06d443083db14661c6c4bb813b021e1e5c3c781950f020c64085413b827614640bc8977104e13d22a9c0c707660aa40da829101790e2e6a3838b1839092e5a882a5150a57c2088c111049512463de87b514310fbe5a484528497028c2a989c282f308641258179010201f403c813509c22594167c5e5139d05e609a817909c24bfa125c24b0102293c26784e9049605bc296851909c2149c1f78003010201f403c84e7043203bc1558105059e0c344bf82cd00a2124447483da89230c24186848d02161e5421d42cf81de000c040842900f228042398491059e285c4348b04859f03bc0b7821905560414040807d00f22c9c16785e5059a0eca167cb271506000c07085410f8a1efcb24859d27ce0b3c5178b91972233b2500c08108e628020bcc4e902f128be1778a2e96170aac0824add85220aa2549cb0b15262b720cac0a103291daea3d931f05061dac2ac4b9f84322e7607980d105512e663099538972b11dc5274827a9a6209a3e3c7c70551209e11290dd0432132449b8826949b518c52641b5831e06d25c8cceb0ad23012549ca930ada372a487c20311590fe61fc890e840f0fe45c8820716192e4e2b785751a1922fe86e88bf19912e461fc890f17752e3e64e8c9f0ace3292531c4930551285653195ee87c719fc33c83e30db5263ea7c89a12b5a1ce44f748cb919615c44c7490f841e285233ac90f08a11136226855a8683) (q (ReplayFast.packedGroup 6 0x1d741c28c1910fa21e4469886d06ba0acc95d83231a121c7c39a814b11f24f8c34c890f1a09026603c852900fe01ec012813700f2249c07880ef078e041418b831d02da055410480030ff21f841a68091057a0e0c459928f168e220421788770132347c08685630206259c1d880a6821b0d3442c8d110b061042081c00300f21fe4078856312ce1574053c76907b60efc2248d048133000c03c87f90fc208241c1928f10f6242c43e88d310f20d3449380f101de0f1c082815d1a1216bc1aa82bd05b2108c3b98759282226042b1836f01321b14b43409180f2029c0488cd3199a0d345ac409180f205b415e80030ff2249c1e382c5107a04149d3831d116629745a3837d06ea10bc3aa837f075603540818ce319ca33740488c0282070d34a328d1f1a22218460940d596b62db45b28b390ade20e2053c07902da0af449383c7070e0b140538027020604340c58114814f01e415e8927058a000c3fc818f11664e9c053837514ba10bc1bf83ab01aa0ad41a5946517ee2d3c4c28bea856b2efc5e08b41177202463ec809081ab0d241a78ab51c8638dc3e980918ade28ea012c0790a5205b415e892700f601fc15a80270122009406a8387870e0d241a78df6870f2ebc1a58baa81ab009403f80790a52249c15e82b500f605b401380d5280e000c3fc842307820e1c3ec8637069e0d2c751835b176e1d64390845b11f2243435b445b86960d3c34986990d361b7c5c084930816112450f4387804a035429480790ca20354001868d004a0e1c2948079055204dc1c880030ff201fc49382bd056a05b435886df06170c2c1dfc699093e26221c3c00300f214a43fc82a9004a249c15e82b502da01fc5df83870d621b7c34c85230ed20c9c6a7438780060354346430b8a461da2012c0790a52249c15e807f056a01ec0b68027012203540128d1f0616334a048c09105510c2e03c8b6b19c6082449394071a1216bc00187f90fa60af416c8759070e4a3c43e887910f6234c485898106de0264b0e86930d321be41858d0481331f4c04c86970c32525a1b7cd0900f22dac0a586d30da21402012c07f00f214a449382bd056a01ec0b6802701aa00946728079124e501c66d87210b5e0af400187f9055204dc1b78091199a0e440e94091812209dc16287c50f7e56f21b7c0030d261a6437c8cd9061702940dc41d38eb21f64a4b890d12521adc3a3877c804b000c03c85290ff21f6403f8927057a0ad403d816d004e0354a03834d16da2d8c39082a9026e0c2c0e986f90122099c0528b59004a158c213848883a7501c5b185af077e1f14349832105660b145ac8759292e1ecc43c886f04f6074c1ae416d8bca258a06ac0790a520af400182a301aa088c37c40d580f214a415e892701aa17c42f1836e81ab01e429482bd0546000c37c82a900f214a415e82a300fe249c15a807b004e029406a845b0dfe1c64182868507d605b4b15445b80f214a403f8927057a0ad403d8027014a0a8c07883c7013a108c18d845b0f6a01e429482bd0e360a8c1e384230f1622c424484bd07d626f2244c47908c5116e05280a1124e501c15e82b5078e04243c9855f21ba116c5298463801658aa22dc4bd07d626cc4fe443380f2000c44b441d99c2337c66c820b0039090e479891883e727e404e41df8c2205ac2f741c595764b02064c0c908c60d2c2c0416b8cd61d7a0a2c6c70c16000c4a4819707c2192c32a4091803e003c13b87808113016c0208427010d01d616c853c80e7181c01782ef299100b601682f904c622f202ac073236e484404492170c06095c02a8075218a00bc026913101ce513c4b488070d664a6c0ef83f280eb071403a408580ba10740424075a2624844044921700e646dc12b861d00aa180c7ed80910c7a053c4839209109201040a692cb05120a348ee92010cde29dc9b3807522f205ac0f98427010902463598091028a4834336824324120f9630984730d15090e03991b70112485c30e82570c064844171846527fa221c4448289253624048ee931d0cee0cbc41d41458112485c908809105da45e403991b704ae187493d86031fb6116c0a2920905c64ff4443888905121fd448091dd08664c743378a7726ce482c1a3832f02d612220a2c09105da13a48bc409180e646dc044921704ae180c90892cb108e223c17192090c26109c27094cd099e485423984e9242648340e5917880ab01cc8db8089242e187412b860324220384048920b00aa05140e292cb107e211c42087f5111e2404898840308660b8c31e847b241a482424d84732bba1fdc8ee4145828a071601a9130828b0b641f28089242e4844048920b00e646dc02a807901c2095c3018fdb01de03c4898927b05da090c8bc8433007e16e40818145241a071490a8467108647744c180a50ccd0f9604492170122482c03991b700aa038430e82570c06431401780712176201c406929b120e4eac1978fa0812302441f29208812301cc8db92110c7e0244862463fa422022490b8073236e095c30e80790c0644c423282e32cee2224480931d068e0cbc244c4211736398419043e580f213a425e91790072038403991b70112485c30e8257218a0134139c071100e4a6c56e824081cb11940738ab6812302441398ab6811301cc8db80e5218a013412a921101124824304809125de09ce07391308113) (ReplayFast.packedGroup 6 0x11dc8d584732332025423e84cf234e14dc21b88a71146227c42487fb112a05341198be3167e0a24593805522d23a0c8b74327949e0c2e185842723190c2e00f82d7235a180c130842123260c2c9c095108617468416b91ad0c06241444782e322190b96482888f28d10b5e36482cb88460ac2139c02f234245a412e861d009a4434073827284a307dc128402181ce008215ad55708f10ace115853284df1d5c2b39356849707bc0f381c884574aec47b940683d30dfc17281d7839e240a01dc8930fea013c23e803b080501865a88a8500c2092a0e9c6810ec213ca0dbc4871905063e9af832082b7056c18f418d8a7615c4598418b85620aa435382a483031f343dc87c50d8216c209fc13f030236b469b83831b4106063b982d707220e746c9417f82fe34642b58cf882ff15942e3416d8ea21d2c2d8411582fe007c03c800301020244a7c83d70a5204540c08523109a031c0dc8515273e43740c68b9902da062a0c6c01f00f213d4565842c822b04542948079026d045604096110a520f5c0d9800302fe01e4493962b0ff2148caf08769022a12940698851263e03a208ac0791696000c3fc8769003a58ac25282a70dbe04520c5caf30456270a0c0c01f012214540bf800300f602042948079109a031c0c084f50f1e011486e81d11992029c3c182ca8303134c1d18a3482ff0fa4342859f08f2020404885290036007c001807b0cda1a2c28a842d030205fc9af806728de110c3ed80790579060600f866d245214a403c801b153a249a0bfc01f00061bac3458631149505b62748445164e2a4a0aad26721de14f49214147a49229f4927411580f204349df8768821b01e4001841d16b501de294807900ee0a8c15e4077803e07a428a85290f2a1e34040800313de01dc11081f7021a184c1f484e91342263c400831914020c241d9410d80ee088400f81e913de0244294852300f2000c21692950136282452b83191fd2144416c810d16fe58ac3b484a50ff1043603c80031ada58ac3b487f9026e12943d24077803e07a49148515012214a43ca878d010201e4001810d085a19a44d182150df2045427a8aad00ed0456477831f06c2437498f855e821b000c1f48b990df102fe91887472465029e18680a6812302443db87e5003e48a403c800325625a4a048c0bf0121040e15584ac817f007c0f4808107d211e405f860b000614a41e595b10eca4c7c37c40d58622233205fc725046e13b4001852907950206040859f0123000c2e54081803e0e2c00180910b46165403c879d0a52026400d859f0b12158c28a84e526be02fc2f0964f164e086c3e389c307de02040dc86932cf62c8a040c7c70f3a158ca959027264603a422984a5010102fe00187968133167c00f8003013202fc33781a5071502fe00180910f3a006c05f88570df102fe04c801f0715026604c84e5083e1e7400f852900f2029e8568b2707fa2d5204cc79d1361024621d859f134101fe01a828929c901ee33683e4804b148c68b401f80f214a400f80a70dbe00941a7807f0a4601e400187f90ed20c9c2b0402580f603bc01296490132009403c8003116614a409b8423003e1fe403f8bbf0122148c21940918c6e231a03fc0790a5201fc07880ef00f6007c1a5834900061fe40128091014e1b7c1aa93430615029e077807b004a592404cc4210929007e03c807f00f603bc0788529004a02440b682bd00061fe449383c701322d6c00f8b630e6e4aec0ae88150566041449b817b122e2d9459c875d070a3064a16835c803f000c03c85290ff202645b587d916b601fc03d80ef01e20094048816d124e0f1c2d7872105520a6412381370706007c0138155111636dc59c8b6518321d74076888101aa58ac478859912b61da200fcb5b07062dac00f8b39161e10bc0538b6d03a61a645b0844927aa2d947fd962a814f0af49da83b10ed229e45ab401f803e2dac3ec8b5b0406306443c80a716c2124c22486b116ca03b4b1540a796b60e0c5b587d907821a6445688f92c561d744528b64813301e429481370a52026403c807f00f603bc0788025012205b415e80a706fe0e3c1378c02814f01e415485290132338c03f807b01de03c4012809100061fe405381d7041607fc3b48c03276a3394210851b28a2336c66c87210d32074a053c02500f2000c45985290ff2026467187d900fe01ec07780f101220f040b68927014e051c0aa815d06be336c2d78721017e58ac452844319ba33640c0875d0d324b3c47e88d5290e11fc32c40bf8a5202646718079124e029c0ae8cdb0e4216bc0128003116605b403f835f085e055403d80ef01e202443fc80bf19ba112466c841d0d32160c0e98ce4817f338c3ec81810eba148c3b484a50aca28e2053c079055214a404c807f00f603bc078802501220d540b683c7020a05ec0c6891719ba300c053962b016a15b40db882911b21084a288b86814f026403c852902da01ec03f80f101de0f1c08289171806063466e8ce3004a024405384f70a4605fc3b440a780f201fc03d80ef01e214a40128091013205b41e38105031a33743ae891718060af449395730552338c1e080030ff2336c39085230ed202fc42f8ce519b2514424986850881026603c807f00f603bc0788529004a02441e0816d00061fe4493834d0fc202640bd81ed031a245c6888c130b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x8e13b9684800b029c082868d0cde1bc4154829902ba001401180d509a606443b540d5a15a2e3c4d38a990e2e2e4c607402389a648a4053868d18ee184c23c82a92d0a09dc002815d00f204145a584550bfa19bc37882990522005407082230ed6555c0db85dd08f6095414080d504ba548c0a98b8f134e008c29487db12a20ef44f040d5847e436c86a8f4104ae2e3c4d390c706c2035485f423f8c3a0f7c4438889253622ec2578a1504b608fa140c28120f242948578327880200dc44888490a3d0a0623d84550446054c011828104c62e3c4d387db077a46e2140d447111222ec2578a15067e14f212ac255222e475c8e291d308021b4c1e688871122222434a884911761214257961d1429095612a90d921fe43dc84383cd29761b4c44388910d2a2124242961d142a38fc8568c0e84ab1ec4928924b1e8209545c789a7243e0d8406a9206800b029c346845518ee184c33786f105520a64148815d01c20a04002915f249a475407290fa800b42ac1a58327222a470c19a8004869742ac86b93fd066b59dc4d38aaf109d0c9e026952307e622dc8a24281a39a499c921952321dd07364d38903073e3292053c4e50d1a00540ae82a9053231dc3098105053a14bc140866f0de201e40e68529123a029a0e6c2a909ca00540ae82990d1a31dc3098105053a14bc140866f0de201e448e84e516960c342c3807d2c8a0732140c4550cde1bc403c801f2ac209cc06284e5123a06ec03e854d0501041634685930d1a31dc309952705520a7406883c902ba0054b428277157202b410e80790446007cb4685131dba05c444e8193020a07ec135881705790ad62d992b0850313944fb807d164e2dc20f9c5950a65061e37e88dd0a6505763378215050205740c394132d1e0ebc272932082bb0a042d181f301a201e414094c1276a085400a866f064e1e3453b810502ba01dc299829d145507ce14080d100f2530410a866f056a0c9c53b83af020a03140f9850d053a27ba193c2150cde516a15ac5a3050319bc14082b50d1a29dc2d0821501a203cc1e48691042a007c0fd9326856b0854337868d0b42516a140c68d18ee168433b861308f1005600a801f1b02184403c866f044654e49b394c118ee1c343cc87870f220c2c4fe866912ba0a0414e83350e650a061408dd309ce0ad2185d4c1131a1b8414e8b44802b19bc111830b0de253043c3879107c200544df430b8616184463b870d0f221e1ca9c94c100f219bc111898d02120cd44fe862d14961cca185c29d05510b963d5962b145a1ad2171c9a125b6215c0dc42c38c2601ec35442b785d659da139c01f0006589c001801f00f22f241a48c44849b084c4b242298c2608a211bd081051242d2118c58b22ad073667581fd19e6422c66a4159805e00e484b40f58c06182492240b98a5a022a038cb01015e30c202ec7e90b6a1732002c6010009015e0b687c0802300448c6805d2342015c18580f480af00448c691a10c12427c12f80572cee2c9c16d8055221a039c072884322d245bc14c886480af00448c684652219004602b84252342015c307805d017201c4008845500ae0b5c84f804f02b2466401d910c82b311cc008414da5ba22e2008c05705ae427c038805d002201340e6916880e3015c16b909f0c1e017412a89c922d1004602b82d7213e44340ac860f07ea0044938805d00e2201c4048853108205342e885d5046257d416c823722de136c98c82b706aa01544d082d4846f015c307805d2a7108c602e82892a7245ba0a6c05d04620a245cc916e817329bc8c940578172427c18580b9213e293c8d0814d00ae46620a6c05d00f502e602e80b900f6466205cd1ad029a0b0c423881104e6443421780b92341056607391a0829b46b4139910d051229ac8b7403b812a00ac073803b2ac5001697780051065017688686c9235a017484f86b304e646840738ac7232618c40ac405d80060b5c8d6823700ba016c8c9916905c6095c0a64237861608dc8c9824d05c508de185832700060b9411b918d029b05348d042378d660b5c8d68ac9046d0c9e16b91ad04ae08de11b916885cb1154886832723410b8e8c682d7235a180c35982e305ca5442171c2d704c246b207ac2d7235a0b8c22a94bb1122204c15880e1221a01fc8b7805723320294a9b916904ae03d2171c2e30b7e1a349da83f122190b8e16b91ad01e244342328d61051a1a348c387950f3a1734130968a846f18c488691a102b308dc0ac91ac849b010404342379efe1b2437392b1049a16ca0acc23704c2056211bc289013645ba0acc6030462211c408888f05c6463405c847302b102e68cc8b25069602e4073909e82b3184c110816b0cda01ec36588da81eb08dc139909f061603d41938d6105120a348b79187149e4c7c1b08158864f1194527918c81eb09cc84f830b08aa0c9c07080792c6245bc98f81bb0e5d015e217834b22d210bc88682d7235a095c1858c97051245bc337936701ea021c02e805707f6464a07ad10d05ae46b412b830b192e0a348c3828922de10bc22a800d001e010407a918d08f233a4564879d08fa1acca93841323250d2e8cc830b00b6123c043894b001e464ca9b910d08fa45bc1448d62864f05348c684552cee4ff48868289051a45bc8c3931f06c20b6c02a414d864e120488682d7235a464c22a8603006a) (ReplayFast.packedGroup 6 0xaac0cb420185560ce20fdc2ab04d5078615581fa83330aac0cc4109855604220d3c2a12d05067e01f8fc3003e35420b2c2ab1445053e836815e82370bbc00840e5848e0aa2071ca8f1206035e379859a8143000c121409981ae04b2035c2ab0b6500ee3de811a805724440018f8480430aac0ef85c4802b00ac0108455002a4244527836c80570054848842722f60d8c010c2ab01c646143019101006a008404c803b22f601ac1f393fd2cee221c1448b2705b64a6c8b58611092245c463b86e10f2227f405b802a807700ec1f480208133038c13091848077038c8c2826100764404071918501c20014b18916a80d745ec880803501c646143599181029e4ff46be861b051245948be809b22d500ee01091012b6a2922015c61522ca19a40c4917d065e1632010c02101c6461400a909104c200ac0e79101003e2a02015c021002a4244015842722f500ae071918504c244049fe967705122c9c8b5866f129d0086071918504c2339a00ad10101ca184c071918504c6180c035918101ce00548b58aa10512119c12a8be50976460c336807b045245f48b286cb0f16057a00ac0990022038c072802b002a115412a8b990cee1acc14c8020802b0264008918101ce038c8c280e504c602848bf803b22fa0054071802b0d66026c01040a1800a11cc5774099a302039c071918501ca184c1318603005601ac04c8aa1014245f4aa2803b0d6601ec8bf4099a302119c12a80990451028615580e3230a02848b289690d66124463b82010f2219a44fe40a18cde006ca9b8631125a02842fa8a2106f10396071918504c6180c035917b2302039c072846525de4594550804f013645f2071d1812202038c8bd846505ae424407382ab01c642448bd86c904be0aa414885cf22ca1b9c15082b481c7109427380110c0e10a484886130d9227248b2804d09de440431a8f5d1ebe13848c181cf061a2c9c61894831b6a4b1c0cf81a702ca039c07181e112261ae21b6d17b06c74604232910086bf0bb4880410b821634bc6d1839b18610d7600f9228869707b41b1433582ce1eba011c02315c21ca20c4c601146d03fe0f7818901fd0c6e1528a8525e10c2e3a382651f410c1e001807916d10bf66ed81b8835b0bf40d681ab22790bf64079234854f0e841544281a8a20aa20d4c1ad0352458213bc01f01050976576849d19d1095e0278826804344048c291810042459212aca3d230100ee027803a847f007c7f4422385fa5532103c30f1151080ea5a800700dd08063cd830a81031e64040410d8bd60432082c7c302090216020808483fb017c59e41cd840e16ec1fc41bb803e2e820c8c42325450016001800482fb139c384415f8442236a0aec6f50779054e3408a42821b178c26341058dd20dc206ac4a9093a395a053c2050ae602d474d84b481331e6c3cc9182812336cc6d78869094229c202ec8c312062cdc573402383fe08041018ad6802b0ac4002c0052732008c154829900f205f4002802305520a6414e8015003e017404c80c700ee06ca02ec3c913de045419083068047008c00282a9053a0f240ae801500f20384337826704461f9402e85990d0a1c4c5a5899b138e042431286490eaa1d940b88541054e04349df8c0f1a2a279c668405d800a008c154829902ba017450f85830a525a2c416405d8a520e22011c00505520f2414e829900460174048878d014e057403c866f044642b40d289af0b32261c5a58171054e18e2053c2a907920a7414c800500461d9402e80918b6642b202ec005002a0174048865680d3127c6ef405d8552008c06a4027954e249a011c00505520a741e480790cde007cab080f12d1a03143b280230f3a1e5453b89ef12ce1cf40fd815f13e9008e03c801f05525584062968d01e2108c0028299053a03441e4815d002a008c0dd80270e7a07ec99780870082017403486cd03a22caa034c89b13d501763f4805d06361b32013c01500f2007c1549561018a05741e480f12d1a008c0dd829906da1982011c22300d22752002c2a905320f240ae801500f219bc11186f1000a007cab080f12d1a0314011802702a61532013c22314ee09ac48e402380f20aa4002801f2d1a03c4ab080a7020a1a341e4815d002a099c0c881fd0046009a0c8c0c504460dfc0a9c07d032201a6182836d04d5008e03c8b4b00d10016053815d00f20aa40828b4b0d1a19bc3788299002a099c00280232156009c0c8806980d207340a98b4b26821f8468c8c0f211639ec68687bb19a107364aa8d0683230dfc186807c80d301e45a5806902a704346728cdf04de4f4466e4069a6821f849dd8d19181e2d9c43e908b1cf650440a588d31a1a33443d38c5e804f3284a8b963680470014053815d0552041463b86132a4e1a3433786f10532034411180232d0a09dc0a993d128f6011491490ad096e01e45a5810d1936130c3dd84c9134e009c03483f7081e14a429f8a03251e574427e4153855231dc30980a70d1a5a1413b800502ba01e40828b4b2a4e10ec14e80d1002a17740a98b8f09ea269c25b84c309ee052c2658019113a12541fb841509fe14a446b853f11064a3c4974153855219bc37880d5853242b2011c1050cde1bc4154829902ba0354154866f0de20a64a2980a702ba01e41548105169631dc309868d004603149e4810d039a4efc68a95a71a01)) (q (ReplayFast.packedGroup 6 0x8a0c7d2bb082e18b40c741fb88be274a072c0e5030a000c4a481fb044a0dc43968328844b03940c280031292193a0fdc3b10d920c4a0c2c0e50a5206141d8872e830b03940fd8185138907ee3868a0b0b4606ca0c2c9590d0a19f434180e50e1a00140c289c70822590c4e486f8830b07ec0728221044a006c50883b10d3d039616385a3030a252449382a905620b9435386db250a0392172c18d03650616493818d030a0b1e1d882bc830b168c0d981850583003400b870f0e55061610a8185039d076e35387e703b61b6a0eacb8503bd03f662681d518b614a463840218c9a1a943f5943d05521c0c2498409004222ac3de872d0452108407e42af8d561abc14880bd128a283c308897e8557007460442a78ae23432037c60700dd00e601c88eb108e208c41f88c505f222f4957856f2569046e176811a85371c2c38087e314550a5e3b280c706f50a5614d8ae2851f1834121865284db07dc971424d863218bc127801906710396072832483834914907926724c6290492d418d8f361e6427581ce82ab0a4405e87e2828f1e1c3c883ef0795000600092ce8267000432c413180021af2052c001106d023e19e852d0265008e011866d0006023c22782f115ca0aaa047c02308420a02011c2290cda1a3c0988b85288a02a4361842d01b2019c36580450046023c1ba854b260a148c2d3852b07560af2047c0d90a12282439c848b05ca070c1de84e5132501164d483b2804719b40018229004601144a48131085a03640339445011e141424c86750892190a047c2290cda008c05484f48047000c4a486c3045219b4098842d01b2019c5c286cb049a02a4269826d00464df40e0808f0a16101c5728b0a811f07040338949082e122c1608b0b0d8a04b40a0831728f602940478597157e232c19f818c811f2cbc04787671c660b9a047cad502a9008e13682290cda04c4054837f077a0ee401182d905f651eca95837d0eaa148c0478b2f051e35b40a3428fa8224d5c6298b0d1ab238f44188e3484db19b4136424d845219b4098842d170a02a429885212bc6122c126838904db4a0c1698a7702b909366f28045049a0ef41dc891d0612264c1b283c4828b1b0c0a2828104d9043e26a810e84db05144cb8003129219b43c683df089e2b9400b8383031506961fa80d8828b19fc00189490cda0e8446e878d171a0f7c3ce929507c2272c24581452a56062a0a2c79d0f1a19fc00189490cda0e8446e8b8d07be0f844e5947b054d02a630880a882470e741c940fd87060362051c2ed02ce048a000c0a3028a0002051c0fd0146134414a40a381fa138c0d284bf1192238c1ee82af0b5a16ac0519585058d08d614682f30469069607e84e70785051627580fd851e051413683c30c0a0abc01b80fd09660a5c14a866d034a11d4163831d0ee60c9c1ad860b12e2060443f86470d8e040c2fa41a5806e12cc14a860501fa0a5c3368401034a04c432387e710e61b04081426d828a0a3c2d6842508320d6c13688e111321fec2748001255e133c14a414585fe051414782af052e0f0c30280fc85ff051414782af052e0bfc27082c685ff16b42d5846105fe3f520a2c28f0b5e16ac33682af076e0f0c309807b08e608a449e86a107ea1f9c1d2800d001e004c0a2821f2a5a0d6c2c486a504c60e145c696bf1a0d0ede1db840186b60c9c16380370802211428f44018ff63e042668294876f19b4378866d0ee60c7416384750d92069218ec5ad0b561004234968085ff228c3fd88e51f0215ec14a81ab09ba000217ec60508de4acc44485d9253d028e15782c708d20f0a04fc09f01450b9618e80d883f701e420a801f2ac25a3421185e5042a000c17e8a4f05ca0edc336928303f65a3c34642e5884601e400182e50d190bf620a801f00f2032c20a8079003e110439689a5007e25cc020800d2ac20bf4b2485a1113a26ac0b842fd80f2007c39689a5007e107421182ff07f24bfc139847505f9110620a8079003e4cb220ec7ed2b55105610a8b9c88272f3c1a48e1887e301e40018de300f2000c1a48331174904961098079024a2012087c3f1021d08e611c800a8823085400f8b9c80e301c45808da31b6a2ac46d7440f8b322562201cc75005e31e21fed58b07fa1d1c144955523ed0ff6144955523e90fee0ca89cd0a890fc61f883fd003e0fea1fec3f904c20ff421083f1081e514429587ff2a5a094c8e584032391103e13083f108221ffca11859113ca103a208c52b07f9103e2c88fa8880711f45e883491c350ff61f883fb955658ea1f8c45509aa043c1f8846507f1043e130810e87f3094c13091ce87e3094c1309116855706543ff40ff855603fa15ac2ab056905b6155816c80af0aac02b40a38556028a04ec2ab01390fbe15589b6828b0aac0a241df8556077a1f3c2ab09f10f96155884a87c30aac47743df8556291211cc2ab04710f2e15583ca879b0aac50941c38556070a1e4c2ab09210f1e155867087830aac4f643bf855619ca1d9c2ab13e50d0e1558342875f0aac32243a1855627ba1c8c2ab11610e2e1558a5485830aac1604389855627021c3c2ab09ad0e161558a5087070aac51240b7855602da1bcc2ab0cd10dd6155861e86e30aac30b436f855617ba1b6c2ab0b6d0d8e15585b486730aac2a3426b855613ea12ac2ab0895090e15583e0832f) (q (ReplayFast.packedGroup 6 0x133c2708b7f005a23042e383fe815313a40ee852300f61b2433c86c3056a0b3c6f582450f3202a2167c6b313e20f7c1678b7f07f2291ca4c42cf86fe25ba15ac1dd0a4601ec36482b506fe29ac1fc896e856b1b2435989f10c9e37ac3e541f3839e060a054c0a9031a07ca122c0e9048a34c20eec613299a01ec364806d16fe339a03dc07b056225f430995ad17321be416781dd29f205ac15a8b7e859f007c52741dd85621a344be89a105860aa4068807919f6326466b8cf516be1a6410482cf058e2464b1e801f03b90b3e1bf879d122a259c48c42ad970a27f2153d4d100150a761b48a10850b1c2c5c14277807a00d48a1426f8fca1c4c084425b8916298a11dc7eb0e4d066e03e83bd033508d60b88272845f19b434782e50d15015e3648056843f1d243a6834083e717cc07e41e38e5a1caa0ebc5bf1d8e3e120decb352ce612520d6d687050e0a348914129996204a471580148353045c2b181ab03ad068e2a6819b19da11e422a81a3165a06b40458b5d01c2000c139820b0a8210fc1eb8ceb04de33ca0d1c19b0036068c22a84790cda18442a681a9132a32fc0d691392462486c5b88037238e0cbc0c441ad80f212ac467945110e106a62a686110cda115404580e1000600140d482730a821f1435688e9265906a689c92312c6247920d1c19b0346022c001854d19ce5a2c70441a3833601e42a68a891c12339a0cdc19b034610a426784e909ce109c5ca893d0352001409d8197161104ee00a8525164e0c34697968702762df20d4c19b0346109c5ca84e9039e139c593830d00e301c4697419b834610a42138b9509d2133c2738a4f127a184c020801b000619ec36585f7164e0c340cd87270122149ca9788fb1b21068e213893d14c5066e00a82ed13ad065e1399492810b08ec042411d84c248c2082c81d11d503de27380f7227a098427586e481ef10ac214913303361824211808b02c205d40bb816f002a0d7c0d1913f10ba14b410d8bdf0e8a041457488eb296a59dc293884701ee32dc411897b0239041612988672222449c31381fd05a204140cb41a38d920b3a0cdc423011605d42d289ba82ff218c94d831104b63e6c003855282c709dc0434151a76a33b20a6c255016d04ae31386c9084a590204ec36d26ce0274062829d06e62c2a090c6c30db5039e2cf80e70102047e03c932c81cf047c1b1878b0f26020407380790006035439b81f28217042c54f411f8f161e4c04080e700f2000c3ce87990ac61a4c4a282a309ca0544593821b164659ec2ca8abe81cf000c30595ad01490356346872d0686226a064d69f0a0502c69408309043502ae97f9332814b01ac1218654814304ac0e4406d899e138403d80a1014a00ac2938525282a078c055802b26fa55c4001808b04ba03240368b17163a2b8c3ee80ed15f501b624e8c5d1ca62f14058856d00da4212064ce0d093a2c1a055c44d001e5ad2052c07b09c2133c0068ec70d4a12540f780a5011a08a2052c07b001a3b1c35281c4814301ec27084cf001a0fac05092cd1d8e1a940f781c5000625240468b850299028603d85230a52000c0644097a106422401c907680f7003403d8097055a0a1203dc097001a01ecafb80a0812f138400685270a4a148c04b939d0f7205c4ab880a51c2a39c41a68bca814b126c5e28e0d069a396204bc00d055a148c04b80d51626126c58d40978a46128a024c17f19ee0a9c689402da33a49848779267131649a2009c5811d8e1dd2006c4e10832184c1fa800d002600b449280490d96150a024c3e70a120dd44d081bc805b025c20c861307ea003c27484d524e20c7426784e7005a0124052860705ea22843bc82f7123e22f4424848520ee098c88540a5802206a407d82f30242208442280a50156161411a8535043e497a055d08904c6458a052c2f3291e4b2c14691628093139c20c84e9063a135404b84cf005a073c00a80fb009244fc91c90d10356180c13180fd1f0e119c1224049863a154401c402d8c260fd400780ab005a2c5417982f5002100b693883f7005a00542a79237246a03ec47588bd0da6181c41f8845296a231448492af098214e43ab94870e864c2c468402d805a0044937916101f62bd2016d27107ee181c02480fb005a3c04410915f108a31d2024c6d3221246a4146822e805b1b4c1e980fb256a533c0cd811f035a068c79f8b8902c631d4016883f074e2314a5692af098214d4a43821f11ae454402480a4812f133c04b841909d2468c27384d50c260fd4055831d172e49aa04bc4d5063a13a42678097220e45745cb9082812f13a426a831d099e139c04b846724c64994876919b05f23fbc42388230669025e20c861307ea003c26a831d09d2133c2738097234a49b487b81ab05f203f40e792631002039c57e8b0315360eac0624097812e10641328ce6812f106430983f5001e135418e84e9099e139c84c90f903560be430180fd039e2494988821f21ce025c4a58b20812f3e1c4f480f905124304aaa90b68093012404b8eb2863b106430786250f921954006851729610b4618c82d086271a34a93843b12e90bfe4d394e685f70d9422b42f183de246a05cc0b907921a243c881088173000c34186cb071614a405c42e7800a29a203ac2e700ea120a173c79b0d861b2c03a838a85cb1b2c0a242c7800a03a2112c4f310e6) (ReplayFast.packedGroup 6 0xc044b98993106a060a05cc0790a6613d4abf85050525005615880791f86010402d9649033e004c34694f901ce4cdc06a850707420052030c0791f860104078805b2c92067c07780050552004c11a8273252a248c030894b257619b411384f50a5e409a05bc2b1000a01e400980b700b63f0c0cf9649008202e411a82732d16248c29784f481730ac403c8013000a02dc7e1804101e2016cb24819f2d1a558407782a9150602e406280d5113603741cc813c81bb0c341848993044e25cc0df889d10aa05c2062c533014e0af495d80dd061902e60cf8291017a28fc99b85df0bd6549c4e3823d057902de15880790df2251429980a7280e4d22054c3650611007600e80791512051202ac3872c8629b43a583a08053004416e8054802b0c3415e40138026149c00980150152139cb44808b000600a2054c79912ce50d200ac5230027139c00980150f4200a62718312802b004c3c88787002a10ac14740158f3606343cc8013002a1844273802905520274ab0808b0e3600140778a85152a0a9418d8197113a068c15783f92afe51ec0fc409d803e0ac2014c93f002700543648029002614ac04e8799013e1344a9e8160813b000c01480130a561b2400a861109ce138c34780c5021e19ac337800b1512134412282311931004e014800312921b2400a861109ce022c361842109c6083c087874900260f8c38d8d9080271844377868f09a219b4460800b002602a2014c00312921b2400a86110cf600a404586cb0d86108412a81d311ba02da014c6c30a5a000c295857d117e00a44a4867b0c2200544ca816f02ee05d434184d10d960e2c00189490d96076423a868310e20274180876b1d4a51ec44695e4813b12c4a28862d013900a62738932802b00a405c8527002900a6308805b002a00a403c852b034a14b49d640b9802a14ac00a80790442139c0d280b909c61b2c18940b981ee005403c857d034a016c043861100524e5c11084e709c614640be831308f22d442f4862f03ee02e406f889c81ef005403c81a500b618440148155272e088427386ef09c62e1415693e3049e05ac21a822b11ee134403085590016075c0e08261015102e621f94510ee209fc1244029844217ac0c9824e802b069c27180290f221e6c3c3814d002a0dbc102402989c60884273831309c6069c9cb80030d96022c12a8421002a00a40118529016f0aa40a989268053138c001808b0052139c0d3822108f22e140ef962a802b069c00f87ff2a6e067c9cb805b0052005405b82d1069e0cdc11c82211a7e35c40ed81d4816f073c273805d193203dc05b911a802b069c273861108f2005433681eb017102de0e78ac32ced00a600f87ff09ce184422a800b0cda54b43ef814f0d1d00560cf81cf09ce007c18186e105b2016c0b180290ffe54dc9cb82210c22115405b84790cda10d434486150d66084400a9677223628a4481401589ce005407b81a9035a25b422c421185b2139c108801501ee06a411cc261035908460e782d904c206b44818fa9145106a60d4877a83b708843c8878704da076c15842058f0e016c3c8838303ee1e6c3cc8611034a000c03c8931273a0aca0d2c05b0f0e1e441c181f70f36006c308808b1546064e2f886e114fd058630881a502c2064c001874d0e920efa0d2c4eb09c6043c527870d0e3606343cd81a501162a240bb816f0be608e407e41a580f227ac6c8419389c6043c527804902c2000cb4594d1140e0b641ea4161821e012427584e309a2293c0458a8902c24674176924324c23e448ce4145950632c4186897701bb0dfc1fe881a818b000c087808b013e54a4308852d000619b42be8451011605d42f38003014e0174544958a813f19fc04f952d171619b433f809f08a21d8ca9680c501ba03642708144813f000c007809f034903760c9819501ba5674117837a828b000c0a240df92921ef42ab81d301be06520ecc255086905163b186a51b3e051422387e702122524383862d0e2212520a2c7e7028a1e7a0b4cb331605007600e85271a2d009600e8024814f0be400ec16905ee328c05385bb03b2346c0b48c13040a08442b1857307b633f49e4801d1a0908462dd81d90a7e346c0b48c13040a084447a85c28423220ca4e8ce2814f334c0ec8d1b02d2304c6518211014e33f2108c1691826334c651838f03b2346c4ee859f19c64fbc440887719e20fa410887a31a0a127c4b0421182d216ec68883db10b210bc23c41d980062bdc0b48c1319461a0c67e84a70ae625346714169847e346c0018af7063a129c67e8311047e346c0018af7063a128468284a719fa338c1088ca304f622040b488f11a22159c0ec431d99c6328c18e8326847f1acc1588ce3194608fc1928327a77a347a192c079030908fe0018d1b093e33c411f8d04863b338c4af821b19460e549df42f985f2345a188c6831a3d0be62918cf085ef33c42918c1319c6347c68b8a03073e4d0217ad6bd196107860f0816285e70e9c10285752ce21ea493f42e587364efa168cbc30a5258aa0a7c7e705521c0c210814f01b10b3e39687150b890ad60279482848b33e467f80490aea4c4407e415582aa592a107c6c30d920dd4319816a80f701b403d41dd8be6073c074890280f7139c03d40a995de33e467f804919ee083c3ab83ac80f713a403d81dd0152184c34786c909aa)))) (q (q (ReplayFast.packedGroup 6 0x92402f81bc807f11f421b402785623384013852319dd009e0138c111a2a00fc9538d1c807f34540138c1100f2598c9a080490ad233ec68787f90ec600fc4ed88df0e1a1f94294871300aa1d4a01fc02718220c1c1048563007e3454b309340807f164c2ca857f19f63474687839f28b1009e01380630d19009e4ed85a1004e06ec6774027842a07bc06680cf025a0722012c5e10be219b4530401d96fe2724853401980d6007c00c83e9085a0014001801d0c6218a437c401d803e0064063835d07d214a4002801d01021a1433e803f072e006c38385fb0bea04540d986ed0faa134c0da80c0803b007c00c806b07d210b428a89a3042a031c1ae85290a46001400187a1004e0ee41de817d004a1efc3b7801d09ca04bc0a1847916ee102c00b8300804b0ee400187f100f22b341e2802505423d4a013c0030f4210ec00f801900d60fa42168515134608540f380c70a52148c00280790552009c37182a126be11d421a869d00ca029cb3382ff0431019659781b7149a254431b81ac804f000c21d800500f22a143c282a5082e1a243e287bf058218441bd80dc8033032400180d700d6007c2168611000a0f2434694f913420aec1a187df0d1656b41b787910f361aa40328a090a12009c18f84170e36006414b82d481af139c064c0030d1a14a44d0801f000a01e406b80c7245203249918115064603764158d9080d7037403587910f0e090c00192e080d7037c06e801f00d6020491481b30a52045419180c081bf035c06e406b81ba0a8c30580df0c9201ac3de83c081bf0374151800500064ac437c40dd8c16000ca938181287601ac96f40d7803e031c01f40d58c4a4d52064c0e70365030603c8d90816f098412f9086811b356c49f87fc80c31ed43dc806a80530bbc014405b801610b2024c0610092016c031c07900ed016e030804901ca0184024856312a6158c0248061042604d43e8812505520ac435387e7276a09ac02d852b150e02da02dc0610092158c09a93db1bca158c1548291017a0bc4158805b148e062a02dc56306ce4f6a024c0490ae2016c031852919d9018e024857100b633b4024857100b614ac3b4405b80c60ac4a2480608093016c031806108aa012457c8d19094e4e0468e808d16da33941a686c9067e0fb405382cf197502363bf837f1531018e0018a8a80c3010c134852300c215dc6024061808609a402dc52319e5010e02d80430182158c031808d0ec6115415887e700c21e7c46f871b128d01864ec87e70ec619fc33c822f00c24e7c15486c30bea07bc53b81f70549023603c8b6703fe000c68a845519be327cb2f93c3016a21f444088d3105e22bc046817b0362045c08c8cb70e360a8c06a80a7019254f427a842f07ba01b423640d58ec61f9420d81fa811b000c68a93c310fa234c03c8b670ec6023425b84c50192341c053814b11be00fcb4585010f5a4ffa064c4b7098a51b468340c18a4633542938b5d0a4a0d34053405b8086303c2918c04808715cc02180d50ec6016c602867f0cf226441ba85290e622b4202dcb3908aa304425280c1180a2af46028c11041626440a582ab003e268402d82e3184610b43d6832c818330442528b390416115456f8c0500ba04e40608c0917f61454605814b135a1eb406440d58ae614ac60240c58842036205cc20d163102de1708cb081631f9414240a985be05fa01dc7b50075027654680d6811717fc1854087878e0b32041c79b158101de001818480c317e4086405b80060b0a02cc56303d100fe3cd8076804f17c41f240158dae10f2009c22102ad002e0058015002605d40cf86c3055200fc00f84df0f0219bc3ff82830a5205d400f803f010601640cf8025804e0af2009c00b0a56002c00f8013002a10ac21082a90e06016c3ff8529004a148c15482bd124e04dc3b4830d06120b240a9940f07f9016e0058421002a004c15486c3003e252421584270a5214ac02d829f057a249c1868309048e0f7c4c982c9062e070c0a9822508c5016e005801f0a56148c2948421002a0aa4381842b07f209e436f84a10ed100761de80a90771005604e800b85ae002c00a8003011605bc0ba857d0d961b0c15480130a4e14b402d80611cc6054c087801c80c30054001808b0a5a18aa02dc291017a17c42f18201132a25dc548400b802a000c04582a9053e002c1fd8563032a016c04386c30d96004c022857d02de05dc0ba852700c24cdc1c185eb0c5e1e2c1b5848d024e2c9c085406185520a7c14880bd048e048403082bf037e1684186802b003a04fc08e406193260d12005c0150006022c154829f032a1b0c02d86cb002601142fb817702ea22fc27a892328a2040c2e6851901fe132c088832b0aaa1524005824d005603f44bb80b1150605a4ac540158552004c1588079000a03c40779561002a02dc02d8fc3033e5924020806112ce173434695270f6a4cdc27a892302e222744b98549106a089c0bc813a80c30ac400a80e70b92018205bc015056203c400286f90f7217340738061a79a1a3200ac2b1000a0aa405b801507f22a141394015856201e4009819f00c22a0c00a80b901ce549c99b85a113260ef416381f081730054158806100f23f0c020805b2c92067cab082a9052202f40098479017226a427a80c504de549c99b40c5802626a403c819f000a091c44d84d902e2) (q (ReplayFast.packedGroup 6 0x21a40f9803315fe0eec049ccbb196e159c65a407193f61a3423b861318ee50ec27383090052024ca3e8377027e073c038409387b24ec2044c68300c100a627384e900510146afb849303722cd43e28051128a0c84060405fa8a2017a042c04103c10076305801c810718942bc821680db586c35c406189ce005a029c8b3215900fe9d78415007d011612386a714360ae4022861111ed00fe158814109d24ebc09a80d9007e14a415e403f96a2145c15e4033806600d601790a702562dfa019c02f085202241fc402f801600bc8f6866f000a00cc49680d9056100ce019802f23da00d401f883f25360aa4148829901ad00fe019924504c203d413b8232806b00bc8f682eb05b6486c1b09202806700bc17391ec805f00cc90d80350d9200fc4df8033243600d4364803f001600ba01fc6230c420e84a93402fa1a600d406d924700e62114484802f0e76014c01f82ef0c0e182c364816d0ea21d2c3b9836d139e37cc36a92410dd6480a029c03501b6491c30580332436014c3b987950f1a090c030873b0a5a1cb44f195b30bea064436790d3005e097c4e740618066486c0298795006a1e3412189be80a700d4364897900c203ba01ad24504c200d439d8053248e0bbc0369189086221144358085010649140369189086221144848261006a1cec07a8053248e0bbc082924103a2529c9014083810649140369189086221144358053248e0bbc01a873b04c202161878353001603a2041d24504c200d439d80f500a6491c177806d23120414920830908622114484883f10a6099c08983551aca176c8a187a5263101b6269924100a609dc922924705de147c42289090da6537a029c4eb231249142188841120200cc90d879b0c2200d439d8261043e1acc3204035a48a09840538033243600d4308808324060b6c92284d1248204042759189086220fc423886310461b6419d8934806b49141308a67014d00ce14382eb00a6491c01a877300664914533826115b6239a019c03500a60bac01986c90ee6491c16590d315b601ca019c6c9006a00cc92180e7056100ce1438053248e181c30586c90e764d1c8e082531286211c408883f10a6402c046803324764b6c8a1827708aa16f2019d31512420d6434d8032806b00d48a1405980320ac201ac053248e181c1758287201600d40498485107e211c422884110a62044484886b1202021498c931504e2175c2ed865f0cc601649228a6704c21bdc31d87d30ef204cc35d8913121a22bc42d846b017653941cf892b062a0d4202cc28700a6491c242883f10a6021498a923b2632196c02c8847102200d424b881f00d902161aa805900a6491c24288471022024c01a82870d1a115404e80ba80b3014c92384851082240435986c9248a299c130864080a70bac143837f04ce036c308924501ea0984473883f1082214c480914300a64c642eb8059010a1acc36186cb0c76095439d871d09d626c40ee4085850e450c029805905d6036c922826111ce20fc42993190cb609d491d8277108e204430886871af201b622a85bd2485016617580db248a0984473884510ea1dcc3cc83a9035e490a029c35506ae480c0ce837f04ce138c0ee403f84be094c13090d323824e1c92240338e7e1d143a38130802b10b4576400180160002004c11b0291001e2138a630109000600b847708e6115402c84e9023649c400080090c0e08cc4238007006642cc1448014806749c43038233107e224c20c8033192e0a2485c81cb099e42da019d09b211a199478184cf2131005687489df2129001e3378005002e13a4938811b00b2000400486070466210448088451212106423b8473002a5aec2678097006643b485480070eb643da019c6d32c8e1dcc3788033039601b2019d4df21f50056337800508e61c8c9d84009802e11dc23980088003005c274811b00b211dc2398001001343f400890eb0396133c87c4007884a1b24378840f2925000600b84e924e2046c3038233107e224c02c847708e611542678097012a000484d9099212e424c29b803e800302541e886070466211c411883f11264a6c01980071df2438487790f508fa03ec95a8105002a10e43f983cf03421cfc3a2865d00a60002003c6070356072c7c3800901ba43b486f8007051a0a2423e90cb216e21941488299019d025e87490950072439a036d4df21390166274801708ee42142678096802f1384036801709aa13a403d800d0c2643bc840846121ca028c212822f132e016402440a3802e135430983f5099e2c7a00bc25f099e01ec02484e100da498493486d30c0e1384036801709d2046c22e80730ee6211448486fb0e76499c30984250d925ae4343401789aa13a431a8017099e01b4270802c81175444aa288ff093a31a200bc4e9001a133c3018017023601cc3a38847108a21044118909120214e40459191066a453200bc0110c06098c08d80a302ce100c92b400f802e003c0b140ef93c61bc2074d0d302ce462206fc25f056d036e3a786c900ae16a40a3409981b6026412540dd9f0e267c07c90c081af49148e083f321a5033e04a8439086e175c29b824121510336882919f2c6245b2064cc9719ce33545768cf319d2097455940b1980a33ac66a8cf314922b12040c03922a901660e380e900b101ae2c3908b2671019613e876500f9018e3c380b080bf) (ReplayFast.packedGroup 6 0x9dc004850f0466444c42282072529004e0048015275e44141768021002613447c8915480430bb400a860907ba09dc004915b00422d348ac804b22a9008e8a580170e76002401180db22b60ad4840852d0321008e8a5915904c2005430483dd04ee0024995800b2101005e0118009002a016432b9159004a4ebc882826105da029c7c880172b15009602c865716ea029c00a908122b2562c03a913901be01242719156804700248a58023004a036c215915b056a4202012c01507ba016a011c65700162dd400a83dd229609dc004908129e220344489468802f13448aa40098016005400b834f068e59dc02491572102059c00440178016005a010c01522b618141ee803d05de147c13094d5107e211c42288412296223c48489010842008449184d90a0a444c2ef86150c524aac05484d30c76096c89591050d66437495c84cd2526174c3b982a6802f42040b391050046456412f80150062005c17782fc8047005430480db22b60bbc03988451212134c010d15b0a72455200bc4eb22b500568a184e722b6450c27491050066450c27084cf0102455a009c0db04c24562004c4e52209001e4a08079000e0ac2000c6c9000e000402d84e700161b2400380290002005c21640078d920024009800b0042008c0008683055251440128527000e104c67940078d0600041549451004a149c0038c4b16860d2460240078a4e001c0158cd4800f001c29380010552514406c84790eee1a0c35180030d664f7c4408819005602c45248ce9192e2bb45ae8015018624e419f815d1ada059c881402b8a4a032a012c00700060a544768a7b119e0e4c9ef888111e2221458c80af016d008e01080070002004c34180030ac611d476386a300460a5453d83930bda01aa011c59300250086009802100264c0c00180070002002c01586c3004a1a0c53d89490cf61a040c383750eaa07341c98023008e1bbc01d402b826a02aa012c0031292026424a4021a6061a0c00380010006158c23a858f1d8e4ce44768a7b0726008c50e87570172504200ac0212269002600984e90d92139c36586c30012080411d80010552054c31540138026149c00a80128043423c61f913d20fa44cc13280310c02022c4ce40158a4a2502009c001000e00ac0098b850d4a125403081fd0121004e003800100561a9400181d7038a2524012867f0fce1d8c0098109013e061a009c00128a2000c4a480250d4a19fc3b189b904a1001e00380010501001e0058001000e0f7400980290d9201ec00b84e900660124271919d24ce494c877838105da100a009c00707ba000c0448061006a004c57640078d922dfc000842d0006005400386830027004c52493030971004e67480c319e6101466a87d7276d001e67480c3192e000c4a48ce7009202cc0648cd50c9e029c3ee93b705d20544b2d40018026008436586c300265aec00580d900c219ec274847708e6133c54b800700e2000410084f306f20ed42ad877106ca1032011c05114f5008621084190041001e0118013000e182c20f8082800f002c00980710006008420c8061099e11dc27496bb152e00048568007136a233c54180930059008601080d88047004c03884e70042036421086c30d964aac28b838a8043255cb5d401380160084352800300461b2c04a863100ce2d449718471252a252cab380450a1208ac34080871616004c0b9894080272d4431886cb252a08ac34092bb040214241ba80031292252c0ec8071045219b403392e30046559c022885505f60c34593801300b9025606c806108e6298a011c0710c161b1c05280d50cd60ebc14e929501b213a400040218d96106406c80710052511420486a5000625240108a6303fa4a5404d802303b2025416c8b27020e49ec01f908f06320b4c1e683890745025601480710046106406c9295083e2bac02e855100260c14162830d007e038a009c55100fa004c15e405d80e2000c053805d061a0e6465980bf13c2119449d405d807e017417f893a80e3000c4a4867f0d061f9c33c800d00e21a9400580d900ce41b40b240718d060034038809180160362038c67f141241b41ba4051824623b2011c029004500ee01486c904762502014c6cb0d861b241f4867b0d02000c4a4805b005214a401d8631252a209415e403b8d920fa4062805a80530fa4364805b018a0fa4364805b0d961b0c33d86830d02000c4a4863100ce057c94a85f503fa00ec47b818f2ae61b742a281ed03ca11d422180a107720c12004c061012201c404a84e7061200a4309867d0012086c51889c680130244038808909ce0c24014873b142e02442398455012e039c4b3800501c201c4044809509ce0c24014861307ba02740288008813b562c028c05110d10026019800923e9025e0488089056102562738091002e1a0c158809109ce005c207868308e601c427083090052184c0028423018e200404a81b90a222de204ac00510d214440ee4091800201c627383e9002d000603884e706120004364800780c21fbc9e7852700fa0ef40cd85510251000603886c900e2139c184802907ba000404880331961000603084730cf6000c27383090052184c76384930a8a07d43ea8f53000e1f3c85682f5000101c61ec84e7061200a430983dd0f4250ec346843b18ee115423b89fb00e201e43548095015a1c1410d409581c2))) (q (ReplayFast.packedGroup 5 0x28b45478011a4523ada007c07903f64a5402f8011001d006e00590ac802b002c001805280230d24198800900f229cc1f8400f80f207ec0048003066610cc1f8833700d100366a1849f1a81002600c8011003a003403c8009007e2d444a0851d105900260078009005e182400e800d01c20054977967719ce013c177925509e2037c9114015803a0034004802f0092139427588b524d10046008800f803a003a008c009005e182400e800d01c213ac45a80152a150036006800b00f2004403b80210032008c00d80e700860e02011c07913310086008800d0b320aa414880bd00f2000c00c80050cfa039c342818700420e3438d8391061900861548291017a1f9403189d100aa005a008c2a901a2002c004802f007a003401080030032006c346845517420bfc66a8209004d001e00c8006801b002c0088b7f00f2004c0118b6d00f22ce45a9802116b600343f085990b060b440768b648047002c0088b7f00f2004c59c807916a600841798b67003f08740058b9c8027002c20a401180f2004431a801d004201e45a98b3916b60e6c35f401181ca015a006cb5316722d6c1728b668013002400684e907ba00cc06d84250006183c4e48a830022002c0ac801f21e6138400990ee803f1094001860f1392036c1ee803301c2007c8e88259101221040028af10459007e07086070405004600580e1212e459c008804d00dd002600684250006271400184e9001a002c00f80db0022002484b8073108e2044070845500fe00148b6401f81b60f74019800b02ce43cc27083810027133c01c90ec801b13a41ee803300f20064006801302ce2d72009c00300120f74019800b21e2004c02484e121dd004e00580e12c62001485a400d801605641ee803301c2004c0068455000a0332009d19f0c06002c84b807901c2463c5ae8257068e03aa007c0130046007c0788041084601e4007968d1d5a058c64b8085058e047c0f1815b0696029c11183fc804700640028237192d004e00c811f0046004c00f8025058e325a012c02506fe1154010801f19aa01e45ae8209005e000c0048037004f24540368697069a0622012c37f0006007c004802f00f2325c6738b5d016a11a460283ab076233546678cf3041225aa009c02f0046004c00c8c96802700948648005216a0a2c00940258006009422a80190d1a0e443968006804b0b64b3b402380f2006439740218006009c00ec00b00370064001801d16fd005e0d983d700361f940cc87530c4e1be2000c0010561005602691d080270004004c0170e76008c0099081002a456c1778008802b1cec0099081001213ac17691048013097c00a860907ba) (q (ReplayFast.packedGroup 3 0x36c0018019000a0154536860b002e195a003c019003e00240038cec8013002c0018007003e002400c968b188a003466a82a926824f445c8400d800e596c005c00b000e007c004800301a6006462240078026001a005c215001603ca003c01f0012000c00d800f011a001c94a805f0b3a0cdc0064007800e003c005808f145a00542a8801101c50056003800f0552023c516801b048e0ee400a8eb7058a07b4566876d0f6a1702007c0070036007c007800b003a15440108a2d00220ee2010c01b001600742a882210e5a0ef41548a0b0f120a6a00ec01b0442007c003800f0e5a007403e806514160a6c154401d8016) (ReplayFast.packedGroup 0 0x1000e000c00c8a6d01ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35888 : (runProg 6 (evenMask 217) (s35888,get4 s35888 0) p35888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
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
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h28 h36 h70 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,Z6535,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z4298 u86 86),Z7587,(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),(R Z5061 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2544 49),(R Z5668 u36 36),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z185,Z3618,(R (R Z6724 u70 70) u104 104),Z185⟩,⟨(R Z1072 u86 86),(R Z4544 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1989,Z5186,Z1989,Z1989⟩,⟨(R u118 Z2791 118),Z5808,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3794,(R Z6890 u70 70),(R u1 Z426 1)⟩,⟨Z1333,(R Z4816 u36 36),Z1333,Z1333⟩,⟨(R Z2212 u44 44),(R Z5288 u84 84),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2992,Z6020,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z634 15),Z4098,(R Z7121 u104 104),(R u15 Z634 15)⟩,⟨Z1501,(R Z4955 u96 96),Z1501,Z1501⟩,⟨Z2376,Z5418,Z2376,Z2376⟩,⟨(R Z3201 u54 54),Z6167,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,Z6566,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4356,Z7696,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z1853 108),(R Z5080 u86 86),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2621 113),(R Z5722 u96 96),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3665,Z6764,(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),Z4610,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2039,(R (R Z5205 u84 84) u86 86),Z2039,Z2039⟩,⟨(R u127 Z2834 127),Z5857,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3854,(R Z6942 u70 70),(R Z484 u42 42)⟩,⟨(R Z1389 u92 92),Z4868,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 Z2277 108),(R Z5313 u86 86),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u63 Z3024 63),(R Z6060 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z682,Z4144,(R Z7157 u104 104),Z682⟩,⟨Z1517,Z4986,Z1517,Z1517⟩,⟨(R u106 Z2392 106),Z5531,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3232 63),Z6278,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,Z6608,(R u65 Z65 65)⟩,⟨(R Z940 u17 17),(R Z4428 u96 96),(R Z7748 u104 104),(R Z940 u17 17)⟩,⟨Z1900,Z5130,Z1900,Z1900⟩,⟨(R Z2672 u36 36),(R Z5750 u96 96),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3694,Z6812,(R u15 Z308 15)⟩,⟨(R Z1260 u17 17),Z4710,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2107 u42 42),(R Z5238 u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u118 Z2886 118),Z5914,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u106 Z504 106),Z3976,(R Z6993 u70 70),(R u106 Z504 106)⟩,⟨(R u28 Z1407 28),(R Z4910 u96 96),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2318,(R Z5344 u86 86),Z2318,Z2318⟩,⟨(R u28 Z3080 28),(R Z6086 u70 70),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z709,(R (R Z4190 u84 84) u86 86),(R Z7355 u104 104),Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5011 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2476 u44 44),Z5556,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3255 127),Z6339,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z6660,(R u65 Z127 65)⟩,⟨(R u28 (R u18 Z985 18) 28),Z4498,(R Z7819 u104 104),(R u28 (R u18 Z985 18) 28)⟩,⟨Z1933,(R Z5152 u36 36),Z1933,Z1933⟩,⟨(R u49 Z2717 49),(R Z5777 u36 36),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z353,Z3742,Z6852,Z353⟩,⟨(R u18 Z1293 18),(R Z4757 u96 96),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5265 u84 84) u96 96),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u113 Z2947 113),Z5972,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z565,Z4052,(R Z7033 u70 70),Z565⟩,⟨Z1478,(R Z4929 u84 84),Z1478,Z1478⟩,⟨Z2347,(R (R Z5373 u36 36) u86 86),Z2347,Z2347⟩,⟨(R u127 Z3152 127),Z6128,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4252 u84 84),Z7435,(R u15 Z741 15)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5034,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2526 113),(R Z5604 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z6494,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,Z6540,(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R Z4310 u86 86),Z7596,(R u15 Z764 15)⟩,⟨Z1797,(R Z5065 u84 84),Z1797,Z1797⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5704,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3633,(R Z6730 u70 70),(R Z191 u84 84)⟩,⟨(R u18 Z1082 18),(R Z4554 u36 36),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2015,Z5191,Z2015,Z2015⟩,⟨(R u118 (R Z2801 u86 86) 118),Z5812,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3803,(R Z6897 u70 70),(R u65 Z441 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4850 u96 96),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u108 Z2223 108),(R Z5301 u84 84),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u106 Z3001 106),(R Z6030 u70 70),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z648 79),Z4108,(R Z7130 u104 104),(R u79 Z648 79)⟩,⟨Z1505,(R Z4969 u36 36),Z1505,Z1505⟩,⟨(R u106 Z2380 106),(R Z5464 u36 36),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3210,Z6242,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z35,Z3451,(R Z6575 u104 104),Z35⟩,⟨(R u18 Z876 18),Z4370,Z7708,(R u18 Z876 18)⟩,⟨Z1860,(R Z5086 u86 86),Z1860,Z1860⟩,⟨(R u113 Z2632 113),(R Z5728 u96 96),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z250,Z3671,Z6773,Z250⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4636,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2046,(R Z5218 u84 84),Z2046,Z2046⟩,⟨(R u127 Z2846 127),Z5864,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3873,(R Z6961 u70 70),(R u106 Z489 106)⟩,⟨(R u28 Z1395 28),Z4878,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5327 u86 86),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3049 127),(R Z6067 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z688,Z4154,Z7167,Z688⟩,⟨Z1525,Z4990,Z1525,Z1525⟩,⟨Z2401,(R Z5539 u96 96),Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z6290,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,Z6620,(R u1 Z89 1)⟩,⟨(R Z964 u84 84),Z4454,Z7755,(R Z964 u84 84)⟩,⟨Z1912,Z5137,Z1912,Z1912⟩,⟨Z2681,(R Z5756 u36 36),Z2681,Z2681⟩⟩,⟨⟨(R u15 Z318 15),Z3701,(R Z6832 u104 104),(R u15 Z318 15)⟩,⟨Z1265,Z4718,Z1265,Z1265⟩,⟨(R u106 Z2116 106),(R Z5245 u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z5931,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u15 Z518 15),Z3990,(R Z7000 u70 70),(R u15 Z518 15)⟩,⟨(R u28 Z1411 28),Z4916,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2328,(R (R Z5353 u36 36) u86 86),Z2328,Z2328⟩,⟨(R u108 Z3100 108),(R Z6091 u70 70),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4206 u84 84),Z7367,(R Z719 u70 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5017 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u108 Z2492 108),Z5573,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3259 127),Z6412,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z139,Z3561,Z6672,Z139⟩,⟨Z1025,Z4510,(R Z7829 u104 104),Z1025⟩,⟨Z1942,Z5159,Z1942,Z1942⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z5782 u36 36),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z374 u24 24),Z3758,Z6859,(R Z374 u24 24)⟩,⟨Z1298,(R Z4770 u84 84),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5269 u36 36) u84 84),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u113 Z2956 113),Z5992,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z587 u44 44),Z4062,Z7067,(R Z587 u44 44)⟩,⟨Z1482,(R Z4934 u84 84),Z1482,Z1482⟩,⟨Z2352,(R (R Z5380 u36 36) u86 86),Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z6136,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4260 u86 86),Z7441,(R u79 Z745 79)⟩,⟨(R u106 Z1749 106),Z5047,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2530 113),(R Z5608 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z6500,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z6546,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),(R Z4328 u96 96),(R Z7617 u104 104),(R u15 Z768 15)⟩,⟨Z1813,(R Z5070 u84 84),Z1813,Z1813⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z5712 u36 36) u96 96),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u1 Z199 1),Z3641,Z6737,(R u1 Z199 1)⟩,⟨Z1129,(R Z4572 u36 36),Z1129,Z1129⟩,⟨(R Z2025 u104 104),(R (R Z5195 u84 84) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 (R Z2805 u86 86) 118),Z5824,(R u118 (R Z2805 u86 86) 118),(R u118 (R Z2805 u86 86) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R Z6921 u70 70),(R u65 Z450 65)⟩,⟨(R u28 Z1343 28),(R Z4859 u36 36),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2241,(R Z5305 u84 84),Z2241,Z2241⟩,⟨(R u106 Z3005 106),(R Z6040 u70 70),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4122 u84 84),Z7139,(R u79 Z659 79)⟩,⟨Z1509,Z4975,Z1509,Z1509⟩,⟨Z2384,Z5519,Z2384,Z2384⟩,⟨(R u118 Z3214 118),Z6254,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,Z6591,(R u1 Z39 1)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4382 u36 36),(R Z7715 u104 104),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1873,(R Z5105 u36 36),Z1873,Z1873⟩,⟨(R u113 Z2636 113),(R Z5738 u96 96),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z262,Z3680,Z6782,Z262⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z4678,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2053 u36 36),(R (R Z5225 u36 36) u84 84),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z2852 127),Z5869,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z496,Z3878,(R Z6970 u70 70),Z496⟩,⟨(R u28 Z1399 28),Z4890,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u108 Z2288 108),(R Z5331 u86 86),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3057 127),(R Z6072 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z692,Z4170,(R Z7300 u104 104),Z692⟩,⟨Z1545,(R (R Z5002 u36 36) u96 96),Z1545,Z1545⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5546 u36 36),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z6307,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,(R Z6632 u104 104),(R u1 Z101 1)⟩,⟨Z969,Z4466,Z7767,Z969⟩,⟨Z1922,(R Z5143 u96 96),Z1922,Z1922⟩,⟨(R Z2695 u84 84),(R Z5762 u36 36),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z3718,Z6838,(R u79 Z334 79)⟩,⟨Z1283,Z4733,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5254 u84 84),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u49 Z2914 49),Z5943,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4010 u36 36),(R Z7012 u70 70),(R u15 Z531 15)⟩,⟨(R u28 Z1416 28),Z4920,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2338,(R Z5361 u86 86),Z2338,Z2338⟩,⟨(R u108 Z3114 108),(R Z6100 u70 70),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4216 u36 36) u84 84),(R Z7382 u104 104),(R Z723 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5021,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),Z5581,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),Z6428,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3594,Z6700,(R Z164 u36 36)⟩,⟨(R Z1044 u17 17),(R Z4522 u96 96),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1955,Z5163,Z1955,Z1955⟩,⟨(R u113 Z2738 113),(R Z5786 u36 36),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3762,(R Z6866 u104 104),(R u88 Z396 88)⟩,⟨(R u28 Z1304 28),(R Z4776 u84 84),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u106 Z2181 106),(R (R Z5275 u36 36) u84 84),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2976,(R Z6003 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z602,Z4072,Z7096,Z602⟩,⟨Z1492,(R Z4939 u86 86),Z1492,Z1492⟩,⟨Z2362,(R Z5388 u86 86),Z2362,Z2362⟩,⟨Z3175,(R Z6144 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4272 u86 86) u96 96),Z7465,(R u79 Z749 79)⟩,⟨(R u106 Z1756 106),Z5052,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2534 113),(R Z5655 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3316 u96 96),Z6512,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,Z6556,(R u65 Z25 65)⟩,⟨(R u79 Z789 79),Z4338,Z7689,(R u79 Z789 79)⟩,⟨(R u108 Z1846 108),(R Z5075 u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2596 49),(R (R Z5716 u36 36) u96 96),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3647,Z6742,(R u1 Z212 1)⟩,⟨(R u88 Z1156 88),(R Z4584 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2032,(R (R Z5199 u84 84) u86 86),Z2032,Z2032⟩,⟨(R u63 Z2814 63),Z5834,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z471,Z3843,(R Z6935 u70 70),Z471⟩,⟨Z1382,(R Z4864 u36 36),Z1382,Z1382⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5309 u84 84),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3009,(R Z6051 u70 70),Z3009,Z3009⟩⟩,⟨⟨Z676,Z4132,Z7151,Z676⟩,⟨Z1513,(R Z4980 u96 96),Z1513,Z1513⟩,⟨Z2388,Z5524,Z2388,Z2388⟩,⟨(R u118 Z3220 118),(R Z6266 u104 104),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3464,(R Z6602 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨Z922,Z4415,Z7731,Z922⟩,⟨Z1894,Z5113,Z1894,Z1894⟩,⟨(R Z2668 u36 36),(R Z5746 u96 96),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z270,Z3689,Z6789,Z270⟩,⟨Z1247,Z4696,Z1247,Z1247⟩,⟨Z2095,(R Z5233 u84 84),Z2095,Z2095⟩,⟨(R (R Z2882 u24 24) u54 54),Z5882,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u106 Z500 106),Z3882,(R (R Z6985 u70 70) u104 104),(R u106 Z500 106)⟩,⟨(R u28 Z1403 28),(R Z4904 u84 84),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2302,(R Z5340 u86 86),Z2302,Z2302⟩,⟨Z3068,(R Z6078 u70 70),Z3068,Z3068⟩⟩,⟨⟨Z696,Z4178,Z7343,Z696⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5007 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5550 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z6320,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R Z6644 u104 104),(R u65 Z116 65)⟩,⟨(R u28 Z978 28),Z4478,(R Z7799 u104 104),(R u28 Z978 28)⟩,⟨Z1926,(R Z5147 u96 96),Z1926,Z1926⟩,⟨(R Z2699 u84 84),(R Z5766 u36 36),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z343 79),Z3733,Z6845,(R u79 Z343 79)⟩,⟨Z1288,Z4747,Z1288,Z1288⟩,⟨(R u106 Z2169 106),(R (R Z5260 u84 84) u96 96),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u49 Z2932 49),(R Z5956 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4034,(R (R Z7019 u70 70) u104 104),(R u79 Z550 79)⟩,⟨Z1456,(R Z4925 u84 84),Z1456,Z1456⟩,⟨Z2342,(R (R Z5369 u86 86) u96 96),Z2342,Z2342⟩,⟨(R u63 Z3128 63),Z6118,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4238 u84 84),Z7419,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5027,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z5586,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z6445,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z172,Z3614,(R Z6715 u70 70),Z172⟩,⟨Z1064,(R Z4536 u96 96),Z1064,Z1064⟩,⟨(R (R Z1972 u70 70) u104 104),Z5179,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u118 Z2781 118),Z5794,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3771,Z6873,(R u1 Z414 1)⟩,⟨(R u18 Z1308 18),(R Z4783 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2203,(R Z5281 u84 84),Z2203,Z2203⟩,⟨(R Z2988 u42 42),Z6013,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z612 u92 92),Z4086,Z7106,(R Z612 u92 92)⟩,⟨Z1496,(R Z4944 u86 86),Z1496,Z1496⟩,⟨(R Z2369 u42 42),(R Z5404 u86 86),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3196,Z6156,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z754 79),(R Z4282 u86 86),Z7476,(R u79 Z754 79)⟩,⟨Z1782,(R (R Z5057 u84 84) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2538 113),(R Z5662 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z6523,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,Z6536,(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R Z4302 u86 86),(R Z7590 u104 104),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R (R Z5062 u84 84) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5671 u36 36),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3619,(R Z6725 u70 70),(R Z188 u84 84)⟩,⟨(R Z1074 u86 86),(R Z4548 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1990,Z5187,Z1990,Z1990⟩,⟨(R u118 Z2793 118),Z5809,(R u118 Z2793 118),(R u118 Z2793 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3797,(R Z6891 u70 70),(R u65 Z434 65)⟩,⟨(R (R Z1335 u82 82) u92 92),Z4817,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R Z2214 u44 44),(R Z5289 u84 84),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z2994 106),Z6025,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z645 79),Z4100,Z7124,(R u79 Z645 79)⟩,⟨Z1502,Z4966,Z1502,Z1502⟩,⟨Z2377,(R Z5421 u36 36),Z2377,Z2377⟩,⟨(R Z3202 u54 54),Z6168,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,Z6567,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4362,(R Z7698 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1854,(R Z5083 u86 86),Z1854,Z1854⟩,⟨(R u113 Z2622 113),(R Z5723 u96 96),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3666,Z6768,(R u65 Z238 65)⟩,⟨Z1174,Z4616,Z1174,Z1174⟩,⟨Z2040,(R (R Z5206 u84 84) u86 86),Z2040,Z2040⟩,⟨(R u127 Z2837 127),Z5858,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3861,(R Z6943 u70 70),(R Z485 u42 42)⟩,⟨(R Z1390 u92 92),Z4872,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5314 u86 86),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3025 63),(R Z6062 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z683,(R Z4146 u96 96),Z7159,Z683⟩,⟨Z1518,Z4987,Z1518,Z1518⟩,⟨(R u106 Z2393 106),(R (R Z5532 u36 36) u96 96),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3234 63),Z6280,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,Z6615,(R u65 Z70 65)⟩,⟨(R Z941 u17 17),(R Z4432 u36 36),(R Z7750 u104 104),(R Z941 u17 17)⟩,⟨Z1901,Z5134,Z1901,Z1901⟩,⟨(R Z2673 u36 36),(R Z5752 u96 96),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3696,Z6814,(R u15 Z309 15)⟩,⟨(R Z1261 u17 17),Z4712,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2108 u42 42),(R Z5239 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z5915,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u106 Z505 106),Z3978,(R (R Z6994 u70 70) u104 104),(R u106 Z505 106)⟩,⟨(R u28 Z1408 28),(R Z4911 u36 36),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2319,(R Z5348 u86 86),Z2319,Z2319⟩,⟨Z3082,(R Z6087 u70 70),Z3082,Z3082⟩⟩,⟨⟨Z713,(R Z4194 u84 84),Z7358,Z713⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5012 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2477 u44 44),Z5557,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3256 127),Z6340,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,Z6663,(R u65 Z128 65)⟩,⟨(R u18 Z986 18),Z4502,(R Z7820 u104 104),(R u18 Z986 18)⟩,⟨Z1935,(R Z5153 u36 36),Z1935,Z1935⟩,⟨(R u49 Z2718 49),(R Z5778 u36 36),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z354,Z3745,Z6855,Z354⟩,⟨Z1295,(R Z4758 u36 36),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5266 u84 84) u96 96),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u113 Z2952 113),Z5980,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z567,(R Z4054 u84 84),(R Z7035 u70 70),Z567⟩,⟨Z1479,(R Z4931 u84 84),Z1479,Z1479⟩,⟨Z2348,(R (R Z5374 u36 36) u86 86),Z2348,Z2348⟩,⟨(R u127 Z3153 127),Z6130,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4254 u86 86),Z7436,(R u79 Z742 79)⟩,⟨(R Z1735 u36 36),Z5035,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2527 113),(R Z5605 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),Z6495,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3357,(R Z6541 u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z765 15),Z4314,Z7604,(R u15 Z765 15)⟩,⟨Z1798,(R Z5067 u84 84),Z1798,Z1798⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z5708 u36 36) u96 96),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z192 u84 84),Z3635,Z6732,(R Z192 u84 84)⟩,⟨Z1084,(R Z4556 u36 36),Z1084,Z1084⟩,⟨Z2016,Z5192,Z2016,Z2016⟩,⟨(R u118 (R Z2802 u86 86) 118),Z5813,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R Z6898 u70 70),(R u65 Z446 65)⟩,⟨(R Z1339 u82 82),(R Z4851 u96 96),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 Z2224 108),(R Z5302 u84 84),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3002,(R Z6031 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z656 79),Z4112,Z7133,(R u79 Z656 79)⟩,⟨Z1506,Z4970,Z1506,Z1506⟩,⟨(R u106 Z2381 106),Z5477,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u118 Z3211 118),Z6244,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,Z6580,(R u1 Z36 1)⟩,⟨(R u18 Z877 18),Z4374,Z7709,(R u18 Z877 18)⟩,⟨(R u108 Z1864 108),(R Z5087 u86 86),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2633 113),(R Z5729 u96 96),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z255,Z3672,Z6775,Z255⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4642,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2050,(R Z5222 u84 84),Z2050,Z2050⟩,⟨(R u127 Z2847 127),Z5865,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z491,Z3874,(R (R Z6964 u70 70) u104 104),Z491⟩,⟨(R u28 Z1396 28),Z4879,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5328 u86 86),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3050 127),(R Z6068 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z689,Z4158,Z7169,Z689⟩,⟨Z1532,(R Z4991 u96 96),Z1532,Z1532⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5540 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),Z6292,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,Z6627,(R u1 Z90 1)⟩,⟨(R Z965 u84 84),Z4456,Z7756,(R Z965 u84 84)⟩,⟨Z1918,(R (R Z5138 u36 36) u96 96),Z1918,Z1918⟩,⟨Z2684,(R Z5757 u36 36),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z320 15),Z3703,Z6833,(R u15 Z320 15)⟩,⟨Z1273,Z4720,Z1273,Z1273⟩,⟨Z2135,(R Z5246 u84 84),Z2135,Z2135⟩,⟨(R u118 (R u88 Z2900 88) 118),Z5938,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u15 Z519 15),Z4002,(R (R Z7002 u70 70) u104 104),(R u15 Z519 15)⟩,⟨(R u28 Z1412 28),Z4917,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2329,(R Z5355 u86 86),Z2329,Z2329⟩,⟨(R u108 Z3105 108),(R Z6092 u70 70),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z720,(R (R Z4210 u84 84) u96 96),Z7374,Z720⟩,⟨(R Z1630 u24 24),(R Z5018 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u108 Z2493 108),Z5577,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3260 127),Z6416,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z141,Z3585,Z6691,Z141⟩,⟨Z1026,(R (R Z4516 u36 36) u96 96),Z7837,Z1026⟩,⟨(R Z1945 u54 54),Z5160,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z5783 u36 36),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z377 u24 24),Z3759,Z6862,(R Z377 u24 24)⟩,⟨(R u28 (R u18 Z1299 18) 28),(R (R Z4773 u84 84) u96 96),(R u28 (R u18 Z1299 18) 28),(R u28 (R u18 Z1299 18) 28)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5272 u36 36) u84 84),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u113 Z2958 113),Z5995,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z593,Z4064,Z7071,Z593⟩,⟨Z1483,(R Z4935 u84 84),Z1483,Z1483⟩,⟨Z2356,(R (R Z5381 u36 36) u86 86),Z2356,Z2356⟩,⟨(R u127 Z3164 127),Z6139,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4262 u86 86),Z7443,(R u79 Z746 79)⟩,⟨(R u106 Z1752 106),Z5049,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2531 113),(R Z5615 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z6503,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z6547,(R u65 Z22 65)⟩,⟨(R u79 Z785 79),(R Z4330 u36 36),Z7622,(R u79 Z785 79)⟩,⟨Z1814,(R Z5071 u84 84),Z1814,Z1814⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z5713 u36 36) u96 96),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3642,Z6739,(R u1 Z200 1)⟩,⟨Z1142,(R Z4574 u36 36),Z1142,Z1142⟩,⟨(R Z2027 u104 104),(R (R Z5196 u84 84) u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2806,Z5828,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z452 65),Z3831,(R (R Z6925 u70 70) u104 104),(R u65 Z452 65)⟩,⟨(R u28 Z1344 28),(R Z4860 u36 36),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5306 u84 84),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3006,(R Z6042 u70 70),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z660 79),(R Z4126 u86 86),Z7144,(R u79 Z660 79)⟩,⟨Z1510,Z4976,Z1510,Z1510⟩,⟨(R u106 Z2385 106),(R Z5521 u96 96),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u118 Z3217 118),Z6256,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,Z6592,(R u1 Z40 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4384 u36 36),(R Z7717 u104 104),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1885,Z5106,Z1885,Z1885⟩,⟨Z2645,(R Z5739 u96 96),Z2645,Z2645⟩⟩,⟨⟨Z263,Z3682,Z6785,Z263⟩,⟨Z1235,Z4680,Z1235,Z1235⟩,⟨Z2054,(R Z5226 u84 84),Z2054,Z2054⟩,⟨Z2859,Z5870,Z2859,Z2859⟩⟩,⟨⟨Z497,Z3879,(R Z6982 u70 70),Z497⟩,⟨(R u28 Z1400 28),Z4894,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u108 Z2293 108),(R Z5336 u86 86),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3061 127),(R (R Z6074 u70 70) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z693,Z4172,Z7304,Z693⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5003 u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5547 u36 36),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),Z6310,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3517,(R Z6639 u104 104),(R u1 Z103 1)⟩,⟨(R u28 (R u18 Z972 18) 28),(R Z4470 u96 96),(R Z7778 u104 104),(R u28 (R u18 Z972 18) 28)⟩,⟨Z1923,(R Z5144 u96 96),Z1923,Z1923⟩,⟨(R Z2696 u84 84),(R Z5763 u36 36),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z335 79),Z3719,(R Z6841 u104 104),(R u79 Z335 79)⟩,⟨Z1285,(R Z4734 u84 84),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5256 u84 84),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u49 Z2920 49),Z5950,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4012 u36 36),(R Z7013 u70 70),(R u79 Z539 79)⟩,⟨(R u28 Z1418 28),(R (R Z4921 u84 84) u86 86),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2339,(R Z5362 u86 86),Z2339,Z2339⟩,⟨(R Z3119 u92 92),Z6106,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4218 u84 84),Z7385,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5024,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),Z5582,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),Z6436,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3595,Z6707,(R Z165 u36 36)⟩,⟨(R Z1046 u17 17),(R Z4524 u96 96),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u118 Z1956 118),Z5164,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2743 113),Z5791,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3763,(R Z6868 u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u18 Z1305 18),(R Z4780 u84 84),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u106 Z2182 106),(R (R Z5276 u36 36) u84 84),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2978,(R Z6004 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u108 Z604 108),Z4074,Z7097,(R u108 Z604 108)⟩,⟨Z1493,(R (R Z4941 u86 86) u96 96),Z1493,Z1493⟩,⟨Z2363,(R Z5392 u86 86),Z2363,Z2363⟩,⟨Z3177,Z6147,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4274 u36 36) u86 86),(R Z7470 u104 104),(R u79 Z750 79)⟩,⟨(R u106 Z1758 106),Z5053,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2535 113),(R Z5659 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z6519,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z6558,(R u65 Z26 65)⟩,⟨(R u79 Z791 79),Z4346,(R Z7690 u104 104),(R u79 Z791 79)⟩,⟨Z1847,(R Z5076 u86 86),Z1847,Z1847⟩,⟨(R u49 Z2597 49),(R Z5717 u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3651,Z6744,(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),(R Z4588 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2033,(R (R Z5200 u84 84) u86 86),Z2033,Z2033⟩,⟨(R u63 Z2815 63),Z5835,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3847,(R Z6936 u70 70),(R Z481 u42 42)⟩,⟨Z1383,(R Z4865 u36 36),Z1383,Z1383⟩,⟨(R u108 Z2273 108),(R Z5310 u84 84),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u106 Z3010 106),(R Z6052 u70 70),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z677,Z4136,(R Z7152 u104 104),Z677⟩,⟨Z1514,(R Z4981 u36 36),Z1514,Z1514⟩,⟨Z2389,Z5527,Z2389,Z2389⟩,⟨(R u118 Z3221 118),(R Z6268 u104 104),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R Z6603 u104 104),(R u1 Z44 1)⟩,⟨Z934,Z4416,(R Z7741 u104 104),Z934⟩,⟨Z1896,Z5114,Z1896,Z1896⟩,⟨Z2669,(R Z5747 u96 96),Z2669,Z2669⟩⟩,⟨⟨Z272,Z3690,Z6790,Z272⟩,⟨Z1248,Z4698,Z1248,Z1248⟩,⟨Z2096,(R Z5234 u84 84),Z2096,Z2096⟩,⟨(R (R Z2883 u24 24) u54 54),Z5883,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u106 Z501 106),Z3883,(R Z6988 u70 70),(R u106 Z501 106)⟩,⟨(R u28 Z1404 28),(R Z4905 u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2303,(R (R Z5341 u86 86) u96 96),Z2303,Z2303⟩,⟨Z3071,(R Z6079 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z697,Z4184,(R Z7346 u104 104),Z697⟩,⟨(R Z1551 u86 86),(R Z5008 u96 96),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2454,Z5551,Z2454,Z2454⟩,⟨(R u127 Z3251 127),(R Z6322 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R Z6651 u104 104),(R u65 Z117 65)⟩,⟨(R u28 Z979 28),Z4482,(R Z7800 u104 104),(R u28 Z979 28)⟩,⟨Z1928,(R Z5148 u36 36),Z1928,Z1928⟩,⟨Z2700,(R Z5767 u36 36),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3735,Z6847,(R u79 Z344 79)⟩,⟨(R u28 (R u18 Z1290 18) 28),Z4749,(R u28 (R u18 Z1290 18) 28),(R u28 (R u18 Z1290 18) 28)⟩,⟨(R u106 Z2170 106),(R (R Z5262 u84 84) u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2940 113),Z5960,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4036,(R (R Z7021 u70 70) u104 104),(R u79 Z555 79)⟩,⟨Z1465,(R (R Z4926 u84 84) u96 96),Z1465,Z1465⟩,⟨Z2343,(R (R Z5370 u86 86) u96 96),Z2343,Z2343⟩,⟨(R u63 Z3138 63),Z6120,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4242 u84 84),Z7420,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5028,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R (R Z5598 u36 36) u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),Z6446,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z174,Z3615,(R Z6716 u70 70),Z174⟩,⟨Z1065,(R Z4538 u96 96),Z1065,Z1065⟩,⟨Z1977,Z5183,Z1977,Z1977⟩,⟨(R u118 Z2782 118),Z5802,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3773,Z6878,(R u1 Z415 1)⟩,⟨Z1320,(R (R Z4789 u36 36) u86 86),Z1320,Z1320⟩,⟨Z2204,(R Z5282 u84 84),Z2204,Z2204⟩,⟨(R Z2989 u42 42),Z6015,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z618,Z4088,Z7118,Z618⟩,⟨Z1497,(R Z4948 u86 86),Z1497,Z1497⟩,⟨(R Z2370 u42 42),(R Z5408 u86 86),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3198 u54 54),Z6159,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4290 u86 86),Z7485,(R u79 Z755 79)⟩,⟨Z1783,(R Z5058 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2540 113),(R Z5663 u36 36),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z6524,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3335,Z6538,(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R Z4306 u86 86),Z7593,(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R (R Z5063 u36 36) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2549 49),Z5676,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z189,Z3620,(R Z6727 u70 70),Z189⟩,⟨Z1075,(R Z4550 u96 96),Z1075,Z1075⟩,⟨Z2001,Z5188,Z2001,Z2001⟩,⟨(R u118 Z2796 118),Z5810,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3799,(R (R Z6894 u70 70) u104 104),(R u65 Z437 65)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4824,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u108 Z2217 108),(R Z5290 u84 84),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2995,Z6027,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z646 79),Z4104,Z7125,(R u79 Z646 79)⟩,⟨Z1503,Z4967,Z1503,Z1503⟩,⟨Z2378,Z5429,Z2378,Z2378⟩,⟨(R Z3203 u54 54),Z6234,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,Z6568,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4364,Z7702,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z1858 108),(R Z5084 u86 86),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2623 113),(R Z5724 u96 96),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3668,Z6769,(R u65 Z239 65)⟩,⟨Z1181,Z4620,Z1181,Z1181⟩,⟨Z2044,(R (R Z5207 u84 84) u86 86),Z2044,Z2044⟩,⟨(R u127 Z2840 127),Z5859,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z486,Z3866,(R Z6945 u70 70),Z486⟩,⟨(R Z1392 u92 92),Z4873,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5315 u86 86),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3037 63),(R Z6063 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z684,(R Z4148 u96 96),Z7160,Z684⟩,⟨Z1519,Z4988,Z1519,Z1519⟩,⟨Z2394,(R Z5533 u96 96),Z2394,Z2394⟩,⟨(R u63 Z3235 63),Z6282,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3493,Z6616,(R (R Z87 u70 70) u82 82)⟩,⟨Z960,Z4438,(R Z7751 u104 104),Z960⟩,⟨Z1906,Z5135,Z1906,Z1906⟩,⟨Z2678,(R Z5753 u36 36),Z2678,Z2678⟩⟩,⟨⟨(R u15 Z315 15),Z3697,Z6817,(R u15 Z315 15)⟩,⟨Z1262,Z4714,Z1262,Z1262⟩,⟨(R u106 Z2110 106),(R Z5243 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u88 Z2892 88),Z5922,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z506,(R Z3982 u84 84),(R Z6997 u70 70),Z506⟩,⟨(R u28 Z1409 28),Z4912,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2326,(R Z5350 u86 86),Z2326,Z2326⟩,⟨(R u28 Z3084 28),(R Z6088 u70 70),(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨Z716,(R Z4198 u84 84),Z7359,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5013 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2478,Z5558,Z2478,Z2478⟩,⟨(R u127 Z3257 127),Z6348,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3555,Z6664,(R u65 Z129 65)⟩,⟨(R u28 Z990 28),Z4506,(R Z7822 u104 104),(R u28 Z990 28)⟩,⟨Z1937,(R Z5156 u36 36),Z1937,Z1937⟩,⟨(R u49 Z2719 49),(R Z5779 u36 36),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z364,Z3746,(R Z6856 u104 104),Z364⟩,⟨(R u18 Z1296 18),Z4759,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5267 u84 84) u96 96),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u113 Z2953 113),Z5988,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4058 u86 86),Z7057,(R u28 Z573 28)⟩,⟨Z1480,(R Z4932 u84 84),Z1480,Z1480⟩,⟨Z2350,(R (R Z5377 u36 36) u86 86),Z2350,Z2350⟩,⟨(R u127 Z3154 127),Z6131,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4258 u86 86),(R Z7437 u104 104),(R u79 Z743 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5042,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2528 113),(R Z5606 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),Z6496,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R Z6543 u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z4322,Z7611,(R u15 Z766 15)⟩,⟨Z1808,(R Z5068 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2569 113),(R (R Z5709 u36 36) u96 96),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3637,Z6733,(R Z193 u84 84)⟩,⟨(R u18 Z1093 18),(R Z4558 u36 36),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2019,(R (R Z5193 u84 84) u86 86),Z2019,Z2019⟩,⟨(R u118 (R Z2803 u86 86) 118),Z5814,(R u118 (R Z2803 u86 86) 118),(R u118 (R Z2803 u86 86) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3826,(R Z6900 u70 70),(R u65 Z447 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z4855 u96 96),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u108 Z2225 108),(R Z5303 u84 84),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u106 Z3003 106),(R Z6032 u70 70),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z657 79),Z4116,Z7136,(R u79 Z657 79)⟩,⟨Z1507,Z4971,Z1507,Z1507⟩,⟨Z2382,Z5509,Z2382,Z2382⟩,⟨(R u118 Z3212 118),Z6250,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,Z6587,(R u1 Z37 1)⟩,⟨(R u18 (R Z885 u17 17) 18),(R Z4378 u96 96),(R Z7712 u104 104),(R u18 (R Z885 u17 17) 18)⟩,⟨(R Z1867 u104 104),Z5103,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2634 113),(R Z5730 u96 96),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z256,Z3675,Z6776,Z256⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4644,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2051 u36 36),(R Z5223 u84 84),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u127 Z2849 127),Z5867,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3875,(R Z6967 u70 70),(R u106 Z492 106)⟩,⟨(R u28 Z1397 28),Z4880,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5329 u86 86) u96 96),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3051 127),(R Z6070 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z690,Z4160,Z7171,Z690⟩,⟨Z1533,Z4994,Z1533,Z1533⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5541 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z6300,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,Z6628,(R u1 Z91 1)⟩,⟨(R Z966 u84 84),Z4462,Z7763,(R Z966 u84 84)⟩,⟨Z1919,(R Z5139 u96 96),Z1919,Z1919⟩,⟨Z2690,(R Z5758 u36 36),Z2690,Z2690⟩⟩,⟨⟨(R u79 Z328 79),Z3704,Z6835,(R u79 Z328 79)⟩,⟨Z1274,Z4724,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5247 u84 84) u96 96),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u88 Z2903 88),Z5939,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4006 u96 96),(R Z7003 u70 70),(R u15 Z525 15)⟩,⟨(R u28 Z1413 28),Z4918,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2330,(R Z5359 u86 86),Z2330,Z2330⟩,⟨(R u108 Z3109 108),(R Z6098 u70 70),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4212 u84 84) u96 96),(R Z7379 u104 104),(R Z721 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5019 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2504 u104 104),Z5579,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3261 127),Z6420,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z158,Z3589,Z6692,Z158⟩,⟨Z1032,(R Z4518 u96 96),Z7841,Z1032⟩,⟨(R Z1947 u54 54),Z5161,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z5784 u36 36),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z378 u24 24),Z3760,(R Z6863 u104 104),(R Z378 u24 24)⟩,⟨(R u28 (R u18 Z1302 18) 28),(R (R Z4774 u36 36) u84 84),(R u28 (R u18 Z1302 18) 28),(R u28 (R u18 Z1302 18) 28)⟩,⟨(R u106 Z2179 106),(R (R Z5273 u36 36) u84 84),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2961,Z5996,Z2961,Z2961⟩⟩,⟨⟨(R u108 Z595 108),Z4068,(R Z7075 u104 104),(R u108 Z595 108)⟩,⟨Z1490,(R Z4936 u84 84),Z1490,Z1490⟩,⟨Z2357,(R Z5384 u86 86),Z2357,Z2357⟩,⟨(R u127 Z3165 127),Z6140,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4266 u86 86),(R Z7446 u104 104),(R u79 Z747 79)⟩,⟨(R u106 Z1753 106),Z5050,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2532 113),Z5638,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),Z6504,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,Z6548,(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R Z4332 u36 36),Z7629,(R u79 Z786 79)⟩,⟨Z1815,(R Z5072 u84 84),Z1815,Z1815⟩,⟨Z2594,(R (R Z5714 u36 36) u96 96),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3644,Z6740,(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R Z4576 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2028 u104 104),(R (R (R Z5197 u84 84) u86 86) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2808 63),Z5832,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z455,Z3832,(R Z6928 u70 70),Z455⟩,⟨(R u28 Z1350 28),(R Z4862 u36 36),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5307 u84 84),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u106 Z3007 106),(R Z6043 u70 70),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z669,(R Z4128 u86 86),(R Z7145 u104 104),Z669⟩,⟨Z1511,Z4977,Z1511,Z1511⟩,⟨(R u106 Z2386 106),(R Z5522 u36 36),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u118 Z3218 118),Z6260,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3462,Z6599,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4408,Z7727,(R u18 (R Z889 u17 17) 18)⟩,⟨Z1892,Z5110,Z1892,Z1892⟩,⟨Z2647,(R Z5743 u96 96),Z2647,Z2647⟩⟩,⟨⟨Z267,Z3686,(R Z6786 u104 104),Z267⟩,⟨Z1236,Z4688,Z1236,Z1236⟩,⟨(R Z2055 u36 36),(R Z5230 u84 84),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2876,Z5871,Z2876,Z2876⟩⟩,⟨⟨(R u106 Z498 106),Z3880,(R Z6983 u70 70),(R u106 Z498 106)⟩,⟨(R u28 Z1401 28),Z4898,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2295,(R Z5338 u86 86),Z2295,Z2295⟩,⟨(R u127 Z3062 127),(R (R Z6075 u70 70) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,Z4174,Z7321,Z694⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5004 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5548 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z6311,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3527,(R Z6640 u104 104),(R u1 Z104 1)⟩,⟨(R u18 Z973 18),(R Z4472 u96 96),(R Z7781 u104 104),(R u18 Z973 18)⟩,⟨Z1924,(R Z5145 u96 96),Z1924,Z1924⟩,⟨(R Z2697 u84 84),(R Z5764 u36 36),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3722,Z6842,(R u79 Z340 79)⟩,⟨Z1286,Z4737,Z1286,Z1286⟩,⟨(R u106 Z2167 106),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2921 49),Z5951,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z543 79),Z4014,(R (R Z7016 u70 70) u104 104),(R u79 Z543 79)⟩,⟨Z1447,(R Z4923 u84 84),Z1447,Z1447⟩,⟨Z2340,(R (R (R Z5363 u36 36) u86 86) u96 96),Z2340,Z2340⟩,⟨Z3124,Z6108,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z728 15),(R Z4222 u84 84),Z7392,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5025,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2512 49),Z5583,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3267 63),Z6439,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3602,Z6708,(R Z166 u36 36)⟩,⟨(R Z1048 u17 17),(R Z4532 u96 96),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u118 Z1958 118),Z5166,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2744 113),Z5792,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z406,Z3764,Z6870,Z406⟩,⟨(R u18 Z1306 18),(R Z4781 u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u106 Z2187 106),(R Z5277 u84 84),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2986 u42 42),Z6007,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4080 u96 96),(R Z7100 u104 104),(R u108 Z606 108)⟩,⟨Z1494,(R (R Z4942 u36 36) u86 86),Z1494,Z1494⟩,⟨Z2364,(R Z5393 u86 86),Z2364,Z2364⟩,⟨Z3183,Z6148,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4276 u36 36) u86 86),(R Z7471 u104 104),(R u79 Z751 79)⟩,⟨Z1761,Z5054,Z1761,Z1761⟩,⟨(R u113 Z2536 113),(R Z5660 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z6520,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,Z6559,(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z4350,Z7693,(R u79 Z793 79)⟩,⟨Z1848,(R (R Z5077 u86 86) u96 96),Z1848,Z1848⟩,⟨(R u49 Z2598 49),(R Z5720 u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3661,Z6745,(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),Z4606,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2034,(R (R Z5203 u84 84) u86 86),Z2034,Z2034⟩,⟨(R u63 Z2820 63),Z5853,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3848,(R (R Z6939 u70 70) u104 104),(R Z482 u42 42)⟩,⟨Z1387,(R Z4866 u36 36),Z1387,Z1387⟩,⟨(R u108 Z2274 108),(R Z5311 u84 84),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3013,(R Z6058 u70 70),Z3013,Z3013⟩⟩,⟨⟨Z678,Z4138,(R Z7154 u104 104),Z678⟩,⟨Z1515,Z4982,Z1515,Z1515⟩,⟨Z2390,Z5528,Z2390,Z2390⟩,⟨(R u118 Z3223 118),Z6270,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3467,(R Z6604 u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨Z935,Z4420,Z7744,Z935⟩,⟨Z1897,(R Z5127 u96 96),Z1897,Z1897⟩,⟨(R Z2670 u36 36),(R Z5748 u96 96),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z300,Z3691,Z6792,Z300⟩,⟨(R Z1256 u17 17),Z4704,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R Z2104 u42 42),(R (R Z5236 u84 84) u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2884 u24 24),Z5890,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z502,Z3885,(R Z6989 u70 70),Z502⟩,⟨(R u28 Z1405 28),Z4907,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2304,(R (R Z5342 u36 36) u86 86),Z2304,Z2304⟩,⟨Z3073,(R Z6080 u70 70),Z3073,Z3073⟩⟩,⟨⟨Z703,Z4186,Z7349,Z703⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5009 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2469,Z5554,Z2469,Z2469⟩,⟨(R u127 Z3253 127),Z6328,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3538,(R Z6652 u104 104),(R u65 Z118 65)⟩,⟨Z980,Z4490,(R Z7802 u104 104),Z980⟩,⟨Z1929,(R Z5149 u36 36),Z1929,Z1929⟩,⟨(R u49 Z2712 49),(R Z5774 u36 36),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3738,Z6848,(R u79 Z346 79)⟩,⟨(R u28 Z1291 28),Z4750,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u106 Z2171 106),(R (R Z5263 u84 84) u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2943 113),Z5966,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4042,(R Z7024 u70 70),(R u79 Z557 79)⟩,⟨Z1470,(R (R Z4927 u36 36) u84 84),Z1470,Z1470⟩,⟨Z2344,(R (R Z5371 u86 86) u96 96),Z2344,Z2344⟩,⟨(R u63 Z3140 63),Z6125,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4246 u84 84),Z7422,(R u15 Z738 15)⟩,⟨Z1712,Z5032,Z1712,Z1712⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5599 u96 96),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3271 63),Z6447,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z178,Z3616,(R Z6720 u70 70),Z178⟩,⟨(R Z1070 u86 86),(R Z4540 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1978,Z5184,Z1978,Z1978⟩,⟨(R u118 Z2787 118),Z5803,(R u118 Z2787 118),(R u118 Z2787 118)⟩⟩,⟨⟨(R u1 Z421 1),Z3774,Z6880,(R u1 Z421 1)⟩,⟨Z1321,(R Z4790 u86 86),Z1321,Z1321⟩,⟨(R Z2210 u44 44),(R Z5283 u84 84),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2990 u42 42),Z6016,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z621 15),Z4090,Z7119,(R u15 Z621 15)⟩,⟨Z1499,(R Z4949 u86 86),Z1499,Z1499⟩,⟨(R Z2373 u42 42),(R Z5411 u86 86),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R Z3199 u54 54),Z6160,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4294 u86 86),(R Z7581 u104 104),(R u79 Z757 79)⟩,⟨Z1785,(R Z5059 u84 84),Z1785,Z1785⟩,⟨Z2541,(R Z5664 u36 36),Z2541,Z2541⟩,⟨Z3325,Z6530,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3351,Z6539,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R Z4308 u86 86),Z7594,(R u15 Z763 15)⟩,⟨Z1796,(R Z5064 u84 84),Z1796,Z1796⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5683,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3632,(R Z6728 u70 70),(R Z190 u84 84)⟩,⟨(R u18 Z1081 18),(R Z4552 u96 96),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2003,Z5189,Z2003,Z2003⟩,⟨(R u118 Z2800 118),Z5811,(R u118 Z2800 118),(R u118 Z2800 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,(R Z6895 u70 70),(R u65 Z440 65)⟩,⟨(R Z1337 u92 92),(R (R Z4849 u36 36) u96 96),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2218 108),(R Z5299 u84 84),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u106 Z2997 106),Z6028,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z647 79),Z4106,Z7127,(R u79 Z647 79)⟩,⟨Z1504,(R Z4968 u96 96),Z1504,Z1504⟩,⟨(R u106 Z2379 106),(R Z5463 u96 96),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u118 Z3208 118),Z6236,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,Z6572,(R u65 Z34 65)⟩,⟨(R u18 Z875 18),Z4366,(R Z7705 u104 104),(R u18 Z875 18)⟩,⟨(R u108 Z1859 108),(R Z5085 u86 86),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2624 113),(R Z5727 u96 96),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3670,(R Z6772 u104 104),(R Z244 u70 70)⟩,⟨(R u88 Z1218 88),Z4630,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2045,(R (R Z5212 u36 36) u84 84),Z2045,Z2045⟩,⟨(R u127 Z2841 127),Z5863,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z488,Z3868,(R Z6960 u70 70),Z488⟩,⟨Z1393,Z4874,Z1393,Z1393⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5316 u86 86) u96 96),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3045 127),(R Z6064 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z686,(R Z4152 u36 36),Z7162,Z686⟩,⟨Z1520,Z4989,Z1520,Z1520⟩,⟨Z2398,(R Z5538 u96 96),Z2398,Z2398⟩,⟨(R u63 Z3237 63),Z6284,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z6619,Z88⟩,⟨Z961,Z4450,(R Z7753 u104 104),Z961⟩,⟨Z1911,Z5136,Z1911,Z1911⟩,⟨Z2679,(R Z5755 u36 36),Z2679,Z2679⟩⟩,⟨⟨(R u15 Z317 15),Z3699,Z6829,(R u15 Z317 15)⟩,⟨Z1264,Z4716,Z1264,Z1264⟩,⟨(R u106 Z2115 106),(R Z5244 u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u118 Z2896 118),Z5930,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z512,(R Z3986 u86 86),(R Z6998 u70 70),Z512⟩,⟨(R u28 Z1410 28),Z4913,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2327,(R (R Z5352 u86 86) u96 96),Z2327,Z2327⟩,⟨(R u28 Z3086 28),(R Z6090 u70 70),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4202 u84 84),(R Z7363 u104 104),(R Z718 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5015 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2479 u44 44),Z5564,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3258 127),Z6410,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,Z6671,(R u65 Z130 65)⟩,⟨Z1023,Z4508,(R Z7827 u104 104),Z1023⟩,⟨Z1939,Z5157,Z1939,Z1939⟩,⟨(R Z2724 u54 54),(R Z5781 u36 36),(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨Z366,Z3756,Z6857,Z366⟩,⟨(R u18 Z1297 18),(R (R Z4768 u84 84) u86 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5268 u36 36) u84 84),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u113 Z2955 113),Z5991,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4060 u86 86),(R Z7061 u104 104),(R u28 Z579 28)⟩,⟨Z1481,(R Z4933 u84 84),Z1481,Z1481⟩,⟨Z2351,(R (R Z5378 u36 36) u86 86),Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z6132,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4259 u86 86),Z7440,(R u79 Z744 79)⟩,⟨(R Z1737 u42 42),Z5043,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2529 113),(R Z5607 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),Z6499,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z6544 u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z4326 u96 96),(R Z7615 u104 104),(R u15 Z767 15)⟩,⟨Z1812,(R Z5069 u84 84),Z1812,Z1812⟩,⟨(R u113 Z2570 113),(R (R Z5711 u36 36) u96 96),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z194,Z3639,Z6735,Z194⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4560 u36 36),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2024 u104 104),(R (R Z5194 u84 84) u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 (R Z2804 u86 86) 118),Z5823,(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3829,(R Z6917 u70 70),(R u65 Z449 65)⟩,⟨Z1341,(R Z4857 u96 96),Z1341,Z1341⟩,⟨Z2235,(R Z5304 u84 84),Z2235,Z2235⟩,⟨Z3004,(R Z6038 u70 70),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z658 79),Z4120,(R Z7138 u104 104),(R u79 Z658 79)⟩,⟨Z1508,Z4974,Z1508,Z1508⟩,⟨Z2383,(R Z5510 u96 96),Z2383,Z2383⟩,⟨Z3213,Z6252,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3456,Z6588,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 (R Z886 u17 17) 18),(R Z4380 u96 96),(R Z7714 u104 104),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1871,(R Z5104 u96 96),Z1871,Z1871⟩,⟨(R u113 Z2635 113),(R Z5731 u96 96),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z261,Z3677,Z6778,Z261⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4646,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2052 u36 36),(R (R Z5224 u84 84) u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z2850 127),Z5868,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3877,(R Z6968 u70 70),(R u106 Z495 106)⟩,⟨(R u28 Z1398 28),Z4881,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u108 Z2287 108),(R (R Z5330 u36 36) u86 86),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3056 127),(R Z6071 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z691,Z4168,Z7296,Z691⟩,⟨Z1536,Z5000,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5543 u36 36),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3243 63),Z6306,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R Z6631 u104 104),(R u1 Z92 1)⟩,⟨(R Z967 u84 84),Z4464,Z7765,(R Z967 u84 84)⟩,⟨Z1920,(R Z5140 u96 96),Z1920,Z1920⟩,⟨Z2694,(R Z5759 u36 36),Z2694,Z2694⟩⟩,⟨⟨(R u79 Z331 79),Z3706,Z6836,(R u79 Z331 79)⟩,⟨Z1282,Z4732,Z1282,Z1282⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5248 u36 36) u84 84),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2912,Z5942,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z530 15),(R Z4008 u96 96),(R (R Z7009 u70 70) u104 104),(R u15 Z530 15)⟩,⟨(R u28 Z1414 28),Z4919,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2331,(R Z5360 u86 86),Z2331,Z2331⟩,⟨(R u108 Z3111 108),(R Z6099 u70 70),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4214 u36 36) u84 84),(R Z7380 u104 104),(R Z722 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5020 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),Z5580,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R Z6424 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z162,Z3591,Z6699,Z162⟩,⟨Z1038,(R Z4520 u96 96),Z7850,Z1038⟩,⟨(R Z1948 u54 54),Z5162,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z5785 u36 36),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u88 Z385 88),Z3761,(R Z6865 u104 104),(R u88 Z385 88)⟩,⟨(R u28 (R u18 Z1303 18) 28),(R Z4775 u84 84),(R u28 (R u18 Z1303 18) 28),(R u28 (R u18 Z1303 18) 28)⟩,⟨(R u106 Z2180 106),(R (R Z5274 u36 36) u84 84),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2965,Z6000,Z2965,Z2965⟩⟩,⟨⟨(R u108 Z600 108),Z4070,Z7081,(R u108 Z600 108)⟩,⟨Z1491,(R Z4938 u86 86),Z1491,Z1491⟩,⟨Z2358,(R Z5386 u86 86),Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R Z6143 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4270 u86 86) u96 96),Z7450,(R u79 Z748 79)⟩,⟨(R u106 Z1755 106),Z5051,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2533 113),(R (R Z5653 u36 36) u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),Z6511,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,Z6555,(R u65 Z24 65)⟩,⟨(R u79 Z788 79),Z4334,Z7631,(R u79 Z788 79)⟩,⟨Z1817,(R Z5074 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2595 49),(R (R Z5715 u36 36) u96 96),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3645,(R Z6741 u104 104),(R u1 Z207 1)⟩,⟨(R Z1154 u24 24),(R Z4580 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2029,(R (R (R Z5198 u36 36) u84 84) u86 86),Z2029,Z2029⟩,⟨(R u63 Z2811 63),Z5833,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z459,Z3842,(R Z6929 u70 70),Z459⟩,⟨Z1381,(R Z4863 u36 36),Z1381,Z1381⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5308 u84 84),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u106 Z3008 106),(R Z6050 u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z671,Z4130,Z7148,Z671⟩,⟨Z1512,Z4978,Z1512,Z1512⟩,⟨(R u106 Z2387 106),Z5523,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3219,Z6264,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,Z6600,(R u1 Z42 1)⟩,⟨Z917,Z4414,Z7729,Z917⟩,⟨Z1893,Z5111,Z1893,Z1893⟩,⟨Z2665,(R Z5745 u96 96),Z2665,Z2665⟩⟩,⟨⟨Z269,Z3688,Z6787,Z269⟩,⟨Z1241,Z4694,Z1241,Z1241⟩,⟨Z2083,(R Z5231 u84 84),Z2083,Z2083⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z5879 u70 70),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z499,Z3881,(R Z6984 u70 70),Z499⟩,⟨(R u28 Z1402 28),Z4899,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2300,(R Z5339 u86 86),Z2300,Z2300⟩,⟨(R u127 Z3063 127),(R (R Z6076 u70 70) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z695,Z4176,Z7331,Z695⟩,⟨(R Z1549 u96 96),(R Z5006 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5549 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z6312,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,(R Z6643 u104 104),(R u65 Z115 65)⟩,⟨(R u18 Z974 18),(R Z4476 u36 36),Z7786,(R u18 Z974 18)⟩,⟨Z1925,(R Z5146 u96 96),Z1925,Z1925⟩,⟨(R Z2698 u84 84),(R Z5765 u36 36),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3724,Z6844,(R u79 Z341 79)⟩,⟨Z1287,(R Z4740 u96 96),Z1287,Z1287⟩,⟨(R u106 Z2168 106),(R (R Z5259 u84 84) u96 96),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2929 49),(R Z5955 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z544 79),Z4018,(R (R Z7018 u70 70) u104 104),(R u79 Z544 79)⟩,⟨Z1452,(R Z4924 u84 84),Z1452,Z1452⟩,⟨Z2341,(R (R Z5365 u86 86) u96 96),Z2341,Z2341⟩,⟨(R u63 Z3127 63),Z6112,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4234 u84 84),Z7396,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5026,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),Z5584,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),Z6440,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3613,(R Z6713 u70 70),(R Z167 u36 36)⟩,⟨Z1063,(R Z4534 u96 96),Z1063,Z1063⟩,⟨(R u118 Z1967 118),Z5167,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2745 113),Z5793,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3765,Z6871,(R u1 Z411 1)⟩,⟨Z1307,(R Z4782 u84 84),Z1307,Z1307⟩,⟨Z2189,(R Z5280 u84 84),Z2189,Z2189⟩,⟨Z2987,Z6008,Z2987,Z2987⟩⟩,⟨⟨(R u108 Z609 108),(R Z4084 u36 36),Z7104,(R u108 Z609 108)⟩,⟨Z1495,(R Z4943 u86 86),Z1495,Z1495⟩,⟨Z2368,(R Z5396 u86 86),Z2368,Z2368⟩,⟨Z3189,Z6155,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z753 79),(R Z4278 u86 86),(R Z7473 u104 104),(R u79 Z753 79)⟩,⟨Z1765,Z5056,Z1765,Z1765⟩,⟨(R u113 Z2537 113),(R Z5661 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z6522,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3413,Z6560,(R u65 Z28 65)⟩,⟨(R Z810 u96 96),Z4354,Z7694,(R Z810 u96 96)⟩,⟨(R u108 Z1852 108),(R (R Z5078 u36 36) u86 86),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2610 49),(R Z5721 u96 96),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3663,Z6747,(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),Z4608,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2038,(R (R Z5204 u84 84) u86 86),Z2038,Z2038⟩,⟨(R u63 Z2826 63),Z5855,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3849,(R Z6940 u70 70),(R Z483 u42 42)⟩,⟨(R Z1388 u92 92),(R Z4867 u36 36),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2276 108),(R Z5312 u84 84),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3018,(R Z6059 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z680,Z4142,(R Z7155 u104 104),Z680⟩,⟨Z1516,Z4983,Z1516,Z1516⟩,⟨(R u106 Z2391 106),Z5530,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3226,Z6272,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,Z6607,(R u65 Z63 65)⟩,⟨(R Z939 u17 17),Z4422,Z7745,(R Z939 u17 17)⟩,⟨Z1899,(R Z5128 u36 36),Z1899,Z1899⟩,⟨(R Z2671 u36 36),(R Z5749 u96 96),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u15 Z305 15),Z3692,Z6808,(R u15 Z305 15)⟩,⟨(R Z1259 u17 17),Z4708,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2105 u42 42),(R (R Z5237 u36 36) u84 84),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2885 u24 24) u54 54),Z5911,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u106 Z503 106),Z3915,(R Z6991 u70 70),(R u106 Z503 106)⟩,⟨(R u28 Z1406 28),Z4909,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2312,(R Z5343 u86 86),Z2312,Z2312⟩,⟨(R u28 Z3075 28),(R Z6085 u70 70),(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨Z707,Z4188,Z7350,Z707⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5010 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2475 u44 44),Z5555,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3254 127),Z6336,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,Z6659,(R u65 Z126 65)⟩,⟨(R u28 (R u18 Z984 18) 28),Z4494,Z7816,(R u28 (R u18 Z984 18) 28)⟩,⟨Z1931,(R Z5151 u36 36),Z1931,Z1931⟩,⟨(R u49 Z2713 49),(R Z5775 u36 36),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z349,Z3739,Z6850,Z349⟩,⟨(R u28 Z1292 28),(R Z4751 u84 84),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u106 Z2172 106),(R (R Z5264 u84 84) u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2946 113),Z5968,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z562,Z4044,(R Z7031 u70 70),Z562⟩,⟨Z1471,(R Z4928 u84 84),Z1471,Z1471⟩,⟨Z2345,(R (R Z5372 u86 86) u96 96),Z2345,Z2345⟩,⟨(R u127 Z3151 127),Z6127,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4250 u84 84),Z7434,(R u15 Z739 15)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5033,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2525 113),(R Z5600 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),Z6448,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z180,Z3617,(R Z6721 u70 70),Z180⟩,⟨(R Z1071 u86 86),(R Z4542 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1984,Z5185,Z1984,Z1984⟩,⟨(R u118 Z2790 118),Z5807,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u1 Z424 1),Z3793,Z6882,(R u1 Z424 1)⟩,⟨Z1324,(R Z4815 u96 96),Z1324,Z1324⟩,⟨(R Z2211 u44 44),(R Z5284 u84 84),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2991 u42 42),Z6019,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z622 15),Z4092,Z7120,(R u15 Z622 15)⟩,⟨Z1500,(R Z4950 u86 86),Z1500,Z1500⟩,⟨(R u106 Z2375 106),(R Z5414 u86 86),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3200,Z6166,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z759 15),(R Z4296 u86 86),Z7584,(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),(R Z5060 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2543 49),(R Z5666 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z6532,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35888 ok35888)
