import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s35145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 103359999082532) (lf 57349)) (node (lf 1564823) (lf 131955758227542) (lf 1564823) (lf 1564823)) (node (lf 12027736550504384708614) (lf 1080969476167958586) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 197919140266084) (lf 111063492804676) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 9731907719) (lf 3391835) (lf 93465736675370) (lf 9731907719)) (node (lf 11745452171) (lf 1080969473349386256) (lf 11745452171) (lf 11745452171)) (node (lf 184723389923344) (lf 860285394489851912) (lf 184723389923344) (lf 184723389923344)) (node (lf 16443662547) (lf 801715503818375176) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398537) (lf 864780748316999696) (lf 1098976173398622258) (lf 44533509398537)) (node (lf 7852236837) (lf 1117012562409111576) (lf 7852236837) (lf 7852236837)) (node (lf 1549304248486510616) (lf 936830092729516052) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8389615707) (lf 6789203536828359393292) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378259) (lf 16107503779) (lf 1946378259) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 1135009371954053178) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471083827036192) (lf 1004423674323501094) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050865) (lf 1044916484390289428) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335431) (lf 3506491) (lf 1044943972181000228) (lf 1335431)) (node (lf 10805813393) (lf 136355549307000) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 9298122889031309770816) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 7248535620) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624254603) (lf 3260771) (lf 1098979471933243440) (lf 13624254603)) (node (lf 26941189349415) (lf 92369445945368) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206673) (lf 1044909887320743944) (lf 15101206673) (lf 15101206673)) (node (lf 16980549875) (lf 1098953083654111240) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 13087604760) (lf 1044936275599753272) (lf 3422724115)) (node (lf 101717107859607) (lf 131952670900252) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 101159298072612) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 81367081975828) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 963877534855512118) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 1117012565630582874) (lf 16980091067) (lf 16980091067)) (node (lf 1925349) (lf 122607894986800) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 91265370996772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 1044956066809085988) (lf 4630683653)) (node (lf 1368103) (lf 756690508969115664) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 9298167932724164952142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 200119438647402) (lf 990902981514461258) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 10537246859) (lf 3252619) (lf 134148203774000) (lf 10537246859)) (node (lf 167129056133136) (lf 16107503640) (lf 167129056133136) (lf 167129056133136)) (node (lf 133605361377491) (lf 76972189843468) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 74774039003144) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946361877) (lf 138549404860440) (lf 990895278289256508) (lf 1946361877)) (node (lf 66524279136281) (lf 9298023790048298139676) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 115455096930340) (lf 15101305051) (lf 15101305051)) (node (lf 1139548161054572732) (lf 6789167512429386874900) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121508719730843) (lf 131953878917178) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222010417) (lf 1080966176827719726) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852597349) (lf 1004418177570586674) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 108856349163556) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 9002857875967457067046) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 1116985076229275664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644899552838074382) (lf 1117024664016584800) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192074449) (lf 120953527591004) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745239183) (lf 3383707) (lf 846774591044419634) (lf 11745239183)) (node (lf 3825623077) (lf 1116994970222805016) (lf 3825623077) (lf 3825623077)) (node (lf 48934106587159) (lf 860278798225293332) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554793) (lf 945832893064970252) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642887) (lf 131952335355932) (lf 134148203937860) (lf 14429642887)) (node (lf 33539064487979) (lf 131953073651758) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 134155384815652) (lf 16980353181) (lf 16980353181)) (node (lf 2056383) (lf 801722104780570644) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 1116999922857476160) (lf 778273) (lf 778273)) (node (lf 565315) (lf 8265006136212335362102) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 1004423675531460664) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 97863783039012) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548869) (lf 3162419) (lf 1098981670956531748) (lf 548869)) (node (lf 8191210140627507527822) (lf 1008926176385433690) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893165191) (lf 8265105217603160948794) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 122609505796164) (lf 16175145191) (lf 16175145191))) (node (node (lf 11342585993) (lf 3244381) (lf 97861098684464) (lf 11342585993)) (node (lf 15771984011) (lf 1080981567977472016) (lf 15771984011) (lf 15771984011)) (node (lf 16174948559) (lf 1004403881100640264) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 891787497707962376) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 963877532305375248) (lf 846777890921480248) (lf 82209907429036952849072140)) (node (lf 11363716799950966112276) (lf 1135030259721961496) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 51133398212635) (lf 1044916484390510612) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 828739303156154380) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 138549740724348) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 1116998271979421760) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 122606687453222) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018081) (lf 9002947938064399990804) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335443) (lf 3408193) (lf 1098989367538040868) (lf 1335443)) (node (lf 15100813457) (lf 138554572824700) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 1080987068756918336) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 134155384815684) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624369291) (lf 3228009) (lf 990895278289027120) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 981870486713761816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 666609717040283660) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 801715506368626696) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 107214866432024) (lf 936852081955340348) (lf 10134659219)) (node (lf 135801968320663) (lf 1080959578549895196) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 122608163455012) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 81368424153108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 131954483052598) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472861) (lf 1135030262674980960) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 14965833776) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 93461709930532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 801731996492890150) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 7084252365015470014480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832771213) (lf 1080983771698380886) (lf 14832771213) (lf 14832771213)) (node (lf 7449960527) (lf 945870277333106768) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537279629) (lf 3449251) (lf 111056580591664) (lf 10537279629)) (node (lf 3959840787) (lf 963865983540641816) (lf 3959840787) (lf 3959840787)) (node (lf 8929206034056095482002) (lf 909804096918732812) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 74774039166984) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 819744752848519196) (lf 1098987168514752580) (lf 10537312403)) (node (lf 66524816023577) (lf 9150548916650155622428) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353243) (lf 14965997604) (lf 16980353243) (lf 16980353243)) (node (lf 1056863) (lf 846758097833033748) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682637) (lf 1135009371618508858) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 9298086850338686091310) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 1044932977064927282) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 5905973284) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 91266713419814) (lf 13355901063)) (node (lf 128105521160329) (lf 9297942718657935556624) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858267791) (lf 122606687084582) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507124957392) (lf 134155384815724) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 11745222791) (lf 3539327) (lf 8560136024794692288562) (lf 11745222791)) (node (lf 4094058517) (lf 1116998268757737496) (lf 4094058517) (lf 4094058517)) (node (lf 135804116066455) (lf 801722103908155412) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 1098955282677268492) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31337759285257) (lf 1134996726765027356) (lf 1099005860212703300) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 864791195288076342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 1004400584578973734) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 7674674278363839266836) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 963883583041880142) (lf 778263) (lf 778263)) (node (lf 1630403) (lf 1080977172481032246) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1099000916973879352) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 891813885987192868) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 115454224400420) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 1135026963804553306) (lf 4362346525) (lf 4362346525)) (node (lf 15638077639) (lf 1080987068354265146) (lf 15638077639) (lf 15638077639)) (node (lf 16175145189) (lf 14965997636) (lf 16175145189) (lf 16175145189))) (node (node (lf 1812045835) (lf 3408225) (lf 1098976173398310960) (lf 1812045835)) (node (lf 129205167022219) (lf 9150566924451595370512) (lf 129205167022219) (lf 129205167022219)) (node (lf 14027448465) (lf 891787499385962504) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 990866690986508296) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 131952335257616) (lf 936849882932084792) (lf 114908697043081)) (node (lf 65424767508519) (lf 783718704608559132) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825607806998102042) (lf 122606686879780) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846315739) (lf 909804095509397516) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 131953072652323) (lf 12550643867) (lf 12550643867)) (node (lf 4362575901) (lf 1117005968560816206) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 1004403883382341674) (lf 876645) (lf 876645)) (node (lf 17248821441) (lf 1098959680724369428) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3547567) (lf 1044949469739221028) (lf 872488965)) (node (lf 303139) (lf 819734300642705424) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 1135039060378615872) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 122608834773062) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 3178861) (lf 108856349327408) (lf 15944059559947)) (node (lf 855780147877691534) (lf 1134992876326060056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512453668770955282) (lf 860278797688422412) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 7674674271766769500168) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 117658683621400) (lf 103361341325372) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1080963976596471836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 108864469516324) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245757) (lf 81369766330388) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280076) (lf 864793393975787578) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 6863008546213539004462) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1004406082942500914) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 936842186350477348) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 990883183661023270) (lf 4764803079)) (node (lf 100616656707719) (lf 9150287701274697891856) (lf 100616656707719) (lf 100616656707719)) (node (lf 120960239353996) (lf 1117024663345496150) (lf 120960239353996) (lf 120960239353996)) (node (lf 16175194319) (lf 122609640079442) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155205) (lf 3219847) (lf 134148203937840) (lf 1155205)) (node (lf 133602945163411) (lf 864791188308672536) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443482261) (lf 76972190007308) (lf 16443482261) (lf 16443482261)) (node (lf 66528305946681) (lf 666609715228344332) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691192343) (lf 878307490923020316) (lf 114355115524164) (lf 3691192343)) (node (lf 136902151184553) (lf 9150593952646429409308) (lf 136902151184553) (lf 136902151184553)) (node (lf 16980386013) (lf 127556167467044) (lf 16980386013) (lf 16980386013)) (node (lf 2105595) (lf 1044916484390125588) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730837) (lf 963877535526600768) (lf 121508719730837) (lf 121508719730837)) (node (lf 141300197728441) (lf 9298122879135705120814) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 105015709040696) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 134148203610148) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271623) (lf 3359063) (lf 93463052156970) (lf 13745036271623)) (node (lf 1044936279962468488) (lf 9150404794865009737744) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8191291231262545068174) (lf 630578720997998600) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 8117197971152999383048) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 16107462723) (lf 97862441009202) (lf 1187857)) (node (lf 7852154901) (lf 1117005965339246616) (lf 7852154901) (lf 7852154901)) (node (lf 1108007568553853078) (lf 1004403881905946644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445854497302812360888) (lf 801717702841729036) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48932092846089) (lf 102265857007674) (lf 9003002014245277368400) (lf 48932092846089)) (node (lf 103916399583387) (lf 1116992774421282870) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 122606687125542) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 7674692292762348781588) (lf 2105473) (lf 2105473))) (node (node (lf 1319055) (lf 131955221356622) (lf 1319055) (lf 1319055)) (node (lf 178125514752004) (lf 8265123229802647207990) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040911015) (lf 1004411581171810364) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 101160975794212) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 7248314404) (lf 1335429)) (node (lf 6509830169) (lf 1117015865977405536) (lf 6509830169) (lf 6509830169)) (node (lf 15570960582) (lf 1135039059975962682) (lf 15570960582) (lf 15570960582)) (node (lf 16712081641) (lf 127556167467076) (lf 16712081641) (lf 16712081641))) (node (node (lf 5033517067) (lf 3514795) (lf 936849882931986480) (lf 5033517067)) (node (lf 1392780) (lf 9298167898639304491024) (lf 1392780) (lf 1392780)) (node (lf 1843409) (lf 945830694914506760) (lf 1843409) (lf 1843409)) (node (lf 8389566565) (lf 801715503818473480) (lf 8389566565) (lf 8389566565))) (node (node (lf 936836693155233928) (lf 1135014318145765392) (lf 1044936275599589432) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 927833892684677148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139035) (lf 12818186276) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 1044912086343778316) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 1116999921649516590) (lf 12550627467) (lf 12550627467)) (node (lf 12953559227) (lf 1117010366607327318) (lf 12953559227) (lf 12953559227)) (node (lf 942187) (lf 1004411579963850794) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 846767993437601828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 120952453791780) (lf 1409392645)) (node (lf 1368227) (lf 1008885487810838544) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 8265123242996786741326) (lf 15772246155) (lf 15772246155)) (node (lf 1126030764498567338) (lf 1099000917913403462) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1206980094170578948) (lf 3342701) (lf 5906137136) (lf 1206980094170578948)) (node (lf 8781505959233624260750) (lf 105564391079960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 801717705861644300) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 9002857859474782650376) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 123158389325848) (lf 936852082492309564) (lf 14161436819)) (node (lf 3825655833) (lf 9297996768450533867548) (lf 3825655833) (lf 3825655833)) (node (lf 1567305453124927516) (lf 122609103093796) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139104664395965) (lf 747678905225494548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186389) (lf 963877535123947578) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 1080963977804431406) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 1004411580500721714) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 97859890708516) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 801731997700866086) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 864783497096069136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523139655) (lf 9150593986731289870426) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 127550328922200) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3441021) (lf 828760193877082162) (lf 5301739535)) (node (lf 1089971177395601554) (lf 1135007169977434136) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16376365204) (lf 76973062479884) (lf 16376365204) (lf 16376365204)) (node (lf 113643749955258445950812216) (lf 828739301008506892) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838921751) (lf 963877533110681628) (lf 115454627168324) (lf 5838921751)) (node (lf 136351858475176) (lf 9298275991627431346204) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218653) (lf 7248535588) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 801722102096216084) (lf 2105535) (lf 2105535))) (node (node (lf 8117414155484147122316) (lf 1008913531800387648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 9298167915131978907694) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 1004417078461595704) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 909824986230177828) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188959098322862084) (lf 3178841) (lf 909820588183814186) (lf 1188959098322862084)) (node (lf 10994736881380318601250) (lf 1080966174814453776) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1712209) (lf 74773166325768) (lf 1712209) (lf 1712209)) (node (lf 7986896979) (lf 666607516205088776) (lf 7986896979) (lf 7986896979))) (node (node (lf 44533509398543) (lf 92369916657680) (lf 1098976173398458418) (lf 44533509398543)) (node (lf 3825508373) (lf 1117010363385823256) (lf 3825508373) (lf 3825508373)) (node (lf 66526426882073) (lf 122605479165972) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410180968632) (lf 76971719917580) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 84628054252196339615170568) (lf 113262785265742) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7010609527555859234970) (lf 981886984623177786) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 70925010280529) (lf 936839988334166054) (lf 70925010280529) (lf 70925010280529)) (node (lf 8658034785) (lf 891794094777991188) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 981902379597906006) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 108864469516356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195179) (lf 1098979471933243428) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 990895278289027108) (lf 90117)) (node (lf 1826967) (lf 1117010368419266646) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 9298023806540972556346) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843598311524) (lf 111057050353732) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11342520455) (lf 3490139) (lf 93465736839210) (lf 11342520455)) (node (lf 15772016811) (lf 9150449830861283524624) (lf 15772016811) (lf 15772016811)) (node (lf 184724396580880) (lf 801715506838388744) (lf 184724396580880) (lf 184724396580880)) (node (lf 16443662515) (lf 828737101985251336) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509529617) (lf 878307490117713936) (lf 9003056040948131495986) (lf 44533509529617)) (node (lf 7852236821) (lf 1135026961187029016) (lf 7852236821) (lf 7852236821)) (node (lf 1794139) (lf 945837291984273428) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 801717704049704972) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 16107724968) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 963875884648546368) (lf 1548349) (lf 1548349)) (node (lf 141302345474209) (lf 1044940128051331110) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050849) (lf 81371108769812) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597575) (lf 3522875) (lf 936859778536783908) (lf 1597575)) (node (lf 12953329821) (lf 136355548954691) (lf 12953329821) (lf 12953329821)) (node (lf 50033081278475) (lf 8265123235300205346880) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925227) (lf 14966161476) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3309923) (lf 103358656905264) (lf 11476787339)) (node (lf 61026184060971) (lf 819740897712504856) (lf 61026184060971) (lf 61026184060971)) (node (lf 16174948497) (lf 74774039224328) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028069) (lf 6789203534629336137736) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 107214061027352) (lf 1098979471933505592) (lf 5570207763)) (node (lf 135802102669479) (lf 1116985077034582044) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 105015708942372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 801722100888141844) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944730714125) (lf 1008906383028650038) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021021) (lf 1135026964140097626) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 4563918896) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 1044926379994693668) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 127550597431332) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 6420169578360718196752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832771275) (lf 1117024662808625230) (lf 14832771275) (lf 14832771275)) (node (lf 1639378441399517284) (lf 990902975072010314) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537246859) (lf 3375481) (lf 990900775847247920) (lf 10537246859)) (node (lf 167130062790672) (lf 136350717116440) (lf 167130062790672) (lf 167130062790672)) (node (lf 120410953375891) (lf 122604942295052) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 1098953083654275080) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893637) (lf 138551552344088) (lf 1098981670956761148) (lf 1677893637)) (node (lf 4362543129) (lf 8265069172313467502620) (lf 4362543129) (lf 4362543129)) (node (lf 1810651) (lf 122609640030244) (lf 1810651) (lf 1810651)) (node (lf 1153060609204125884) (lf 765693305077186580) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 88521223348365) (lf 131954483085370) (lf 88521223348365) (lf 88521223348365)) (node (lf 70922862534705) (lf 1080969475362652206) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047258181) (lf 105015306551346) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 111055640854564) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 936839987327434790) (lf 11208351879)) (node (lf 101716168335497) (lf 1134999474738790416) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300615) (lf 1135039062526099552) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419314385) (lf 127556167499880) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892722831) (lf 3408255) (lf 7674692309255023198258) (lf 13892722831)) (node (lf 3825623061) (lf 1135009369000722456) (lf 3825623061) (lf 3825623061)) (node (lf 48934106488855) (lf 747678908379611156) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554745) (lf 76971719819276) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429905047) (lf 131954482839580) (lf 1044956066809086020) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 1116988376374771758) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826911) (lf 860280998456541222) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 9002812830075578630164) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 1135012670153392192) (lf 221207) (lf 221207)) (node (lf 581699) (lf 1080969475899523126) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 1044940129259290680) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 1098976173398310948) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 90119) (lf 3375413) (lf 108856349327396) (lf 90119)) (node (lf 1318945) (lf 131956026400858) (lf 1318945) (lf 1318945)) (node (lf 15503909063) (lf 1080981570796044346) (lf 15503909063) (lf 15503909063)) (node (lf 16712016103) (lf 115455096930372) (lf 16712016103) (lf 16712016103))) (node (node (lf 756683911430455428) (lf 3277149) (lf 936846584397054000) (lf 756683911430455428)) (node (lf 102816082649227) (lf 9150548910053085855760) (lf 102816082649227) (lf 102816082649227)) (node (lf 14027448465) (lf 105012487815176) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 936823494652755976) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072136) (lf 981874338628845584) (lf 9002857885863061717048) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 136355548954648) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 122605479493652) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599019) (lf 9002839847275296391180) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957988797898440714) (lf 138551552704636) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094124061) (lf 1135012670488936512) (lf 4094124061) (lf 4094124061)) (node (lf 9445746397716005126304) (lf 1098983323579875366) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249018049) (lf 1044916484390453268) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597587) (lf 3440961) (lf 945870276460675108) (lf 1597587)) (node (lf 15101075617) (lf 1135043456478969976) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 9150593972437638709312) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 1004413780866187334) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3260777) (lf 1044938474622779440) (lf 13624500363)) (node (lf 96218744414351) (lf 1008892084880637976) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668972421186) (lf 105012755988492) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1135043461982863588) (lf 9002812823478508863496) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 105564055535640) (lf 103359999148092) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 9297942725255005323292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 12818350116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 891794094777729044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 1116999922186387510) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 136355549347960) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 122609103093808) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 828755793682972708) (lf 3293449) (lf 3293449)))) (node (node (node (lf 81373256810629) (lf 3162443) (lf 828753594659766310) (lf 81373256810629)) (node (lf 100617059377319) (lf 8043483056850111528976) (lf 100617059377319) (lf 100617059377319)) (node (lf 14765654218) (lf 9150566962934502342742) (lf 14765654218) (lf 14765654218)) (node (lf 7449731119) (lf 990906273606893648) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187981) (lf 3506553) (lf 990906273405468720) (lf 1187981)) (node (lf 92487031319406406267060242) (lf 1008901980485435416) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16443482323) (lf 936825694683004940) (lf 16443482323) (lf 16443482323)) (node (lf 70926621122649) (lf 1098953083654438920) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 111056580591684) (lf 10537312389)) (node (lf 106115288719529) (lf 1080983767806066716) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832853149) (lf 120959097602084) (lf 14832853149) (lf 14832853149)) (node (lf 1007735) (lf 81368424251412) (lf 1007735) (lf 1007735))) (node (node (lf 121508719763613) (lf 1135014320964337722) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288176160) (lf 8265105211006091182126) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693605) (lf 122607492759602) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 120952453464100) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 1098969576328691750) (lf 13356032135)) (node (lf 101166412513416) (lf 7084369458605781860368) (lf 101166412513416) (lf 101166412513416)) (node (lf 113813078204559) (lf 122607492390962) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541456) (lf 630578717038575624) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892706439) (lf 89620667195420) (lf 9002857882564526833714) (lf 13892706439)) (node (lf 7852236851) (lf 1135012667535654936) (lf 7852236851) (lf 7852236851)) (node (lf 1108007568553951430) (lf 1004400583371014164) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641238713) (lf 747674508521160716) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 48929945329673) (lf 1135014318951071772) (lf 134148204101700) (lf 48929945329673)) (node (lf 103916399648939) (lf 963870387090407478) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 860288695038050342) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 828743702544842772) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 1008919577168183374) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 105015977476156) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 909828284765110308) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 5906137124) (lf 1106053)) (node (lf 6509830173) (lf 131956429054048) (lf 6509830173) (lf 6509830173)) (node (lf 14027382921) (lf 9150593969139103825978) (lf 14027382921) (lf 14027382921)) (node (lf 16712016101) (lf 120952655151172) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885787659) (lf 3440993) (lf 846777889042399280) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 9298140877041540218896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 1004411577682149384) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727597867123) (lf 1044909887320260616) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 720655664502898824) (lf 131954482741264) (lf 945857082321043512) (lf 720655664502898824)) (node (lf 93694038668630720082395158) (lf 819747501627588636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439179) (lf 105014769303588) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 936825693676273676) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 131953073610798) (lf 14698127515) (lf 14698127515)) (node (lf 8389140541) (lf 981902377785966678) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 105014769516586) (lf 942181) (lf 942181)) (node (lf 9482761497348356702400) (lf 91262686642212) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 114356457701412) (lf 1409359877)) (node (lf 319523) (lf 837748699420622864) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 8043744299713359953998) (lf 13893197963) (lf 13893197963)) (node (lf 16846250187) (lf 1044943972181205062) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3195245) (lf 111055641018416) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 95668786282520) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222074355730) (lf 747674510333100044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 9002839845076273135624) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 117660831105048) (lf 1098981670956597308) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7084387479601361141788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 108858027065380) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067049149) (lf 1044916484390027284) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663780156267462668) (lf 878307492936286266) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 7084369475098456277038) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 105015306387506) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 93464394285092) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 1044926379994775590) (lf 4764852231)) (node (lf 127005875314855) (lf 9297861653864642740240) (lf 127005875314855) (lf 127005875314855)) (node (lf 14765605004) (lf 1135039061855010902) (lf 14765605004) (lf 14765605004)) (node (lf 16175194287) (lf 1044950569250971730) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286285) (lf 3375485) (lf 6936804531906789441586) (lf 1286285)) (node (lf 133603213598867) (lf 1008906378532012056) (lf 133603213598867) (lf 133603213598867)) (node (lf 16376365266) (lf 122604942458892) (lf 16376365266) (lf 16376365266)) (node (lf 70926621024345) (lf 747674506507878412) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5838675991) (lf 927831143905607708) (lf 1044949469739221060) (lf 5838675991)) (node (lf 105565532897448) (lf 9298167905236374257692) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101304989) (lf 127550328922148) (lf 15101304989) (lf 15101304989)) (node (lf 2105591) (lf 1098959680723877908) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730829) (lf 981890282822516800) (lf 121508719730829) (lf 121508719730829)) (node (lf 141300197728417) (lf 1080983769014026286) (lf 141300197728417) (lf 141300197728417)) (node (lf 16443580645) (lf 122607895085112) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 828760191729549348) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271621) (lf 3424599) (lf 93464394334250) (lf 13745036271621)) (node (lf 127555698237576) (lf 9297978747454954586128) (lf 127555698237576) (lf 127555698237576)) (node (lf 8781650092566125297806) (lf 666607518017028104) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986913395) (lf 666607514057605128) (lf 7986913395) (lf 7986913395))) (node (node (lf 26939175854093) (lf 138549404860483) (lf 990889780730953778) (lf 26939175854093)) (node (lf 4094107685) (lf 981902372551442456) (lf 4094107685) (lf 4094107685)) (node (lf 9076798001593970114710) (lf 1004406080929234964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 828739301008605196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84626873552489231146975240) (lf 107214867333178) (lf 1098992666073202768) (lf 84626873552489231146975240)) (node (lf 138001394393259) (lf 1135007172930797622) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 1004411579695415334) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 846758099712180244) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 1117005970372755534) (lf 1564833) (lf 1564833)) (node (lf 1459221259480481796) (lf 1080983769550897206) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 1004418178241675324) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 990893079265738788) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 134148203773988) (lf 1597573)) (node (lf 4362346513) (lf 1135030262339436640) (lf 4362346513) (lf 4362346513)) (node (lf 13960265864) (lf 8265069192104676802624) (lf 13960265864) (lf 13960265864)) (node (lf 136905372803241) (lf 127550328922180) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9597722763) (lf 3539297) (lf 101160975794224) (lf 9597722763)) (node (lf 12617859212) (lf 1117024658647875600) (lf 12617859212) (lf 12617859212)) (node (lf 1974481) (lf 1004418174752014344) (lf 1974481) (lf 1974481)) (node (lf 13724936103172250681444) (lf 828737101985349640) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 936836693155217544) (lf 89620666875928) (lf 101162318069816) (lf 936836693155217544)) (node (lf 101717107957927) (lf 963862689703706652) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 105015306240036) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 76973062258700) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 878304194132918326) (lf 14698111115) (lf 14698111115)) (node (lf 106115557187741) (lf 1135024765116842070) (lf 106115557187741) (lf 106115557187741)) (node (lf 876611) (lf 122607492284464) (lf 876611) (lf 876611)) (node (lf 3227907) (lf 91264028819492) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 127550328864804) (lf 2483134469)) (node (lf 1400995) (lf 131951059206160) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 1080983771161509966) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441399517284) (lf 936859779543466058) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1206980094371930116) (lf 3285391) (lf 120952453627952) (lf 1206980094371930116)) (node (lf 35737416622097) (lf 113260972589080) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309248211) (lf 1004400582834143244) (lf 16309248211) (lf 16309248211)) (node (lf 16712130743) (lf 936823494653018120) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 16107462680) (lf 8117504244514963456060) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 8043645193033766928412) (lf 8120639543) (lf 8120639543)) (node (lf 12839492374438441861148) (lf 114362027737124) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606975708) (lf 6789149498030877360148) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572230805) (lf 981891933633462330) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 9150404811357684154414) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 1004413779524010034) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 101158828245028) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 7674647266661679644710) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 963862688898400272) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028197556295) (lf 1117024663613931610) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 7248535640) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 3506557) (lf 8117396152626348228658) (lf 5301985295)) (node (lf 1089973376418857106) (lf 963872580610506776) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1761367) (lf 1098983321835044876) (lf 1761367) (lf 1761367)) (node (lf 113643491687329514818043960) (lf 76970377641996) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282159251) (lf 981874339434151964) (lf 120952453791812) (lf 12282159251)) (node (lf 1116998273120780456) (lf 819750800967778350) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2072797) (lf 14966161444) (lf 2072797) (lf 2072797)) (node (lf 2056439) (lf 7674647256766074994708) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615890572) (lf 131954281570368) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 1117024660661141550) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274567) (lf 1004418177973239864) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 936846584397053988) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188963496369373188) (lf 3211609) (lf 936842186350690346) (lf 1188963496369373188)) (node (lf 10994736874783047434250) (lf 9150422809263519252496) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412305) (lf 122604673597448) (lf 53331750412305) (lf 53331750412305)) (node (lf 7718199347) (lf 9002677715489687502856) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175837705) (lf 107213659176976) (lf 8560226096787239862322) (lf 26939175837705)) (node (lf 7852204069) (lf 1135024762163740696) (lf 7852204069) (lf 7852204069)) (node (lf 66526963769369) (lf 891794096455729172) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056315) (lf 990868890009862156) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210760) (lf 117659019796566) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150620029098) (lf 1008908582387449914) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537232) (lf 1004417077253636134) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658034753) (lf 909808493555908628) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 1008923975214694486) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511682) (lf 1117024661198012470) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 108858027065412) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 103358656905252) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 1044938474622779428) (lf 155653)) (node (lf 1564815) (lf 1135024766928781398) (lf 1564815) (lf 1564815)) (node (lf 14430101703) (lf 8265069188806141919290) (lf 14430101703) (lf 14430101703)) (node (lf 197920146923622) (lf 122609103093828) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 9731907717) (lf 3539291) (lf 828760191729549360) (lf 9731907717)) (node (lf 12550758539) (lf 9298023783451228373008) (lf 12550758539) (lf 12550758539)) (node (lf 1712335) (lf 1004400582565707784) (lf 1712335) (lf 1712335)) (node (lf 16577880275) (lf 846751500763168776) (lf 16577880275) (lf 16577880275))) (node (node (lf 82208726765350394861289480) (lf 927831143100301328) (lf 1098976173398786098) (lf 82208726765350394861289480)) (node (lf 7852040213) (lf 131956428505112) (lf 7852040213) (lf 7852040213)) (node (lf 51133398278219) (lf 1004418175557320724) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 828739301813977100) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107144219) (lf 136350717468792) (lf 6107144219) (lf 6107144219)) (node (lf 4362575931) (lf 1008911880922333248) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564942032) (lf 1044926379995160614) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249050817) (lf 1098959680724041748) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1204363) (lf 3350935) (lf 111056580591652) (lf 1204363)) (node (lf 15100813469) (lf 136355549569144) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 1080983770221985856) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449976939) (lf 134153237332036) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3178857) (lf 891816085010481200) (lf 13624270987)) (node (lf 61026184060967) (lf 864776894657298456) (lf 61026184060967) (lf 61026184060967)) (node (lf 16175079633) (lf 1098983321566609416) (lf 16175079633) (lf 16175079633)) (node (lf 16980582645) (lf 801715505026449416) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570256915) (lf 107214597963800) (lf 9003002001051137835064) (lf 5570256915)) (node (lf 100617327796375) (lf 1134999475544096796) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 122607894986788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 828743699055018004) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18143888187405) (lf 1008913531129298998) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 131956429095008) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 12818350128) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 91266713174052) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 1099005860212703268) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 6715317483540607893520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027415693) (lf 1135039061318139982) (lf 14027415693) (lf 14027415693)) (node (lf 200119438647396) (lf 111057922941002) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 1155211) (lf 3408249) (lf 1044943972181000240) (lf 1155211)) (node (lf 1466419) (lf 138549740404760) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 891789698409218060) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 9002902895471056437256) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946329093) (lf 92369916755996) (lf 936857579513495620) (lf 1946329093)) (node (lf 8120705081) (lf 1080977170736201756) (lf 8120705081) (lf 8120705081)) (node (lf 16980353243) (lf 12818513956) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 801722100888240148) (lf 1056891) (lf 1056891))) (node (node (lf 103914654638229) (lf 1116994973108994106) (lf 103914654638229) (lf 103914654638229)) (node (lf 96716463925156082222497824) (lf 9298023799943902789678) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047258149) (lf 122607492595762) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 114354578391076) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3342673) (lf 91265371242534) (lf 13355835527)) (node (lf 128105521160359) (lf 8264925050528321617936) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300559) (lf 9298276029010826690656) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731804368) (lf 127550597431391) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11745222795) (lf 3441023) (lf 846774592386596914) (lf 11745222795)) (node (lf 7852204083) (lf 1008911876090232856) (lf 7852204083) (lf 7852204083)) (node (lf 65426915254295) (lf 1004393986301149204) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775456441) (lf 1044912086343516172) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963870385950048390) (lf 1116982328255512604) (lf 1098999263142838340) (lf 963870385950048390)) (node (lf 94905178124558541550665770) (lf 1135002774884286510) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 1004396186532397094) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 6936804515414115024916) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 1135014321366990912) (lf 778267) (lf 778267)) (node (lf 614467) (lf 9150449851752004452406) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1044936275599810616) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 846777889042399268) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3391797) (lf 111055641018404) (lf 155655)) (node (lf 2214830105) (lf 131956026663002) (lf 2214830105) (lf 2214830105)) (node (lf 14430036103) (lf 9150548933142830039098) (lf 14430036103) (lf 14430036103)) (node (lf 136904835915945) (lf 122609640030276) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1138699) (lf 3318163) (lf 97862440861744) (lf 1138699)) (node (lf 129205167055019) (lf 8265123208911926280208) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101206735) (lf 74773166587912) (lf 15101206735) (lf 15101206735)) (node (lf 16309182643) (lf 945830694041714696) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 1008895936393117712) (lf 891813885987291192) (lf 79724190736521)) (node (lf 31339772796967) (lf 138554572242968) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 1099000914557960212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 9002857861673805905932) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 878307492130979886) (lf 10537361555) (lf 10537361555)) (node (lf 8389107771) (lf 1008919577503727694) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564843680) (lf 1099000915765919782) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17248952545) (lf 1098959680724205588) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 114355115524132) (lf 7158066364012550996100)) (node (lf 1008911880453062800) (lf 702640708586242064) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291233317385788735498) (lf 9298167925027583557696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 936857580520210502) (lf 7181262891) (lf 7181262891))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 103361341259824) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 131951864545304) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470404365078690807826) (lf 76972189581324) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2023543) (lf 6936804508817045258248) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 107215269134360) (lf 990895278289092668) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 7084369465202851627036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 6375899172) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 909808493555646484) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 1135007172595253302) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671898730652) (lf 138554572603516) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892547) (lf 860288695843356722) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 93463052107812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3195211) (lf 846767993437683750) (lf 1105927)) (node (lf 96218610196615) (lf 8264843985735028801552) (lf 96218610196615) (lf 96218610196615)) (node (lf 120960239353996) (lf 1080987070233313366) (lf 120960239353996) (lf 120960239353996)) (node (lf 16175194347) (lf 1044949469739343952) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246853) (lf 3539321) (lf 1098992666072973360) (lf 10537246853)) (node (lf 102816619585683) (lf 131953072652312) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832787605) (lf 945832893937762316) (lf 14832787605) (lf 14832787605)) (node (lf 66528306077785) (lf 666609713080860684) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85771907383428) (lf 837759151358033948) (lf 1044946171204288580) (lf 85771907383428)) (node (lf 136902151184567) (lf 9150566931048665137180) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766813) (lf 120952655151140) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 936830091722620948) (lf 1007711) (lf 1007711))) (node (node (lf 103914386137229) (lf 927847087293972544) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268019740704) (lf 1080981569990737966) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564549) (lf 1099000916571226162) (lf 7852564549) (lf 7852564549)) (node (lf 3244315) (lf 127550328537124) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7305658333200028598407) (lf 3293523) (lf 91266713583654) (lf 7305658333200028598407)) (node (lf 127555698237606) (lf 8264961079325340647440) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532684431) (lf 105015709261880) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731804368) (lf 6789032397843495747592) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892968591) (lf 105564055560256) (lf 891810587452407858) (lf 13892968591)) (node (lf 3422855189) (lf 1008919572671741976) (lf 3422855189) (lf 3422855189)) (node (lf 999917328870719638) (lf 860288693830090772) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956185273) (lf 765688905688498188) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 48932092846101) (lf 95668787241006) (lf 114356457766992) (lf 48932092846101)) (node (lf 103916399648923) (lf 1008906383364194358) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 1004403883113906214) (lf 1843423) (lf 1843423)) (node (lf 1827007) (lf 9002839851673342902292) (lf 1827007) (lf 1827007))) (node (node (lf 1319067) (lf 1008919579315667022) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 1080981570527608886) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 103360468910140) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 936849882931986468) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 120952453627940) (lf 1138821)) (node (lf 2214797329) (lf 131956429316192) (lf 2214797329) (lf 2214797329)) (node (lf 15637995657) (lf 9298167921729048674362) (lf 15637995657) (lf 15637995657)) (node (lf 136904835899561) (lf 122610311200836) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033271307) (lf 3473761) (lf 101159633616944) (lf 5033271307)) (node (lf 12684976269) (lf 1080987065535692816) (lf 12684976269) (lf 12684976269)) (node (lf 123709085573265) (lf 909801897895477256) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389566579) (lf 74774038741000) (lf 8389566579) (lf 8389566579))) (node (node (lf 936828446616682632) (lf 1116999919636250640) (lf 101160975892536) (lf 936828446616682632)) (node (lf 93696104730989123407855654) (lf 837761900137103388) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 122606955348004) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 945832893065232396) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 131953072824366) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 1008923975550238806) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 93464864260138) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 801731996492808228) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 1098992666072973348) (lf 2483101701)) (node (lf 352291) (lf 864770297587499024) (lf 352291) (lf 352291)) (node (lf 15772377291) (lf 8265105228598277226574) (lf 15772377291) (lf 15772377291)) (node (lf 16846250155) (lf 108858899685446) (lf 16846250155) (lf 16846250155))) (node (node (lf 1206973497100812292) (lf 3244397) (lf 114354578554928) (lf 1206973497100812292)) (node (lf 1071961176664260750) (lf 100066832859160) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14698602707) (lf 1004393985764278284) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 846751501300236296) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 119859854393368) (lf 8117459208518689669180) (lf 12013756563)) (node (lf 1515577) (lf 8264979100320919928860) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 122608834625572) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 81371108507668) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736230924) (lf 927843788759089210) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 8043600166933097791534) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 97862910771250) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 1044928579017981988) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617434119) (lf 3408207) (lf 91266713255974) (lf 2617434119)) (node (lf 100617059360903) (lf 819747500822282256) (lf 100617059360903) (lf 100617059360903)) (node (lf 14765654156) (lf 9298276023513268551766) (lf 14765654156) (lf 14765654156)) (node (lf 16040943823) (lf 122609640243282) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3391869) (lf 828760192534904882) (lf 1171471)) (node (lf 837769598262853778) (lf 131953609588760) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14765670548) (lf 990868890211549196) (lf 14765670548) (lf 14765670548)) (node (lf 66527500640313) (lf 76969035464716) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3691175955) (lf 927848736091652124) (lf 114356457701444) (lf 3691175955)) (node (lf 1116998273120780456) (lf 1117024659453181980) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980386013) (lf 127558314950692) (lf 16980386013) (lf 16980386013)) (node (lf 2105583) (lf 6789203541226405904404) (lf 2105583) (lf 2105583))) (node (node (lf 8117288054694580748428) (lf 981891934036115520) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197695649) (lf 1080987067548958766) (lf 141300197695649) (lf 141300197695649)) (node (lf 16376463589) (lf 1004411580903374904) (lf 16376463589) (lf 16376463589)) (node (lf 3490077) (lf 846774590507466788) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 801734196724121642) (lf 9739988966106397196292)) (node (lf 1400875) (lf 7084387473004291375120) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 1004384089891045384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 6567707497755597504520) (lf 7852679251) (lf 7852679251))) (node (node (lf 44531361898509) (lf 734172510832263184) (lf 1044932977064706098) (lf 44531361898509)) (node (lf 4094107669) (lf 1008923970718318616) (lf 4094107669) (lf 4094107669)) (node (lf 66526963769431) (lf 105013293121556) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 846753699786522636) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84628054144109948558278664) (lf 105564391891008) (lf 127550597431384) (lf 84628054144109948558278664)) (node (lf 138001394393243) (lf 864793394311331898) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 909832139229970470) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 8560136008302017871892) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 1135020366734786638) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 1080987068085829686) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 122608163684412) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 1044936275599491108) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 936857579513495588) (lf 1138823)) (node (lf 6509830161) (lf 1135030264486920288) (lf 6509830161) (lf 6509830161)) (node (lf 15570878600) (lf 1080977173152120896) (lf 15570878600) (lf 15570878600)) (node (lf 16175145129) (lf 127558314950724) (lf 16175145129) (lf 16175145129))) (node (node (lf 10403029131) (lf 3162467) (lf 1044936275599491120) (lf 10403029131)) (node (lf 1540236) (lf 1135039057157390352) (lf 1540236) (lf 1540236)) (node (lf 1712273) (lf 122604674023432) (lf 1712273) (lf 1712273)) (node (lf 139104933028083) (lf 74771354484744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 107212852920344) (lf 1098979471933341752) (lf 1204243)) (node (lf 101717107957911) (lf 981877088213221404) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 97862910623780) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 1098955282677530636) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 878307492667850806) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472891) (lf 1008926174573494362) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 101159298072624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 891803990382395428) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 7248478244) (lf 4630618117)) (node (lf 1466531) (lf 1116971880478343184) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 1080987069696442446) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441399517284) (lf 1004418179181199434) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 86321394720907) (lf 3482023) (lf 127550328700976) (lf 86321394720907)) (node (lf 1369129474381430800) (lf 117659019165720) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569875) (lf 1004403881369075724) (lf 14698569875) (lf 14698569875)) (node (lf 16577880279) (lf 74772696825864) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 16107724824) (lf 936852083834486844) (lf 1220629)) (node (lf 35737953558553) (lf 8265006121918684200988) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567320846287716380) (lf 114355585286180) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609606975676) (lf 747678906567671828) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914386186381) (lf 1008908582051905594) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 9297978763947629002798) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 936846585403932722) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 103358119936036) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3178833) (lf 828753595465138214) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 1008898685172187152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 1135039062123446362) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 14966161496) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 3539325) (lf 828760195219259442) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 1008908577555300376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 105013292859412) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 891789696731217932) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429642899) (lf 1008895937198424092) (lf 127550328864836) (lf 14429642899)) (node (lf 136352328261800) (lf 837765199477293102) (lf 136352328261800) (lf 136352328261800)) (node (lf 1810589) (lf 134153237332004) (lf 1810589) (lf 1810589)) (node (lf 2056431) (lf 801722103438393364) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 131954483134528) (lf 270363) (lf 270363)) (node (lf 1153027620231151776) (lf 1135039059170656302) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 105015709204536) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 97862440861732) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188963496839159814) (lf 3277145) (lf 93464394498090) (lf 1188963496839159814)) (node (lf 10994736881380117200906) (lf 9297996761853464100880) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 184724396580942) (lf 1004393985495842824) (lf 184724396580942) (lf 184724396580942)) (node (lf 16577896691) (lf 747672307484622856) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 878301992559493136) (lf 9002947954557074407474) (lf 44531361882121)) (node (lf 7852204053) (lf 1008926169741606936) (lf 7852204053) (lf 7852204053)) (node (lf 1549304248956297302) (lf 1004411578487455764) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615731) (lf 76973062094860) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252200188107194376) (lf 117660831776854) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227824150620029082) (lf 131953878958138) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537184) (lf 1004418176765280294) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 936830091722784788) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 1008923977362178134) (lf 1826971) (lf 1826971)) (node (lf 12027664488512300269574) (lf 1135039059707527222) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598311524) (lf 122608834625604) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359023) (lf 909830483788398628) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286725) (lf 3326257) (lf 103361341259812) (lf 286725)) (node (lf 1826959) (lf 1008926174237950042) (lf 1826959) (lf 1826959)) (node (lf 15503843527) (lf 1080977172749467706) (lf 15503843527) (lf 15503843527)) (node (lf 197920146923620) (lf 114355585286212) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 11342520453) (lf 3178845) (lf 846774590507466800) (lf 11342520453)) (node (lf 15772115115) (lf 8265105194513416765456) (lf 15772115115) (lf 15772115115)) (node (lf 15101206735) (lf 860288693024784392) (lf 15101206735) (lf 15101206735)) (node (lf 16577880243) (lf 74771354386440) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 963859940119330832) (lf 846777889579302968) (lf 82209907356971112272592904)) (node (lf 11363716799950966112292) (lf 1117015860944044056) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 67626206978123) (lf 122605479329812) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 7674674273965792755724) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107127819) (lf 136352529449080) (lf 6107127819) (lf 6107127819)) (node (lf 35738222026781) (lf 131954281611328) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714698912) (lf 1044957720237375526) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249018097) (lf 936830092259754004) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335435) (lf 3375425) (lf 1044946171204288548) (lf 1335435)) (node (lf 12953329809) (lf 138554572562556) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 9298140903429819285568) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255283307) (lf 134148203995204) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476885643) (lf 3211625) (lf 936852081955274800) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 963856087935844376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206673) (lf 1099000913752653832) (lf 15101206673) (lf 15101206673)) (node (lf 16712114405) (lf 7305712368694143107080) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570453523) (lf 102265520603160) (lf 891816085010546748) (lf 5570453523)) (node (lf 135801968418983) (lf 8264925057125391384604) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 105015977410596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 846758097832935444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129505521677) (lf 131953610481718) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980123837) (lf 1117015864165466208) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 6375899184) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 1098969576328445988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 134148204101668) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 6862891436130552741904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832722061) (lf 8265123247394833252438) (lf 14832722061) (lf 14832722061)) (node (lf 1957999) (lf 1099000918181838922) (lf 1957999) (lf 1957999))) (node (node (lf 9731940485) (lf 3424633) (lf 1098987168514752560) (lf 9731940485)) (node (lf 3959873587) (lf 819750793317302296) (lf 3959873587) (lf 3959873587)) (node (lf 133605361344659) (lf 1004411577950584844) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 8117504215927661133832) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182728842672787832836) (lf 107213659275292) (lf 108857557303364) (lf 10182728842672787832836)) (node (lf 8120639513) (lf 1080981568782778396) (lf 8120639513) (lf 8120639513)) (node (lf 14832853149) (lf 6376063012) (lf 14832853149) (lf 14832853149)) (node (lf 1056887) (lf 828743699055116308) (lf 1056887) (lf 1056887))) (node (node (lf 103914654638221) (lf 1116999922454822970) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241712) (lf 1080977171944161326) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852630117) (lf 1044940128856637490) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 115454224236580) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 1044926379994939430) (lf 11208417415)) (node (lf 128104447402121) (lf 1080959577744588816) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967751) (lf 1135043461646352504) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663541480) (lf 134153237332076) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706443) (lf 3506559) (lf 8117414167024857743410) (lf 13892706443)) (node (lf 4094058533) (lf 131954280759320) (lf 4094058533) (lf 4094058533)) (node (lf 103367511432038939215052822) (lf 860285395295158292) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283625) (lf 76973061996556) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 48929945346057) (lf 1116999920441557020) (lf 127550597431364) (lf 48929945346057)) (node (lf 94905178124558541550665754) (lf 837769597523804214) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 860285396503117862) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 828743699860488212) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 963883580894396494) (lf 188431) (lf 188431)) (node (lf 680003) (lf 8265069186607118663734) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 122607895412792) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 101159633616932) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 114354578554916) (lf 155659)) (node (lf 2214830097) (lf 1117012567442522202) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 1080983769819332666) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257833) (lf 6376063044) (lf 15638257833) (lf 15638257833))) (node (node (lf 1006739467) (lf 3375457) (lf 1044932977064558640) (lf 1006739467)) (node (lf 129204361715851) (lf 1080983767000760336) (lf 129204361715851) (lf 129204361715851)) (node (lf 16174948559) (lf 122604673859592) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056519836713138) (lf 74772696563720) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417976457) (lf 1008913528579162128) (lf 909828284765208632) (lf 88520417976457)) (node (lf 31339772698647) (lf 1135043453861691416) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357895706) (lf 105014500835364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 891789696731480076) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 963877534318641198) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 131955221135438) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 1004400584847409194) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 9003056024455457079316) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3522881) (lf 990906273405468708) (lf 1089541)) (node (lf 1335331) (lf 92368640606224) (lf 1335331) (lf 1335331)) (node (lf 14698537163) (lf 1117024661869101120) (lf 14698537163) (lf 14698537163)) (node (lf 16040943819) (lf 945864779774967878) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3342697) (lf 1098981670956531760) (lf 1155085)) (node (lf 131403384971407) (lf 1116978477548142616) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512451469747699730) (lf 122604942032908) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147479) (lf 828737102790721544) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 113262784528408) (lf 1044938474622844988) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 8264961085922410414108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 14965833764) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 936830091722522644) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280084) (lf 1135014320695902262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 1135043456814514296) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 1004403883919212594) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 909820588183601188) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 91264028901414) (lf 2617319431)) (node (lf 127005338443943) (lf 1080949682139791376) (lf 127005338443943) (lf 127005338443943)) (node (lf 13960298636) (lf 9298167937122211463254) (lf 13960298636) (lf 13960298636)) (node (lf 16175194343) (lf 114356457824336) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246853) (lf 3187075) (lf 127550328864816) (lf 10537246853)) (node (lf 133603213631667) (lf 1116988373152940056) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443400341) (lf 1004418175020449804) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077753) (lf 666609713886167052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 864780749122306076) (lf 945870276460675140) (lf 1237015)) (node (lf 136901614297257) (lf 1080987066340999196) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843421) (lf 122610311200804) (lf 1843421) (lf 1843421)) (node (lf 115457138689183988937637950) (lf 81369766428692) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572181645) (lf 927848738507571264) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171361) (lf 9150548926545760272430) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564517) (lf 1004406083345154104) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 7248150564) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3342675) (lf 801734195516145706) (lf 1122313)) (node (lf 127554691580040) (lf 1080963975791165456) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125297862) (lf 860264503768612872) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663492304) (lf 630578719186059272) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 7600842263877932630150) (lf 123156241842243) (lf 936846584397201458) (lf 7600842263877932630150)) (node (lf 7852154917) (lf 131955220398104) (lf 7852154917) (lf 7852154917)) (node (lf 1108007568553951382) (lf 828743701672427540) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284712) (lf 765688907030675468) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 48930482233353) (lf 100066833752118) (lf 990906274479308880) (lf 48930482233353)) (node (lf 138001394393267) (lf 131953610522678) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 860290894061338662) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 846758098370002964) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319063) (lf 131955221094478) (lf 1319063) (lf 1319063)) (node (lf 178127595151426) (lf 9298122883533751631926) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040911047) (lf 122608163520572) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 945857082320945188) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 127550328700964) (lf 1204357)) (node (lf 4362346521) (lf 1117015863829921888) (lf 4362346521) (lf 4362346521)) (node (lf 15638077577) (lf 1117024661466447930) (lf 15638077577) (lf 15638077577)) (node (lf 15638241449) (lf 127550328700991) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033385995) (lf 3490145) (lf 891813885987192880) (lf 5033385995)) (node (lf 1540266) (lf 9150593946049359642640) (lf 1540266) (lf 1540266)) (node (lf 132505178595473) (lf 936823495659749384) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389599349) (lf 1098953083654012936) (lf 8389599349) (lf 8389599349))) (node (node (lf 936836693155233932) (lf 1134996725959720976) (lf 990893079265837112) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 864783497901375516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 4228251684) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 76971720081420) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 131954482987054) (lf 14698111123) (lf 14698111123)) (node (lf 8389107741) (lf 131955758006358) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 122606955561002) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 828753594659684388) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 1044950569250865188) (lf 4630585349)) (node (lf 417827) (lf 963849490866044944) (lf 417827) (lf 417827)) (node (lf 14698504331) (lf 1080981572138221646) (lf 14698504331) (lf 14698504331)) (node (lf 15772246187) (lf 122608834936902) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206980094371930122) (lf 3309933) (lf 115454224400432) (lf 1206980094371930122)) (node (lf 1071961176664227982) (lf 102265856147480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 860285394758287372) (lf 16309215443) (lf 16309215443)) (node (lf 16712130791) (lf 846751502642413576) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 123156241842200) (lf 8117477222917199183932) (lf 14161240211)) (node (lf 4362543159) (lf 1080966175619760156) (lf 4362543159) (lf 4362543159)) (node (lf 1567320846489067610) (lf 111063492804644) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224522429) (lf 1098959680723779604) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86322065875085) (lf 927848738104918074) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 8264961095818015064110) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 122607492431922) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 93465736462372) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 6936777503711955402790) (lf 4764917767)) (node (lf 127005875364007) (lf 837761899331797008) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 1080987070501748826) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1099000918718709842) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3416479) (lf 7674674294856513683506) (lf 3154255887)) (node (lf 1089973376620322978) (lf 1116992771199516696) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16376283284) (lf 1044912086343999500) (lf 16376283284) (lf 16376283284)) (node (lf 113643749955258445950943288) (lf 801717702841630732) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691175943) (lf 963859940924637212) (lf 1098992666072973380) (lf 3691175943)) (node (lf 136352328261814) (lf 1135039057962696732) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 12818677796) (lf 15101304989) (lf 15101304989)) (node (lf 2105567) (lf 6936777493816350752788) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939724) (lf 1008911880586788928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 9150593962542034059310) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 1004413779926663224) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 97861098684452) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9739988966106397196292) (lf 3539287) (lf 828755794488393770) (lf 9739988966106397196292)) (node (lf 32438747488267) (lf 8264979093723850162192) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092016033906830) (lf 105012487553032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 6936642379230459625480) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175854089) (lf 878287698908119056) (lf 97863783186482) (lf 26939175854089)) (node (lf 7852236857) (lf 131955757334552) (lf 7852236857) (lf 7852236857)) (node (lf 53332287348761) (lf 81370236354580) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410315186360) (lf 76970377740300) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84628054252200188107210772) (lf 113260973285454) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102816351084699) (lf 963872586113663034) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800657) (lf 1004413778718703654) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067521) (lf 9002857866071852417044) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 1135020368882270286) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 9150593966940080570422) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 1099000917242314812) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 101162317971492) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 108857557303332) (lf 1204359)) (node (lf 6510092321) (lf 136355548954659) (lf 6510092321) (lf 6510092321)) (node (lf 15570960520) (lf 1080981571198697536) (lf 15570960520) (lf 15570960520)) (node (lf 16712016041) (lf 12818677828) (lf 16712016041) (lf 16712016041))) (node (node (lf 11476770955) (lf 3195235) (lf 101162317971504) (lf 11476770955)) (node (lf 1433647) (lf 9298275985030361579536) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 1044940126038065160) (lf 16175079633) (lf 16175079633)) (node (lf 16712114419) (lf 990866690986606600) (lf 16712114419) (lf 16712114419))) (node (node (lf 1812111379) (lf 11275624472) (lf 9002947957855609290808) (lf 1812111379)) (node (lf 135802102669491) (lf 1008898685977493532) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 122607492284452) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 8117504218126684389388) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 927848737836482614) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 131956026441818) (lf 12685107357) (lf 12685107357)) (node (lf 1892581) (lf 101161445556272) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 936839987327189028) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 134148203937828) (lf 2483200005)) (node (lf 1315106069256880132) (lf 1134986279256260624) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129206509461643) (lf 9150593980134220103758) (lf 129206509461643) (lf 129206509461643)) (node (lf 200118431989860) (lf 122609103208522) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 9731940491) (lf 3277173) (lf 7248314416) (lf 9731940491)) (node (lf 167130062790702) (lf 123156577386520) (lf 167130062790702) (lf 167130062790702)) (node (lf 16309182611) (lf 105012756250636) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 990866690986770440) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946329107) (lf 136352529055768) (lf 9002947960054632546364) (lf 1946329107)) (node (lf 66524816023607) (lf 1080969474154692636) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305051) (lf 122609505796132) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606779068) (lf 747678907909849108) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506572230797) (lf 1008913531397734458) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 8264979110216524578862) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1004417078058942514) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 4563796004) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3211601) (lf 846767993974652966) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 131952670801936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 9298276025712291807322) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 134155384815704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956871) (lf 3359103) (lf 9002839868166017318962) (lf 9731956871)) (node (lf 4094107699) (lf 131953878056984) (lf 4094107699) (lf 4094107699)) (node (lf 65426915254355) (lf 122605478903828) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955257345633878072) (lf 936825693676011532) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 7248478276) (lf 12282159239)) (node (lf 1531963) (lf 963865989043896366) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 134148203995172) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 8560090972305744085012) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 1116998271643877440) (lf 270359) (lf 270359)) (node (lf 1153027620231119008) (lf 9298276001523035996206) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449927751) (lf 122607895248952) (lf 7449927751) (lf 7449927751)) (node (lf 3473695) (lf 1044932977064558628) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1188963496839159812) (lf 3359067) (lf 1044928579018194986) (lf 1188963496839159812)) (node (lf 12550791339) (lf 7600923328666862616592) (lf 12550791339) (lf 12550791339)) (node (lf 1513262256791076880) (lf 122604673695752) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846332147) (lf 74770012209160) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398541) (lf 878304191582781456) (lf 1044932977064869938) (lf 44533509398541)) (node (lf 4093943829) (lf 131956025802776) (lf 4093943829) (lf 4093943829)) (node (lf 1549291054346977304) (lf 1004413777510744084) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8389615723) (lf 1098955282677366796) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269787) (lf 123156577935456) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1116994973444538426) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095471648) (lf 122606687289382) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050873) (lf 81369766592532) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 131955757965398) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 9298276005921082507318) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311524) (lf 111055641018431) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506479) (lf 936852081955274788) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p35145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15bc29445878ada161a2c2c56d0b09162e2b6858aa54f0fa49535255844649528eec57123b9482611e9208a3cf0eec8f3464584721912963c04724fe0532962c5d30d554b0e0649256a58305dc95fc8930f9323243e442b584b2097c2f882b4a57b465412f85ed08394aee7e8871f1f954ae624e8114a56f0ac407480e101151f6e3ed81eaa56b01041fb52b38ba61884958c5ab0d5521d644c8874902b232440a52af8ca6199a956c27f06f14aae11183dca553018c952825ca3fb017c8fe52a780d617dc20752a581d2039401652a38aca1df42be52a18aa216228c2c19923094a7e1de80e123954a7610883872537060c0d752998426226c0d787d790621f5a943c21f250d0dee387837a8b0315942c052978c9e19342dd52959126231e46488c6a52717b4310529180be4a3e023808aa51b1d4c3ad873aa5170fb426b52898ae21b0420584f0a50f15943be857d24320f2a942c3eb0c6e16ea1bec3b906f94a0e00d802301154a062fa927ca4ff007c045527d80be097a2fac5f50be21dba93dc27f06f549e6387837ca41f1e0490752778f0a0f6a3d5c88d0f55096e11c85ed04b549d606b82a886ff0ee41bf527387721c3c1bf52718322075a937c7730d2e1ca215bc3bd056d1ebe1db822307ad09f63d7827ca4db170c301526b856649a632d86570b75163626e850084fb08d4049827c894b12943c6858ca4cf107c20e8467081d3a6e20f918f08390f7e3c883de87eb170c1fa47afa3661eba736ce6d1d3603f47794e6d81fe040473652658eb6498e3a886f687e700f41f95261846a026413e525f8d0213523cbc5c90c560f8411a8093007a1e5a41dc88d10751f0e41287c2a4bb16a42d5871aa32b17dc8ca525b8f0a1cfa92cc79104560f7292bc0e1022d49561d492538f0a0f72928c7770791493e11383dca49b0f841f9c5c907e546b62e391aca49748ac3bf876ea4930fa42b98571081d490e3c89242a48f05c40b58f66a48b1b94376876e9013026413d411b919e202208ac11b03e20452921c56d04561632920d2410b9e172c8b55241a032171c80d523fa47e45542e69172a47f171c2e49156a47b04e4264431787660c5a3d4c7a9106948561d79214a47700dc1f9521d87d20194076840e9af70fa42b9921d1af548e618d9194a46f00b48cd82d1065d48d62b88161005a06341045233904e1ff647087fca46315942bf81ad245f2244916c8d70fa148ae38587090b7548a6317865e84bb08e412e519584724652913c3b70f160d341ef5225876e0f7a911c5d30dd61882910c2270235487e0c2850ea37b15cc07691bc88e70fa415b8473243b01ac207521b8e2212ec2935219905a225e44c8896a42f0e9c39e5215843e0f32909c70703120d9a908c3b90e2e483e326876ea41b15b42a98588a417182c37752098d1a04e416c41db81c2089c08941d983b207b40ed51f18b3a47c432152078bca01642005205a30601e4901c7e70f5323443d452018ca619aa8ffc4a7238947f6035841c8df3112420f46f58df21d4c37a51fb8f021cea8fcc7f70fd147de43888e10f8922d638f86428f3b1e7445a863ea3eb20fc41947a587de20ec3d291f38fd6460a1f7c3e107dd47c645888cf113947be314863e87ef0f841fb51ed8c5618fa8f5c3f30c8647a641b87f7918222d23cbc27d0fee1e5c41983f6a3cf1b140b1832ea3cb03ec05a484b9096233c41951e39096233c3f2423f807a08d42e8823ea3c3173402083f6a3bf1a2c38c82daa3bb1b140b184eea3b7084c0f5857d0fb2238444751d983d6220446b87daa3af1b84373876ea3ab054c357817b0dba474e3e588991195474624491cf8ca219aa8e6c1f103de0adc3b18330a397194c15b51c98766054435883190dba204447088c2a38f1c3429351c58ada1632322c5ed04ca0c84033825e8c8319142c886408cdf46fc0a646698cd21d5433751c38c52190a8e0c5950c0146fe0958129041146d62ee91b90c061fbe8da87eea37b19742394743877a0ad23a0c7410ea21d0a8c6c23d23191fd62b984728f4f1e9c3fa4847911a211a8d1d1a30fed46ee467884a907f1e5c41f51b9800e00042ee8244a36f20fc8dac8cf11493ebe31586291f5d46ce46787f6a363210442651af800e000c315827aa35b1c8432151ab8c5618a483c486b8a0a137461947a18f4221aa8d4c5db07fd229e30187998f32229a8d3c6030b2e1a6a420c799108146960188edaa347233c45847f191a21fc2158c3bd0561468646787eea33f1774301519d912a1ef645e87bc82c305740b0802ca337057c0ad802c87bb0edc1ee51998e1a064c293519781ae0aec085519580d6097a8c9c39b04460f728c8c81b11c2234a1e5c3af07952f9609682d895af2b5c1a2833716e12b5e5c4833b16d12b4656b8be5068e0cec5684be595ae2f9419c8ae895af0d1419b834315ad463e242840ea31b04b434182d8a31707bc0fb81d6a31307c40fc81d6a30f0c6c1ab5183846208fa8bed0df22fa460c80482e121d546163ac8751050a0dfa86fd0df05ee0b7c1798fe2a2ff45fc17b82f31fa1460e17282fb1fa9265e4ee89970576244a8c0cfbd05de421a8bed17d21bf437c17583011fa5437e7fc82e721bd45fe7dd8301214145f67f290d305de442a8bdc06300ce08228bcc7570ea2067429343f187c20fc28bbc21f0791) (ReplayFast.packedGroup 6 0x2bc22953758c064dce3cc87e6a6e31d5415b536f905a225c2c0536d8c6a0a4a9b5c4b50a4e1d6c277536984fe4c940fc9272a6cf0e543bb83caa6cb14d49b1c7750afd4d8613f87510eaa0dfc0fc9324a6bf155439f535da64a1d741bf535b83064d663818368a6af14ac904837ca6ab22fc41453538c3a4b4a2acc783093215629a8c557044a4d3e3c88588a69b155c9a5c2250b0d4c1e0c99306a693160495f817a819f033c0a581d4a68f090413753458f0615542c253438fda20f29a0c7fd0f6d4cfe1418638a67b0f24971817aa677466c198533981b6117a99bc7830aaa12642c253358e3214aa0c0c181035d4cce06380bf00594cc68cd832aa65f0564273532d893e2372995c49924854ca615d80d707964be408453278e2606541698380a64b09fc3a153238a9e1612990d22d0fb5237630e86688faf1f5c46e531f8112045298ec6a10e754c6e2ae84d2a6330624287531785260a6298ac27505314c4e02f825ca5af4b5c2bf53118bda0972987c15302f5156611285590b154bf63c692fca61b08a42c3530b830a14cc984c7010a1d4c1e2178528a3f347e43215305885e46f2981c42f2603067438c8528a5ff101423a876309e14bf6115923aa5f7127408b52f98f7e20b297bc0e10e854bd63be83caa5e7108422952f18d521cea977d22f03614bb607092dea5d71df41e592e9a43215fa973c0cb08a94b9691687c6a5c71f2c41652e181c209fc96fc6530e854b7632e87428553192c15452db8f4220e296cc7010a194b5e39592d5917e2242969c49b0cd10f7e1db83dea5a30fdc41d87dea59f227444752cd8f46223a965c05b00ba0822964c1490059004600887dea58707ac45052bd8ca211d2956c01d01154aa629684d8a5431014278528182c61b148ee84b7066604e416d527b9f7e17347e852758eea49ae29a857ca4a3194c159523b8932471291bc823113548c609c868d05b5487e39485c70e5511ce1de8472a41f0eec91b51db8aca476a8f5c3e123d5469e2e091a6856b08e415a520b84724af2902c3bd24d5475611c9280a39b084c91851c9806a48128d4c4f923a9465e11c92a8a31f0d048e448b58b8e22d28bbc223258535ee1dc92ac91d315b495043f5806e0fd2473c70b241d23961da927491c70ef493d48e1875e494246fc5711af5235e1f0923a901318b440448d58f1e19aa468c567243d233e0f991cc91930f8c8d448c18d6e482a45ec5c523050f361d783cc854f0ed41534279846a09e213dc23504f510b61f2842c9133086c8cb457f8aca15fa1fdc3e307f510061f1840086330ecc18c42478466091a122c2330489090e1198242849308cc12442a9876a0aa2214c3e508510c561d9831486270ecc189436587620d92165c237059522361d7917687930ebc1e443c7875e0f1a1e2c3af0789220e1f4918e906301041f844af87ce12ba1fec3e307f90ffe1f183fe88070f8c20144ab87ce12aa259c3e7096512b61f384ac8a1f159c287445d8ad611723ecc8310fb120be418882e904720c44114819906220623e0c8310f8107ae44c81ea8fab22643ea485991322162412c89911051efe44c87be8f9722643e54807904a201a3f6c8250fd91ed641287b48f5b20943d64011911a0042431c88d10c51ece44687b290db22344364857917a215a407c8c9101d21ce4648872917f235c46a488191ae220240ec8d71039203646b880c913b238444e47a391c21e8a43fc8e110fd21c6470887090a72384429481b91c2206a408c8e1102122ee45d88be911722ec445487d917621f20c5c8c103152226460888890c32304430484f9182213a401c8c110051ec646087b090f7234443d485f91a2217a400c8d110011f8646787e08f2b233c3ca4867919e219a3a7c8e90e9d228e471874e9143239c3a7489f91ca1d3a44ec8df0e9d1676450859c8fc7227c2ce47e1913a16723efc8a30b3907ae3f081ea8fbb1f7c0f547d98fc607aa3e6c7dd03d51e8e3ec81ea83171f340c540118f4600423cfc79f00211e6e3cd80108f2b1e5400847d1842615942bf889111ae1f440c181af11aa1c0c394888f11c2206c178836686c70ec41b1436787620d9a1b4c3b106d114462b385108a1b159c28644e78ad2139a230c56b08c1117e2b5845e884f0f94213442b87ca10aa212c3e5084912c61f384b08afb15942be457b8aca15ea951c21f25450dee1dc837aa38f15bc8e344a58ada129293bc3b724ed0f7e11583dea4fb08e493e528584764a1293cc3b924f148e62fb9238a42b1df490a52618c5a498291ec22724ad486e346923ca3c30f848f0520d844a48328efc23d23bd484e1d89212a40f0f8c90351cb8ade486a8ccc3bd239515362a6919885670ef415942b9877a0ae223bc57308ed148e2b7852288830fac2204be5847a2f92238c57308e111be2b9846e88eb15cc23a432d87760cb2198c3bb06610cce1dd833287030ee41c0437987720de212fc23904bd098611c826085ab08f416a42d9847a0b62264c3ed0991096611c825889e715c427944f18ae213c2277c57109dd0cae1dd832a865f0eec19751938772464a16ec23d05b90b5e11e82d685b708f416d429384760a4a207c3e9081d13ae2b884ea89db15c427643d9876e0f621edc3b707b50f5e1db83d68b1315b42c4452b8ade14aa293c56f0a4d14962b785248a53)) (q (ReplayFast.packedGroup 6 0x17c12c4497892e4af2a30c39311c1517e1d88703113951761c481590d660b1c19b831711c2516e4088826a8b3010c3d25457808600fc7a15455847608e41595453898a13caa28c7870c36199a343c68b0d0d513e35882c706760c523cfc02d254a1e7aa26c6a10d5249a2a25c743056e0a0c12785baa8931d4c278544783e21fd29bec0db26f916763d0859c98070e5c60154458ea61d8c33353df8a5e1c043ba821326ca0e5c9ef53eb843a03649f58580a887013c01b807b28831ea41f8543f833a1c6429353e18eea4f8206fc0dd01be00b2a1ec553286b1e24a1a52f9a5f20f32a1dc1830e060d9a2c5c22b0b1550e63618332a86f1dd4297857ea86b08942c451ff845247faa19c78924754e3610e847b27190c663598159063150c61a89428a85f14d40d8542d902a207aa15c5d107ed1cb696a872ca8531e2c91254278d620d0436b52ef8426061429892ef0af950661a09418a84b0d040a886b10631508e0b18208a843058c279534984324d22a0fc52f15614b5e38092d6a83b08640bd541b8d5e1b62a0cc1512825505e09b813304114d6e5be8bad26b62c82a0ac4b509d5504e3bc821909f64d22a08c21707261ddc1a183c8a81f0ee40c88208a81b06441bf540b8326502621a852890ff1c043be81890a1e221443f882f1046234c446921305ca1ca2a03cc61153611ec62154058cba03b423a53d182b24f42a01c1c5237d50069d783f6a4e70e8c93952f5843e4bd29ffc5610e7d4e9e2b093a6a7fb064493c42558ab642a2074c0e904aa0ada9fdc7dd02114b3625a84ee81ef159427b8153259a1602079c1830762083c07b81ab01e603ec3e687c902e503de3e987cf0f921e8c07b8172a7f3013c12353f7897a13529ebc65d27ad4fd615893f383fe0cca9f8c141041a06ba9f7c7cb102d4e5e9cb81ae9d430bbc750415782ae4f5461753ed82b60caa9f5c45d10af215c44a527181a60e7c938418d8aba034c0c653e98932161a0c6c18d029207529f3c2c724253c3616383669d7342bc78680fb1d714f760ac93dca7cb04b416a53e382c613c29f0c57d27bf4b5439453dd8ad20ec435982c7062e20643a752d78eea4b5a873c2c721cd4f6e95282b6a79f4f3c25a875b0a4d4f661f683eb0a494f5e07682b6a7ab0e949e9c0d305394f463598316a79f12d429284ef086e05829e6c3a507b94f2e447857ea78f12649e353c9803e05329e3c54f0b0d4efe21793bea5cb4b940d553c5832e08229e1c7d5035d162e3c8858aa78302bc22a53bf8ea21d549dec52903f21fd29ddc34b244a1d4c3aa93b6a7731f5c0d853978faa20828bcc543215310bc225415782ae30bc6308499272d429e3e487cc82af2d540ab8a9aa10f170c1fb4a238a8614a20bfc421015e113a0abc5350426055c0bf8c2f14464d9444988910f9248b49dc8399214d288e23d8c43210e1c04511508788f6310c8bc935d17b642a406b83b508f6310c29a82130aca4eec5fd93bd11a2316c5fd847b188614d410987750aca4efc3e788d3035e1ca409e82f10d22135c1cc9209210d4efe43f87a30a1a053c0ac84a918a2101427653bd81ae0ed407f81b10f9e1e8c0a88b0aa2f30e641eb50a9830a288e62d88d18a864c0a0abc17f02ae30ba3e8c5350fa1055e0ab8b548f3f0a043a1415782ae2a6a151c3692152143a0abc53504261dd42b28a23143e305c1d881830e061f4423d8c43054623445ed80d722f24eec5fd82c706ce208444b87d503d615f40c081b102ae05440ac80b10166140443e879ea7770d2c5d55179982e1c0c0c1853504261dd42b292250ea645e43e788d3035e1ca409e869105fa0bc426b9231210945e640d917906ce0b1c5fd51798762206c3d18367029e0b1419748d1830646f496e8421085e09d462d836911a242a641288208547060c1d880ff01f206c43e7881b0f460d9c1b4814f058a0b1c13a8bfb25ba2f6c1518bab113a0d2c356832e82ff05fc5aa4a9183f214a20bfc4790eea084c29a93650fa2224491690a9150629ec109839907ba0f5c3a88a61069628f40a081af02fe06141be8a912412150c8bc50a988f2084c9b28891245a224c3e487750a6a1f448548c2f182e4ee61cc83d7066a2eac1a58b0b27722fea9dac24b05660ac43b193b4a77305040a881b501f605ca9dbc24b056e4ed60ff8330a15342a45aa53b3896a47729aec39926b94ec61cc83dca5bb03b496e53ab816a4ea63da883ca15314d423c87750fa242a49d483dd185d4ea69d48c2e830304fc0c050a98a6a4eac9d8844921514ec69d5829ca75f180c9d6c79910694eae38e85750f2611e43ba85350fa24ea61cc8c16a74f034c22a53a58e2e0a1c1bf52cb808e4b2c01653a3808e4e86965808aa73f12a426a539d8f1a16129cdc42f0b0e16140f687510a51138641281850e0207ac270850ca73348b40d853978f224712975c21f25d54e1e1429386a72b101420c5393910222429c8c3cb03624e3e3ea882ca71b03640845343a6860fda9b0c78124014d769b0827f07ba07b40f8935ca7171d74992538984aa4e1e166802ca70b1e3c927535983064d620c7c18d031e00b29acc38f26b1075e0c981d68fbb1ef43ee5273832249ca9c1c581257e05f29c0c7530eb61cfa9bfc6bd0edd4df6325845c8d0f1a1c3b7537b8f1e0f72153c64b054d4de61119270a6ef) (q (ReplayFast.packedGroup 6 0x531e2cc84b0a98b18a4a3954c386d60c6c16a54c18f0e1bbc3b18664a97f12bc0068400a97b1c3429154bb8d9a17f2a5cd373230518f62cc863ca96f025405a54b58bba013c12254b386d60b6aa57c31b04bd4fe62ee93f8a95b176c30154a986360b62a10c6c52841528e2078061083d39be01d80351cdd525e142819906f1525696d83f69767529c5d94cf59766529c67a5491919a1b6267acbb31a6236cc1768cf4a72308449c85343824e4d0aa45c5d1290f010c8c154858e720eb29a1c67b096146c6a3d88a09aeb05ac03d4d5d8ba2349e02183f68c8718ac3214cdd8ef61b641e688cd905e23325d9cd31176633746918d1b1a4e0bac6ae8d2b00f20eec1db83570d921baca518d510bba31de63b926c9a77164c1fb4d138ef60f3266ecd311a562ecc6918cab1aea33740208cab1a2620ec69d4d7587760edc0e691b11aea0d5a8d8c75907761d9c1db835306ae187c3774dc3809e370a689c8b707720edc14a8d571a26172431580d3075a399e38e86429a7749346ab4bb39a3634ec6558cdd00f20c341dc83bb077a0edc16f82e51a4e35740e683ad052a344c68c82a117660d143528bba9b870fdc3d4807a9a770b8c68d4d319a7634c46558d2b07720eec1de83b705aa4f9416b802519ba16c434182931aba344c73391b1075a074c6e18d4b0e3e355a8d8cd5d1a56337438e8dc39aae18ac6e188b70c85399e6ae8cdd0606349a731d1a1048934c669885cd0b8e387a698c3b9077634c42e48d631ccd34ee1628d3b0ba2173ca484d3ba8b234ea712c3f71bc747a431f4dc787ee4b6c2574dc3907647826d6c04f2955351601282d49a7733b467a83051a630b14a484ced87720eec9f24ce785420afa658c04f00f532963f688bc94ff20543dd40799962525403c425b812a1414215407994fe096c03c85c5194a1e946d94ca594fe096c0218db2993f1b543014a7f993e096c03c85c5194a460c3f487f714fd329664f825b00f217148c1825b00f217149a14c9f84b600d402182e1191632c4a4b8dd094ff096c03c85c51c3e29fc31f407980f232c464f94971bc6096c1708dc6993f01e4731807904b6327c01a85cb194a1fac41d83f71c31329612d85cb190f00d48c1425b990e096ca5a8d2a990f34ac6588d5700f235442df83bb077a017c13085d71903180463bc8ad10760fba637cc6f006e00c465f4c6f991600f46374a7f8c5618a4a574a758bb61802214d48b1165096e12d8d2a878346c4214425b80f232c412d94a31aa20fdc41a8799292e3514691425b80f232c4a3c94a31aa234c463b85db11ae0466a45883480f332c41dd83bd04b6099403c81191a4652cc66e411980f232c41dd83bd04b60994a4a811919da0bb46d6411985f2339a03cc3bb19620ef412d826504ce046403c83c105f6321a1e0c07902320bec03c80350232173c1dd8cb1077a096c13294871ba101e608c8cb107760ef42f68261009a096c13383c11a4e34ac63b8d190b9a52d41fb883d0f5a01e4a5681011a76111422482951aae352c7d7871f23d50f0663b8d191a561734a5a83f7107a1eb403c94ad020252dc69d4119823232c41dd83bd04b609946958dd11c4a46341708db2823332c41dd83bd04b6099413381190782321c652918d05c232021e0c1190ba20eec65883bd04b6099ca5a85ed04c201341fb883d0f5a01eca4a94a902e20b846e14119877632c41de825b04ce52d42f68261009a31dc6ae8119295a510403c4119877632c41de918d1a3617b4130801f002604646938361839a053208cc3bb19620ef412d826718ee51e469882651a463464a5a83b90ed608140f983b7078252dc23a8d3b0232040453a8a7f06c2116468994851a6d52de22284491a6e352c6ab86290b921c948f554b5808600dc63b4ce785c2525467354b385c6525468d54b181260254a57cd93290a3802a56cd1901f632aaa55c03707ee1ea403c54a987760ef412d82651a46529e02185d10f4952963d6807aa8e351c44564dc7a92a371aa51d4a30b8a170c69554a39c3217446a847cd902a1f32a50c1532836527e8e981769a8b51e4698946b0daa3512a4ec05100f5526e07d8078a93316c435553a987ee4ea4687549784c64af2a43d487230552561dc83bb077a0b5c16a85ab2927007c130549187720eec7128d631b65523e04f8292a91b024c05a548b8f321802a44c5a904c1521e3f5883b11ad52161dc83bd290718dc0558292a9034dcc300547f8f422112543c4f909f62a1a545ca8b147a13dc54b547da406460aa3dc56b01b607aa436c86d0fd551e61dd83bd28ef17dc0358260a8eb186437754738f3a1fa2a33c17100f5362e04a8d8aa8c7176c1fd5315813218b42154d8b8fd61ecc05c4d8382721a3416e4d6f815e4c526b5cc2f06822f8a6b3c5bf0c7d358e34182d69a1f024c05c4cb19962343a670c5bf0c0d32c6a338d6705da0b8417382ef19c235ac6b78d8b28e61bac6c185c51aea0734658803b2306358c3d8c7b10fd135d61dc83b728c5358e1dc83bd0342073465880b9011a024c04a8d631aea18dc1495473a8ce359c1708d6b07760edc1ab547190760fdaa37c7e70f321fa43fb85c50c7e16542ff546d8bb60144200546b8bb649b2a34c67b024e12baa33c3b907760b5c9f2868319c20c146c5546587760edc1a954638d4a0eb295ec3bb077a) (ReplayFast.packedGroup 6 0x167402183f7106620d443387991afe133ca8a926d0daa13446ed8dd71b5e543c6f04d7f84c654ba2cec3e31a3e350c6ad8d39046e137433d81270c5216726bbc4dd28d1312e2fd8c932a4a001c15a81a5231a0c6c6bb8c4b1afd36062d286aa9aff170ca8a8caf197a010c71b4c4b87ea0fe415a85fb192654940d2918d0636133c6bb85c32a2a35cc6258d251bb6379c6eb804309ba18a41fb8833107e46ec200800b085614142688de098970fd41fc85fb056a324ca9284cf034a463418d8d731aee1d943ab86f71afe350c69c8c4b0a0a13446a74d7f8daa170ca8a8043280135de2e194591a9135966e282ed1a91048609181211b8132d634084c8992738c415a47058a5a1352369c68329510ad61fa83f90bf6107436982b51a5d1b4e70883f507f21da43ab85710ade17ec00395251986133c70684dd09a238546b98e050a0a199c62446798d061aaa2fec7e10c4654a2285c50b1a3e0bfc6d8450b85da0ba469441a5834a35fa12dc505298e096a0d2c56f034a15c41f6921b1ad235c42e185fb0a160fdc41a87990bfa54941768d108bfb54542678c9324d9142e0218d10834b35c42e183f52a2a35f426e81a510d21e8442088390802116e00083f6834b0fd46be84dd1ae2170c2fd8d651aee31a4a8a85631b0232d40038039012a0fdc0918833107a20d425784ad107e1ed43cc86790e0a142c20083fb00ae014c22d80b9034a07ac45086d30bf936061fa83f90bf6106426e8d710b8635946bb951507de20cc41f91bb080252fc005842b0a0a11246c04d898a0a2bca6b2c3f507f217ec6c48d648b3b16742574d89888610626b2c5fb07ea0fe46b98cb51aca001a6b9c445083135966c094f51aca0fd41fc85fb1ae210642e1804107ee111441e8cb50f6a5422649cd8d0d9a35fa15ac76d040e0c1417f82f905da324c6c68df71bd2373402f8263063652bc2d582b499270bb417c82ff1ae237bc6e98db704c61a0c3b4820700be0c6c12c82d706d61d0a284c8470fd50fd61fa85c30a110fd66b98c930a120f846c483f4aa37188c2204d0b8ae215cc6854ca5994a22ba284c5710ae61422a6cc035117935ce6b98d350b8a51646fe42b585ae0dac15a4d738ae615c49538d710bf635cca928e318b8601041fb8d89906a1e64a8a86009ae715cc2b892a71ae235cc2d485fb027a001ca6c8d111b1254a402194d51aed35cea7f8d351ae654fcaa0953b29fe54542e28dfd008638c471bc6d5280135cea7f8d732a7638ae1708d349ae753fc6b98263262654543b482071a6a17143a194f52a5638dc71588a90fee47baa8ad51b0b1e5164a8a5541a9fe5502aa1c4c909ad54fe2b885732a7d55066b9826300be52baa9fcdb92a7b4a9c6b44c938ae215cc64992a718f954ee2b885731baa4a9c6b6553985de35a2a6cc5710ae65362a9bc7e7230554d6131927caa670124a98c0d30299546e2b885732a35312e2b8856f0daa1374625552f82224a42a96c31b05ad54ae2e28600aa5315bc2b980a10881549e2bb8482aa4b337c6aa94d719f1548ea518418aa43112420c551f907e481aa8ec5051bad4dde1a18e4782ee4b8c1e44a1f9c8e2d5a003d377143e001c6aa94f51a2a18ac2df8d2f007a3892a88c17128854eb69d6926ca75f1c7c34d5377943e356a734c04f2391391e62e853118c533fea409182943f001ca7a8d5507ce1fa43fb87eb107600ec2e283f71c4647b46cb459b825a05321f3c03b117900269ba9182800f4ddc67f83e71aaa00f42668e231c1a16fc01e8009000e3814a8a86290c7e22c43f08675143d0f9e6aa83e70b36170471183f7106a1e6472e85710ae61b34936946b0bba54426f1c45907fd166e9bb8cff07ce166a50fc4d11c51166e2688e6887cf33fc9bb83e709a2391ca6a8e2887cf35541f385bf0b2a166c3148e051c7e0fcc36693ae87cf4ddc67f8d550b7e133450f8e3d1c0a0f9c6f183f2943f1d94348875726ee33fc37787690cce355426683e529aa16fc70695151c2219d4366863f1162287c3f0551b8bba176c685cd11254e34d21e6c21f0efa0f3490c92a28fbb1f740854cff99f2342c67f9519807a5352a5fc5990b2a52faa8bc7c510e2139aa8ac5710ae617742ed85099ae24a9c6fe45078a12141c9615513a54e1072718c5710ae635fc9538e30aa2336249538e36a9bb15c42b794dcaa1f14149a1550d825a0b6a70ec31b2319355670e94a71aa9542e34194b2aa1306a4687550782822d22a82c7a129d90ffe02c85e507fd540e94a86dc989f13ec2ad8c4eaa03054c10c84f70eea4b042be484b90964932a7fc061249153f62e483eea9f753a426954f98b621322a7bc71d0d5547ae2e491eaa3e71ecc8f954f58ade15cca79c0ab0c6e1102a78c12d29df1a0c16d54ed90720fc2a75c8c70db953a62b8856f29b5539e2e5945895fb0ccc1ab4aa99552539c57e85351605539e2988533161153969128ad0854f036c153487b89fe21ec41a54e3843e1df4380852f072651849aad3550e51538601880fb28fb51f403f54df893a1062a6ec12f0991536e1f6921aa9b3331c9538cb4a9af170ca2c54d58c52534e2e48e24a9a308e413654cf891e11d2a0fd2950db12aa6554941f1555327e2e18c9e950f2a1c54554cd80b20912a65c5ed295d532640e83669ceb39d417782f11ce539d673a83051d01)))) (q (q (ReplayFast.packedGroup 6 0x58560a9933cac27157422a5611902a0c5ab07c1530eea4d22b06c61125a5582ea4f86d8ac130504adf560789f61de42c0431390220c4a1b2c025003e03ba189c81b06260a841b255ed82820d1c27d87792bda4b02b02c163066505d60a083971ca214d444988910f9248b40ba81e319a556fe1cb95beac071de434b872d8a6a39441cb872cac03054c079538384321604448922d02824b049c181e301f606aa94cd2990afd2dae0a8815316d51bc61a686f0abff086410a8a5cabfb48bc2be55e98ef22eaa7c7cf8f2bd257f48225103a20640d479782f11fb5564e27b8b989ceb39d4ac955fd85e20c147ef55fb8f96232ca7555f98f7a041aafbc5410b0957d60f68526abe70d2419e8bfaa3ef47dc0bd55f18a6a0e5495155ef89324c8aaf6c1e3239957ae0a89546a5d31df4974888ca5cb050497244e78d5e139aaf4cf8f1e654b9610692e502ed579e1258356abcb46fc0b255e38d620d0436e547d806a51f2af0c29f04c1577e202865ea14f429c0bb55dda3360cbcaedc135041157661c892a28807179420155d789f61de40bd91d30db157560b183309cc7398c3f255d3a8b2454aae8c62b299b18fc8d7c8b1117246cc3f691af230546768ce8106a1ff1794a664f8b9f160bb487f5537826a5642400c8012a6d573e108839511c157364408828ab97115405595c98a861102ae3c2290942045a8f9c03b23e65232ae2c03b23e602da73dc14102e539d673a8e7b05da3aaa8f1d1e3085506ce0d981dd0369570e01f918282fb14b439f417982fa077c0bc55c183c606ba184c2c5061156fe29a8e51245e06d2adec77908f64e0aaddc69702823ddaadcc7750fa156de953921d056156d66308b0b09ee3142ab7c55d08a5495e92b956eab6702ac22755b18ef64cf2ad7d5af068e0cec51855af94e20ce451e55ad958256ae1a38baaab5356a41a3833b15a956a65fd83391615569e5738347185d36b66d68f96ab4b2b045c3833d16dd55beab78116a67b085c99e55a3a4620ccaad0cac1175613e45cb559f897200b2acec19d0701566e035825caaf7019cabd55998932107aacbc4fb1475565640688128fdf1fbc30055939cea3a5aa2dc77b042e516aa0fcc1d08f630a20c5c21702af0f2446686dc8287054c0a88bec823f1a5ca0f8580812f055c63340718d2e1dcc06c856b042a1b6446588c30f9621640f5945f113a05dc0bd845d023e025c3808141028601c40c5879aab230db416d558d843213ec35881510ef25632ac7c543096a134aac6c5811126562e3e48815118e551c0bb82f10db156263b986970db1561e02f805d066556163bc821909f61602ac1d03505ca3f6aac0c2f11f2955fe41e87ad293955f68f4924c908f1fcc4239206aaf70c8412f530f89f24c3a9b7c21f26dd516ea12945b079155e6419883f080155de08094aaaaeb00cc7434dc3806e370a960d2c10b0155ce0f181aaaae307fc089556f81c6197a951d2a3243222329b7c77d26de2232ab6c227244955ae2ee9400aad30144a555567a82e1322a81d5030b0155963d994b6817702ec2c054eb8d621b7205dc8930d6253aa05bc0bb000602daab1d1f511ad558694a8580aabf0384158555d855a197aaadc5dd0c02229445691a1107646e41fb5559807a046608c83f6aaaf177430051eb8c5247aa239d21d08e550062e19400a94313e4a50479fa8aa1e7aa25d26928954e0e10c938290ff0e4c43f40f7843203da9c4c23d2711483e2db920eaa9b1af4aa648e5843623929d7c5c7275d50be2df8600a5af14bc96b53eb88f64faa994c213285d4af610d93288fa30e343e851d5a57a4752499c2131265333e2988cceaaab00ec8c152b58b864ad264fc5dd193d533e01e83f6a98f16fc8f7547b876a51ea067c55d019d4bc62ad92f0a8a7057ca63543b8ca2533a737c0431cdd502e35e9452a6cf0e3ca1d53658a96502a983c21126cd3946109936491d3152c98348098f0623a21f9c3e107e508d611a8808911b1df44464d87890e394224bc0e3092d15362b7854c834b06946c3555383da07e408b55518b86235a049c0930c5609eaaa7c5cd07ed55362dc85b702c200b420684f0aa9710cc0738470a7c71b149f155498bce17a43b753cd84464f32aa0c5472a81551e3588316aa8b027c04d874290af15fc42b845eaa8312d4a9fc1930a4d54ee0fb81ef03a954be3178440aa13019410454c784a20cc2a5fc0db0c961182919d2331eba0b9c798523385fe0ba47ee48e585760f1491988e4848b17741225103a2060bb418290fca2073e241778f5a9f1f3e3c88183051ebd3e3e17782ed1f1d45268a482ef21d952be34382daa78b15cc0718208926714c42be4931926224cc2dd539b8422086c10b8a2c989713d4625534f9d1e3aa41738eb6a5a30b1c184521b8caa16ea8bbc4a322ed39462a0939a9c7f08ac9a74e378eaa1d7439d4e318efe1bba6f0c56f278935fe11183da999f06146674cd3842606ba667c2130361324e19f833d160d312e3bc941a8b3b0c141788d1e856b0fd41f195150bf60ad42e18c93000e54942678c4b0b3a334c6a48e5d1ca2371411880430cf64b4431186292a5238fa2cecc4b0bf6324ca9284cf000e0ad42e183f50b3a32ec6678caf0cf6049c26e8d738086371a2cecc4b0bf6324ca9284cf07ea0ad42e181a507f2545420c841d1ae6) (ReplayFast.packedGroup 6 0x38dc8b6970f1d924a8e08094e69c6f034430b861d090a1124b3186ab2d1a136257ec12f09a5102630b861d0eaa1dac3b4875d2a9208ec3188295013e5aec32f83dd03da07bc0f896c900da0344242841b07d25c442dd40658c2e1874b81822d132e102414b92a3075a0314068871d0c2e5c0c30e899708120a5c1ab82650eaa1dac3b4875d2a922bf420d916d1d92190445b88631c6e598cb76840f23360194ac84e3788ae5adc2404afd86ae18743b1848508925bb471b919b15fa5a4e91894f109a94a8e30b97030c3a265c2048297070617ec19a83a12d8a5a4cb6c939b02ae5b3c35792a318a614d45a35715829a1362204c3570eaa1dac3b4875d2a921d8c11d8631013e5aec2dd82cf2d9207dc57e406d881201b2b89d22503de0cc2b88c2d30059539e75e94e71d1d45b68a8916d29ce40b2b5bc1012d993b2676481012d6d5c3eb868a9aa63b1d743aa931cae1b293c54e967d14dd5c2e6308c670a6a2d52b84ca97153e14d45285707858e4e5ab82c4a3089d5c0e04496e0ae030b341d655918ed61da43b1833327ff08249ff9590adff0d5c13656fdaca63112b7dc1410e065992189c7030626230ab7cc2c70a6a5aca9ffc76b0ed204c4aed44958eba1d541d593fe845308a40718495022d5bdea7796f5a462135ab5cc32f04c60cca967d6d918522f0cb5c8c011862307c2b28581076a1c0c35792ceade70864aeb56f1808600fc7bf56ef8ec60cbcb4a826caddb16bc2da865eadd71dec1e450fda1fa0b9c81a50e39ffe438c177913e95b713d457d8adb0fa22a9aadad5b52dd22c1427a8af6add313ec27c8c4cadcf17bc20756e59e6a5b8e1788fe0adc31274b5356df8d060b62b6ed69b2d795b6e0718470ad3b5a74600838b167d5b16b628c2eadb31de43bd8c28adaf31845858b552cba319ab6ac2ef1ec1055e3bd8156ada7060cafe56c98eba0a541be96baad6f40f48af85d12d91569eb5b95a6ada3176ca1756b7868a5adab67cb05189a5abc5a755f395aa0cfc5734d6babe635aa0c5c77b031555a62e49568ad9b3a3c76494e71d793ece7d982a11f415b2e25c84eead933b2481e8e6920d95b1e35786b117d95b166308b552be2319ab60c21f2d815b0e614945b17e95b0610982191549420e83682a121053e2e7c5903aad7f458417790f095fb099457e56bd98620e5c59f56bb8c620a4ab5ccc2904322b9aab8c1ef2ae15ade1a18b0a960730c459f838f18012b8e56c8ae327ce2c0a613cb410a62309ab5ad453241d1b7eb1886de96730e141c8839316715ace0a09396ad632b941068b3cad5f054c72356898d065a22b56c23b05315aae3ae87550a8a1cfab49d69318515aa632f86310531499e93385ef08395a9e0658114836b0e44b33938f03695a961be8292ad471ac45f55681a5462234296882b1c6e231cb4056a18b9252aab4fc2110722599c9c781aaad3b0e441c28b36ad370e441c98b56ad2b1dac3ae87690eaa5a52b48c38107595956b489654ad331dac3b4809d813a026c1045697826a0db416a53d1858e4f42b4ac5f504c156fe10995bead2730c4b298b3ead23179c2f88270ad1f135426c86810d555a36269968b825e0532b44d3bb09ad567e1f6959ead0f058c9dd8332ad0b07e41c0559d847608f44e9959d13615a0e2a18522ad031a4436d565b83de596ab3fc5c3295559f60a0820d0ee61a5cb0556618e0214cc0c29660ac331a5c3bc9618a3b714c40c291daacf701bc0bd567983de0cbab3bc1510d62086434b958d0202575aafec5352bfa4ca243ac8751059527e3578153293e1b729eec05d02c91f1e0a196770f8e085453c8a9d15121c0c3b993dc8f8f05dcb0587c70ee620349688c18acef29bc5fe8bed042a1dcca5055fb82a257eab3ac755241959ce1a0834917c559c63ae87550e7959be2a18526ac73151cb1c558b82a21ac4ac553f5847608e411e93f4acdb1d543b19474acd72164416566988f2107ab33c21107220f22260c4c10d1d565610e847b0b01513e9689595289d57661a295d8accb054496882c70626202ab31c5ab0b62197ab30c1af0faf1f5c937560b82a21ac4b05565f865e0cb40af825cac471a84b11565d8eea050429a95c0a14f054c853565b83fe045a914c75d096a508429185ef085e48a2a48c34928221a5ca485607871603ca94ad2952c0d59660f683dcaca71dccb29565784c209aab2ac26104e1594e1099640aca34afc2be564f880a13aab26c141058e05dc9f79546ac9710bc291564989f65902afdd5fb02ed591e024814cac8b08e411e832cac874a5436d5641872e5902ae0c20d0afa224c44887c9245a57040bb56418a6a1a5cb0cd6190af958fe2f38620a72f4d9c1c78183272d58f62029620a437196490d563b8686391ab1cc4bb2a7d391e10b8e46ac6f1d54af75635a7765082723c1410722391ab19c4b709dd58c61f683e909d558be34f85baa77708f41f6868d0b75233e1a593bb0496233ab16c7550ec658ae30f86f6ac530bc47ee56278d1a135ab12c23b0472557a36fc16109e11b6e36f87470db5588e2ad8e36ac4312dc275561f896e4772b0ec0ef041115ee34b87790af5586e16386b1060e587440581e32c355876183880b101a206c46283670e8a1b5ab0dc8112a8d15ee2bd96199126224446388bf0db21d2c93756178e02061439487d7035d)) (q (ReplayFast.packedGroup 6 0x265e2ba8a8b2bf61de452796411539203e3aa86db279a0c242ba8763066a0d2c407821d15e2265c23d8aad12762bbc06280d1242e2ba4ada52178ef21d74b2087d31619265e3aa86db101e0cd41a58af1043a4f3418485750eba191c3b18997159a2ab449d95b501ae031406887d30dbe2c341fc84050a6a5c6c57749978eaa08749e687790b02224c4638aad15aa59043588b0d132e1b62578c755279a0c243ae8af1020211ec90b8b312cee1f4c5ab521789f608743bc814102f21f2444989330afa14b4b8c821d0ef213ecb2081410aca5bf45fe8c5d02a24c0cb038c1895e313ec10e87792b1a2cc4b2087d317f9203e36d83092e06203c51d4ae9880a1b7a4cbc691242d203e1a583350eaa4f343bc84fb04325c345278a6f074e59c40a086912c151b6e18480652e06539c4cb880f15e2034c36d4a85871a300236dc34729a2086427d8779015e1d743aa876325ca2cfc5428b0128a62ba497886da95e3034cb8194e704320c2427d8779015e2a0c5784b0184e609b402f9694901f034c19a83092e06539c27d89970ef202bc3ae8755101e2c049728b3f13b62ba423d8c1d0ab64bc498e921a95d3086427d87790eba1d549c18ae92bd94b9615d9543165146769728be296035c0c0578309066a539c10c84fb0ef22bc654096b7149e20b40a08e4707221f54ab94ae98a5a0e0c39f480f866a539c10c84fb0ef2203c54282bb165259045ee4a858ef22cfcb208c30901f0cd4a73821909f61de4b678a492c822a12184c065015e5c0c3ae8309147a2c2c5678ae90ca2203c5788b01233a2c3a580c755279a2abc3ae8775072e1f447288ae1111e22441cc8853245a0f641ee937d199e0d2c0f6842126ae2c02184c0d3061146761d386690892496a184c17d0611203e23c866886130c2410c857500ca02bc3aa8763101e0cd41ec92252b520e641d381ef28a6595cb77480f877e5c0c3ae87630fa608642ba8c6716aa0e5cb0480972dae501c0f792a12b691f4e1d3855b24b50c26032970325a63b220bec06525a502ee8ce857e80cb18743aa806502fa48940f7820b07b20e9c1cc838307be4f34057876301762c14630834717aa30445a78c630306050434b8703035659943e98bf5101e0c2419740bbaa061d54032817d244a07bc10583d9074e0e641c183df279a02bcb2487c7068e02ea3e3caad15be2c340c185350e061f5c99440bb8ef217ecb81876309f602ec3e3832f246247746299641168d1f1e2f385fb0c8e1d8cb1a87c6ac931d54032817d244a07bc10583d9074e0e641c183df279a179c3b18b0b2c9256a41979657858a305c6338b552e165acab24d649065e48c4b6b91dd2b695926b6b95b52c6b13c420a840d2cad540e30e875500ca05f491281ef04160f641d3839907060f7c9e680af2e061d8c54d95032b5e0cbc9188a8b2bf60d1c58255fb8ef20d1c5168a3f2da628caa81c3df152a1d549e683d9074e48941058a9b0ef2293c54e964914752a2e8ee8a8a82fb5c0c30e8ec902fa4ffe1a394e68db71d8c23d8c1d2e3e486a0c5c7790d5e13d4a81417dae06019430e8ec902fa58dc30e85fb29ce4a5427d80bb2352185c2f387630db6514c0b191e70316197cb318631052e4ffc0e3822ca7ff1dac3b4969901de4ffa36dc0d30ef213ec10a86db167e0504afd8be28db70aecb8e8b2907225c420bed703150605f219fc0c5005905f6b1b97030c3a4a54b81861d29ce3b2419f8065150213ec30e96fb0c2e179c2fd817d0d5e2a248f3818b0cbe18c414b8383111a5a044158a9d118e1a5c36d418b8caa1014b1a417d843213ec3ae87550dba062ca4888cb07062a7444b817c867f5c0c30e8ec929ce0cfcb90d63725290cfe30e96fb0bf62a0410c84fb0eba1d5453786b1067e562ca48838311262a740bec17d0af95c7eb2280c501a2483a541d71f15060d1c51a571f86860d1451e571d8576086c5dc8bdd16520e5419fc6b1067e055ab3dc7cb2cf5100e02c8402ae371dd442b5719874e496ab8bc2ff1ef95c460ab96810d622edab87c54f08951f1eb8787c7169d5c3e05d87c7168d5bee3bd8a80a5cb0aec5dc47c78286050497287c703061a5c60c52178eba1d5490b56cf953a57c4527406581a60192b62ce3f0892490aac8c6972df50196b1b8064aa87050472381e32d3d2a2e5438a8b160a13d451b52a3a3522a2294ad2a3152946a65e682bb183d02ee3bc821923521abc08092950db9019630e80650176550c1a59703160a2c2c3bc8617147656d449d8aad127a5644b1e8399074e2bbc56f8b0d08f61f42aa1d7030c3a539a574cae905762b3a951cc2905762f52764ca9b185e0aec5ed40bb80ca099413483350bf65c0c30e954306962c1458580bb1d924a8c51d40bb8ef202ec10e85811126231ca758ad481771de45168a31042602eab5bca812cce293aaa1d7030c3a0194a73cae714760aec5664e378a86550a032c61d0ec60194b1882692e061dac3b494e7069656441e78e36a9cf1d8cb1894e6ac7b1d8cb1e921aab231d5414b83dd013e1d8c0f681ef079e13bc14b92092d91539e3b58769045a38de06280d11c6e106c202840d2dda00b40778161282e13ba71bc763090a1044b7686de80cb09a40328bcf8c3a56d25e5c40917ae13dc5e7440989f613e45e5406580ca0d2c132861d066a5c0c2048297074e) (q (ReplayFast.packedGroup 6 0x17448b3535f8be2097293dd27b0b9e1744860442b906646ec21553579e6205a47f8531d9efe05a488a5303807e39e296ac51d089547ce2e49240992718c432f4aab9556324a867c3412c15324eb6096b09507324c541834915a5334e0c2853119a53be677c90cf1f9241cc2e291f2a59f25842988a0aa4d71abcb515237a172529c7e44581843e1df42c0921925e948a60b58f64a42f0fa420e51a987d2106a783c281017e0a62555d6c1042e08445554eb18196113a723c13909ad307613f8191073e0dfa607d3ef02e52ba613f83a1052d2a3e06595c6951704bc3474a859ca248dc9ac4a8399262fda524c5ef2bbd291e75980fb1e15047e3bc811e94871de427a95611895265e7f882ed21b123a6523954690470ec4358833b058e1d3c40c88230fa3551c0f1c1e306cd1f1e96a926e80cb4d4c03245519e0e03ec7584071868e13e4357815300e106b6918942082af01641234097a9060a62032c097092a025cb3a97030eaa025c9e694e702ae0854764929509f64984ad3806502fa586429792610eba191c0d68c252a8223a4967847b183906b615d88cd17a655048d4417d87262a12032c09700ca0e7c14e4157812e125404b97030eaa4f347648a8302ae1d549e68a9d29ce1d7427d86972df62a04a4894e30d5e2a3caa08a8882af483494a4097ae061d743aa8763012e055c1a583d9244a0f7c1c18399074e082c0f681ef065e0b14918817d035a2c2c58287790f8e03fc5568adf0fa22c320d6c1ad16aa2d5c59b8b4f0d2e1c0c27d93e10a5a14bc2938b4a835b06b40a085511822318c9cb96610a5a149c62b4551868e1de427d938301fe11ec57441ad8282305c5218c6682fb2a2c0be8b0b145a28cc51f8b050d2e1c0c29a93e082fb06b40be8a9d14fa2a520d6ca5114a629341a396190a5a14bc2938a4a82fb29ec54f97092d65055e0ab80972e06265ca738551167e3b240d6970329ce05047648347149205f41c183a12546303c60041ad967e05041a392952db213ec0d68c251c8e4e0c23c847b04aa3072723c3832d5506b610a8531030a24cc44988910f9248b40bc80fb03591546b8194e71d92055c04b8997068e1dec15d8b2917e646a4723929502fb15440be4e4787221dec1a384fb270603fc90b4c0f8ad258024cbd70329ce055c10a8ec9012e0d1c93096dd0ee61a5c4cb8b3f02825984a508c25276646a24cbc773068e085415d8b2902822fccb3091a927662f4a40ec77309f649aa0abd7031d92025cb7d815715065adc527882d0faa5c0c76494e72df62a0c5408bf31512050440e8a79253a14b44cb817d25292fce27c96ae932f14b454096fb09f614c47238a8f02a648a4544481d95020e84b558a49151e4a5429884fb2bb105f6032875527c616142f784672d51055eb8194e7101e3b24b7d8097153a2a0c34b8a4f2dba0504b3094a1151e4ecc5444097ae06191c98e838302ae0e641d3817d012e207456a83b30d620cec5568adf161a0b1c3818773132d207610a881d16622ff40a08a7d2cc22fd41898bf294fb0d1c27d965c903b191c1d983410d6229f45ab8b370ee60b1c38195eb1026205440e889f03ca0d9a53ec341042a05045328c192cee59846088313181d29960a0815106820b1c0c196072bd61d34523d4c91025025e5858bfb042a0efc5aa8097182e319c0a0822b058e290eb85939682fb05f451d4997a6ce207c40e8815114607a4aa3417d82fa29ba189c53f1c7d05f60be95af0eaa0c4c27d95ef153229dc526959114c90c4e0a8817d0d6256bc4cb8a4314a6291cac482c70625265eb3e899694e314b471f4997841a0544b268a7c82fb2c2c5388a5114f62a7c1068141058e4e5c2968e3f2e11055e98e83832e063b24a73919d26ae265c1d0815709f613e494a817d2351055e10a81510682055c59f814102ee1f1440895eb058e30024cbd3572e06539c764919d263a0e0c3aa930309f6265a981c2152606055c6185357ae06539c8ce8ec906824d5cb90417d8aa21d543b185850b1207bc2788411081a104c0be53038ee61ac41a094912cfa2cfa0abc6b10682055c2fd8151068256c4a2d806f04824c0a9abc77929ce5b048ce84fb2b1620acb5b531d80ca0a728ced19d14dd2d061c5838d16811f0e3e188aea6070d5c13852f1872e598260ac397182906d60a081b4a5cb13e4a0d518f84e60c84137417d86ae5952032c17d00c93e260a8918f29d60904465967b04dd233634b877304360d14a3088cd28350196069806495e30bfc7c4406580ca2bc43ae87d2a42f0d1c3bd92e494931d743aa935e901f085c1068a4880cb0194578880f2d8a2c12407d2172c6e034406282152e060194407876325e2284c50a8b4f18c65ba40b08141072e4b34b308c56a5e30194b81880f068e08545a78c6302820e5c3b986972cfa5284b308bf5189a315c2a19228a4c330c415d8bdca42f5c0c032963715292cee1068b0182825c1a578c7552e0601944cbd5ef2529203e76496c518c11b6e2978b3a86133d9486982ed1fc9079e1af926080cb05f41848065015e5c0c3ae87550ec61b6c9e6880f07b248941c18399074e082c0f7827316020cbc0379231132e1f1c1a381e708f647745748b57168e1a5c35781532bad2ba61a384fb0ef2050497796412dfa570462e852d2c95079e27d87790b02504c44a81e72bf1) (ReplayFast.packedGroup 6 0x15ac2b38565187211e420c841b00de15a461a93e317ce17ec21d869103c207a43a48aed171a5cb435c8c3f284e232c3e58173096a04f4b98c54309a95cb62b585650ad230d42b3941518712e361a08b8cae4f0e949bd53bf989215ac2b385651872152c069847908a94ee6624843b08f2174c2b585650cd230f2854d3b90e51312662490a908f2150c9df4c49a152159c2b4856508f2312497c8c46989315a4854878d0ace3124854847925f142a6b9390a9087611e4b965727a152101485495b12e4e42a4b9885670aca5cecb9c8a07141211e490d847503fe10c4b5585baae7710ec23c85d308315ce623c844aae6342a423c8a91885e101454850a9ae625c9c2b285690ace311c23c90a8ae670d346bf5731ae4e15a42b285670a86311ab93c54f2e4d5cb626592a0ae4f11e42c255f78cfe1a04a9f41b5868606d2950c4052e5910f61f59726887711e4950843b2bee10f421d92a108f21d4c29f92cd03de161a97cc7550ea64be2511c6190cd910f623c843b254215ac2b4843d08ff14fc2c2878d186d10f621d8d87254110ee21d9731254110eeb9992a108fe158c2b4856508f20fb421d841b096a27ec25e84bb243611bc23a843d0a3a144c0f882052596136221dc3ed2e664a8423f85690aca11e4202840713f65c9425d921b0b7610ec3fa81f914455cde0cb802c971b2e3430f8c3eae6b15942b585692b1e30d2b99c56b0aca15a461a958f25415cc62a184d2ae5f10d42a4844aad0710d4b415729885e1fd2950c56b0ace15a42b2847925425ca46238c39110e5cb627684eb03fe1d8c23a572b8f1257bab94d2a10a9e134a950d2a10ad2159cb9495ef0f1a3122b94c56b25425ca420285672bde30ee3c68c3aae534f1c0f784f10ea657ba950c5650ace281c2b58c390ad2311c1f6847f08f2221cb1e847503fe5aac95087630d7a11bcb93c4310b752a4623784710eba2a4299ac19d26695c9638887150b755c7e0718474ae0f1fb4ac956878bd21af42dd54c98f0219aaa59d42f0b2a18fa6f6c56b0ace5c7a6cac7890b09221e2b585670ad2159462384051871219614f947690bb5b5c443853688ff5324b43856b0aca388423f886510ba11f2432d1bb2dae111c701447fad0e357c6608d2d08fe0c1467b447f9a5a168cb83803b0ad6159423f88650f6a52341808d9505de37b46da812d29655326b438d5f1c42384c38f856b0aca532423e5723880a106ab90c7a110720fbab8fc843107e213c419842700060fdab67c56b0ace5b3ab8ec62b04f15c462668cccad0f16f42b585652d0e0fbab86c06108315c2e2b385690cea12aab84c10f27895c1e07f8da68a6f159c2b28536ae07028401656fd813e00b2b7dc5670ad219d4b77924c8a6f1c7c29b56efa5b612aab6ec87d10895b6604d80a10fe95b5e2b585670c521092a31c56b0ad2518ab69c87d09fd5b3e04a84269c4f159c2b481230959221e8dd88869abf357c71356c1825e00b2b5bc05107f9357ea538d5e90c321843f448e98ac223a2b59c78507b14ba610f92e8ad63520c3fa56af87761aec3b7517ba2f60982b54d6a9060a0bbc7ac56ab8d8213c2b54cf2905e23f5ab51c68705ad1a2634486850edd5a661f387e910060afab43d68708f9200640082bead2b17b412f51918ee61c0c9ac91910e515a1e4308836ad0319fc33e876eacf71c5c31b837eaceb05240a592a4ace31e1c9004ddf8ae61dfc37986f70d3a1a8c2f6921b24950aa606d82a89bbb377c6ee8208a36f20ac4168873112e139caca8a75236e2322b32c6b70d6a16ea085c21b0215595e35784f90db9595635c86eeac9b1ae497cc405254207fc23a410ba5f2042a273c15309f2139ab25c78b2ad959263058613245559063bf873aac731014a02521586924852b1bcecd05e23b5ab1ac69d1c6101fe35c84f080fb01fc000807cac672d8452f82bb170d58862f9876eac17025c2295601a8aa00b4952805f056d0ae611c82b89a1f0fac2294cb589b232d426a43cb84360f2a3d8c7b11a1d1eee46387baa7d30b1c18b42258aae08949f448e987561d020efc3930eee4d54a0841dd83be077447441e39056209c40a881b03c60c5aafdc6090c2248aaafcc55b0e81568e0b193e323ba4ff4ad155ed8d4a38c2af5c75d0ea219aaaefc35d06591ffe153937d10b21ffa15ac2b51aa947163c491c4abab186c3c3866c96eb2c5c5c5838f16e94d7e1c48b5698630ab49af4c238eea30c259ecb3d185a14cc6114c5798ae318c2998b4e8be318c42f853978ba24e5a407c215101d571e35e9632ab830d04af555b18d7a588299cc64b2671566e01b954eab27172caaa55918f1247faac5c7112c71502e36295d4a7fb17dcacd53cf82ba502a9b2c71526c90e8e1d193fc8a0f159c28344e18ace138290bd3d9279d095624282549d37485c74d5267a42e499aac4c7790af955ce8f483eeaac35a1c8ee555d974e2e5427c8abe8bcf179c32f5543880a4f8a971c17b25c60f129afc05f26bd547e0fb8526aa0714dc444c889106d53aea8f8832a9c701040218f2ea993217c4598640a92313dc60f4beb82a2054c5f55461a8c22b0c27a8abca8c313ecac945f18be25572233c5ef08ce197a008c0590021504e2e69044a7df24ec4ff84f7142525ee48f897b09ee25fa7cec04f00a23e729cbc5c90b86410a9c1c5c50b96))))) (q (q (q (ReplayFast.packedGroup 6 0x4e0c83f945922a6419c70b8e1b22ce3c6407f82a52b2657143f587e9298a218c40187f709020b041618641297e59acae7507f882a3ed403083e9008a58bc016823b20fd58be04f907fac0a419c8b38db320fd58169c194588f871f0ca7355e594760ce41a3834314de2a6c54086bb2e593ed620984150cd201841f4901720864e5c1f788370fee18fc8f695e50c523ed404295db204d579620a8413206201841f4863f23da18a47da9027047602ac60d802d1dca021c07f8a5eabb708ec055802caba3103c2d48440aacb55941ac835d21a6089c9e2840eab2f156c26c5565a1fe103c9e2822706a652ce35d8332a9631b348355427807a03fca4654139e660ba47ef430f8b620c3aa04c1ff056d4f0e1f4840b2c3e16ea9dfc1f1056d4ee6acb8a94898b0fa4205815d0989026e04d87f4898b13bc26285baa75b170c2ee81189c6f38dc26c53ab9fea1b347fc53938a9e11529bfd24317494dd614e809f052d4ca641a8837262f1e643fb94b2a2430a3c3a1443f887e1fd2784cf0922425a647f852fb88f62bba961d23123cd4a2627c815323ee139a92fd591011546de32896e6a1ff1ae427740c981924bea875c47f2ca9434e3629604a12342441768f529ec74eb4aa843c395da406a188c2870e2e0e02187c28324090a96ac987e910061fac3d987e52342172c01d80ff2b8a02d416082c313ce002c0478091054a08441e185950c4e091c187831125853d5e0b8949c9cc7013ca3347f98ff24a9a70fd37507cd3866b6988449c2b0bbc18083051ead380670082ed05fe43aa700cf7705ce3d8a3e6c1510f9a57020d8c183071e06c20d6c1ad23cd37e600a8045262d37ae92f86aa9ba32d3c5278b2904560aec59f4db38b960a84ae84b3396722d045994da58c861c741d64d93858e434a6a7c2b52d0134c62b8937e9a572c2c9a98ac299ff4d640c18a85104211e43ea8117015e4ca2547c0e1151d2abeadc8aae86c7060c1b144bd84465c9a0cbc197097a149265fcd6b1615322e02396c08e971ddc0c285332721143e2bf93930a1d0d9e3a5836698df1e3c1ec4c6d874e5aca625c2f11fa13126027967e98770e340a34b8d8f165cca5aec34d0d761bda5adc60d0c2a16ea5a1d5e504112bb6b5490f905da3e12411c5d10b8a4462405c5c328251fee2d485a10c410ae611d82b88ff347748ca47f1a7c64ff4a0542798776056caed82438d760cba049cda500f21fe43f88c8b009e024c6988db31c3e208c6c9862b101634ac2e5803523061f948d991a104f20b1c12147f9812634c46d98da51046202c1dc876b0eb20eec1de866717820b1c5dc47f19b4a208c40583b9077a1fe413487f116b91fe669580931a6236cc1708dd08fe3208c0498d311b66369440583bb077a0b1c5ad40939046364c70f8da51016024c3fc87f100f243fc6fc88231b26387c6d2880b012646cc458862b1ace386420a88231b26387c6d2880b01261fec3d994b1015e322c63791e490470ef41dc94831c02387c4118cbf0c5234ac4f3c5cb28e6564a469d5650fd5208e6958295104637aa465c025002a0532411c0af1a620b9c6d9480b80f20a846c947d189f620ac46388730f920d243bc84e702a6595c625941d0b8201448db47c386724672393c7271a9d004611980108e4f529c70a45d98fee47b228fd3ab11ad0c5626e946c860f47d446441e98cea12c20f2ce632305078e28f851909a9077656081411641051e19d82c70d621c0c3b986970fa2202c46188d325a20c1c36b87270b7e051c40f836703ca208c2ec8155807e33fa0a3c6970e061dcc163833b0fa2234c39387290a5a1ac446186d70b7e17ec40592d1060e00fc0f181dd11c20c2c3648815062a5704aa385dd03d205544118647028e1f0c4658ae5118a2c12465c2410bf638fcb7f47c3919638fc55c41478a6a051c3e1860091972e945c288c58f1e199a0eec33b058e07723e8c81110361f423e5c53504264f823a6c1ef2449151635c84ea88ff1a9cb17443b877a196c3b741e183c210ec2a7856b1892159c23c81e11876161221dc47903c210ec3a685a50b4e174c2a281ed03de1f2c2c287490ea61d44294847f098613c422a841f081a306a3e5c54103c1151623c854503c11d3623c81e10e9a15140f7928908ff11e40f08c490ad615a423f474d88f2078421d874d0cfe1a0429f95f50b0d1d3623c81e1189215ac2b4874d0f9612d44f347cb88f207843a683ed0a8a07b4b9285bb0a7e50223a6c54503da14fc3a4c5270ea216122a2c53f0b0d0786624843b0ad615a42b28c3527724efc5a187cb081659bc2fd856b0ace159461c8569186a1a440f281e10e9212d48ee8be715da1514350869f2b8e310461f81f702820e5ca1391cb119614b49e145458aca15ac4f589ed0b7615a461a8567187212d48ee8be70bf65c94348874d0e922e346368c3f284e230c4628811117e57041628545033a0b1c602454593da27acb92852b0a4e4a14296854507023104602838f0e5131b625a85630d721bac9668c6d03ee475c317852a8337066cb9b566f8ad215942b58c49186a159c61c84b50f9610344f689eb08f2107cb37819b032e00b40239730acdf15a42b2856b189230d42b38c39096a4ee44f689eb0f96102cb92966e98370114b814b8d866a0d0419e8b8d187e306cb9dc6b92e5b1e2c37b47cb9892) (ReplayFast.packedGroup 6 0x1e2412192952a2e0b3410c8f092bca0d0c9308c0102fa1c0c38293e0a2432f8c612c6f504820ad42fb901907d24874ab6443f882a1bd4267828f010e4cc420a901924ca1bd4977841300c210fc90782790f1213442c2443f8bee0fa423f843f184a103c8ee912128ed483e1f492c8851f105437a93310bee4bbc1f493fd051e011414c828308fd0a3e99893fd082a4064030808b25ee1bd412082b5232a1aec2fb92ef08260fa4147802d241e466c353955d250a11ca998c061082a09b4152801724be0fa497782a5004a005c998841504da2d742098669174a2b048cb84f72b922e5a977c23900520a928cbc6692b4a3c225f1c15d21fd0a3e20983e9002a009415285f727fa465caa295b30e8509e620a901924ca1bd45ae841307d20224a68826d045a0904a3c85f7056a11fc13c843f254e309414787430c7251dc0549422851f51e4053828f17c60822612c0a3014a18e213cc41504da17dc37a94d107d211fc35286a70d3e090415a8b5d011208b4043901924ca104c3348061005a09e40ff9383015e5574953921d086251dca739517252a112cb578f090686150c3b88c25167e5af4977538388aa113c265843121fe4a9a13cc3e900c2021c20a94d1005a1bd412082b504f2512ca3b50198ec61d5437b443f81ce10fa7dad383272e40642df90168d471a7435185ba97c7058ca3b4b5d8826105403083e917c6534413685f724923ed437a94310f1607c45ae86f728ee1d8c35c956d88e61d0ca43c63708fd3ed6ab68413248610540378c6d1f6a521c9cb966f28b240b2b3fc3a50f5d59be9cb8c6d0cd256d4202966f28b23fb436a9030acdf2a6c5858c6118ce310c06c966f053a0e641d29460acdf31843ba8b0b042a02bc05d853501a62d52a43c66922a24444807915327061b5454d8b0b18c2319c303821502da22bc7be87ed07ce0bccb048f13225207345aa4fb5882a104c921956d17c6021c13694d10cd201841f48fb5290e56d42029407277203fcb378481018a00b40b084b909de47743a9876328ee0f64912829503e21d0ab37c6d51e32031401684b923ba56a2a43cfb5082a104cab686691e1245748af9013290e1b3c8b082f905c20bcc7bf90f1225658161cc94f0a90f16fc54d946f01fe460c78b82e12de2034cb23812d21e13ed620a8fb5290e10549cb83eea90f4e5c41e87ed290e4e5c81d932920793ed620a93970826490cab68be3010e09b4a6883bf0cd201841f495b5080a501c9dc94a707de03fc41e8807057e0a7ca3b91dd097200b47da80c50daa3b62aeed03b0d9e40fa784d1152c0a3fc25f1d56d00c22f8c20a91951e1256b63c58b5c9e134ff414f91952ada104c92183bf082a19a403095ad0d8a022c0228f08ab5b01842fb9249232a55b41db95ad07b248940f7832f0116005c022829918620daca5755ada7fa0a7c8ca956d0826490c1df84150cd2403402295dd02c63c26ada95ad1e115776ab6900d008a0a640238017232a0cbcaee83d3053957761eb836b2ded55b62099243076e0fa40428089044e55b43a987550eae1e143c5966f04724ff48ca80e1247a4bdcaa295dd1ddd59be0428413082a19a41f482a5004a00a499d808900de0b0c5d58ba5175a2dbc10c86b102a20d0434b95d6a3ff2e948ff84b90ea613bab17cb7106722b0aa2ecc17268a517463355db82ba5b2aae4c15d2abb12e487f436186c20ce419b8ae6aa2f4a54a7384f725455316218840ea97f31845fa8c6318763042a30c4fb16aa305ca0395b918cd4cc635d933aa10303fc8544bbb86722eea806c06101153ede1a28b869f5b545c0bd4fa58972135a78dd4612ab92f8e1528855802e022a2bcc029004a005c9984481a22203fc782436195aa0d0c5f142c381122b020f4c2a5004a047420983f91e360d8407f8fa52032404c7cd85dd0c02229445688af1152219c3d98863100e1fdc05b848309020b0c1608d67298e190429a857908ae0e54a5f86230c4e403480a8855088222fc28185130e5207a48084fa587de531441a8fa50f32555a78dd00f1e363e7a1b0c36107de40647cd8edb0bba180445288a9236646843fb827b1f5a3edc80a86410e4a0a547fd4fb78c0222a43fb94c7088e40321b0c8350f3218042ee93291f490a9615283610b86420415283610b8657247d285dd0c0222b441d94cf1dce3bbc7db82a12ab5572615294d706c153162e19329299d4c5e2f986b9081d420699483eea0ff170c78dc5dd19010d86152836120d2177483f90811dde3c6c80c952b26e60f9a83fc2a506c241a42ee8415054240649c18f11aa56229445791a10fda46e48c14eef847601841f480452df90d861b082a50b7e3e6c2ee8601115a22a443187f71e2208ec8098eef298e4032788c2a506c23e6c2df85dd0c0222948d991a11f5a09ee150862b048a002c13d4eef8826403c03083e918363b6c8f6863f01fe3eb43118483090202ac2bb84572b9240521b0c2a50b7e0d8470b918286c300fc1f48061054a3bbc0228f111e7a0d8401680c302990d86022823b06c20a5a788c5dd2a56229445491a10fee46e4a6382a11e2208eca2b829720f30734b234f11808a01841f48c1b005a027c83c4eef8b7e41fc1f391831dd600bc2ee952b114a22a48d087f72372531c1508f112bb63bba83fc5bf1c2f1fa498b87e6854b104c20a83f91f6a)) (q (ReplayFast.packedGroup 6 0x9e41fc881d07aa2f6c5fd8c5102a210140a081731886501c3e28853267120765a3840510ed0f563bc84fb04f2009400b83d5052e230c0ca8b5d1126562440e89330a5a2ff460fc70f2e312ff6629921718b92d763e4814102f1230e14985b105ae20667ee945921e10f561c18399074e13ecb298bfd153a299460c417b858a104c20a8669012e1b741a880652486022413c8579046a026c15283351f6a0184037817b0d2220641ea840518a231340a196c72bad0f569218b5d07aa307a40cc3b710320f441d386ab0b564924b404819804a0a5c40c82930b6218d43e986aa903306541be92790e261aaa1eac02501de0edc2cf85a12492103c0ae881907aa0f3c461875b2d9520668df81411031307e43b8b4e96bb0094ada815d2b8e12e427787530eb61f4c35585a111860e0c1cc9461152a31845a78bf514ca3042461c3dd052e07b4b52417b812e1b741a884132486022411a809b054a009497784151f6a19a403085d502f62d74ada840501de230a5aed03f28b24582461c2c5076e0fa4ada857108160574ae384b909ae16ec277812b237e0c443a9875b079e1cf4a308bf5058e30420bdc0970dba0d442099243076e15e4044823501360a9401284151f6a19a4030817b2b6a15c420282ef05d612e426b80ef237e0f3c0f4900482f7025c1a884132486026c19a84150cd22d740bd840518a2230c5f64b5d98c22d3c5fa967d05de0bac63183a7200105ee0448097066a104c20a866900de21dc0bd8a6f17f62fa40a095bc82f7104c20a8669011209e404b809b066a0fe4037815102f61f1442988c317b6310ca0393389187025c19a8413082a19a404482791f6a1de45ae8f8890ef2cc45aa8a4f168a11eca0c4871949e0aec59448199e6251647bf46dd812e022420984150cd215e4951823506ae025c04d95c9054915e60448235012e0cd420984150cd20fe403784db0af20d44a73919d04f21b64b9595168db31acc0a991f7265d15e626d8089046a025c04d8335082a3ed4209866907f201bc2bc8b0b29ce2b54357924302b256d4582932f0ef221dc438881911860c5c36c86dd16bb0bbc0f4457989b6054c13c92891d922fec92186b32b6a3eb213cc2170432085454a9243150108d604b809b054a0cd420984150cd20fe4037843f046a02241a5834f25463b24a739289042e08545404235812e026c152843f066a104c20a866900c20fe40378ac1046a2e5c144827925122eaa21fd0d3067f04e48ee427982b61aec13c833302a604e48ee8b968513085c10c937f170d09e60ad8017066a01bc1a686bb24be2e1c5d283330efa0b3499e838516f908d6560815b002e08d409c91dd172e568427b925f174908d619990d30d76568204dc26327f9025e97784151f6a104c334806107d22d7404d80970ae209e4043808904da51e411a94e71d9251dc8f391dd02c604e49188347005a3c2427d9375050a0e7c14c859b013a37440a08f2528b23d9a11ac279082a09b4125809b16ba2b4411a80970512057413c841504da51e4044840516ba104c19f8455004a0a641558283088237842a5854104590cfe11a8289082a0a7c04b8405088e034c19f829502ba00947da84b909de13543ad812b0a4e1104311843f28b20fbc7fb93291fe910fe7da8fe72236533483b42358826113c14f84151f6a034c19f8295046a5164887911b223241dc8d794c6846b3fdc7d58feb23da468c11a433f96ba10547da84130cd20a5c13f969d1fca516488342c389721352144c3e900c209e404392ef005a0a04062829884f3025c20282790ff246548f3813927fa4bbc1449230851f3c1c016428980c20fa413f8299008a0cfa13cc09701362d74209841500c20a94a05801701160574334919717560b0c27d91fe812f026c5ae92ef0826105403083e9012e1d8cb73865d00ca4ff41528017004a10fa04bc09b16ba4bbc209841500c20fa413c82a504da005c0128289183e0a3c1dd933b0af2056c2f982cd026a103c9eb9709012d307e13c82a5002e1054136900c88e715248e3428984f20a940128017082a09b404d8b5d25de104c334806107d20a2420785f3087f4cec147c6692b42465a144d3d70fea038cb19427988264a9c14491bd04f24ff2144c09b16ba104c20a866905120a3c7848fb717550a3e144809b0826105433495a085134a9c235824101362d7420984150cd2022413c824b05120a3cada843f08e656d451d8ae715aa2bdc10d831910224c94413934d2d3a5baa239c4f917da307ca2d934d268a5a6a21fd5b51a562a6c6178bfb18a24c9410a945c851f026c5ae8ad08513026c5ae841515a23c2213cc08901362d7420984150cd23b24a7392a309f20d1c784409ba5de104c20a83e90dea406499882410bee0ad4147808705123094953809b04f204e4099824308e651da13cd2ef082a4cc461292a70dea09e42fb83e9086211fa13cc413082a40641479331184a4a9c21f87f503e2471426a855d04f1026e03083e9005a306c04d4c25851e105435c86f70f1209e406982888e0b0a0c14b428987d20184147808725de1c1401684150dea4cc42fb8299051211fa382c43f082a104c147808926622d749778705027204cc12184b9184a51da239c473290e4b72382c6f504820ad4a3c90190d22499433483e917c64a9c890947729ce1aecb57815b1bbe) (q (ReplayFast.packedGroup 6 0x30c62db85a507da1aac26943a984460ea493b4741874e1d02617c02b00360fb45ae4c29858e4d9a612c47b13e130661a0958c938728a44e195b9142925ae163896b0056006c4a1814d02a2050419c96071e890e763c2839d2cb249e2607cf2117fb529c7a54b8f8d7258c24cec3e907da1ac4357899d28422742574c9dd07d62ba45b4c49b08952ba62ae852d1512273c48189dd16d2276423d821d12a22e3c90093610ee22794574857e971f126c4ee4b698a9e127c1f5844a96bb053426a4ae9912248b45744b15a94e40ba574c53507d60fb4574844e9607156c2254aef8ab6114a574c0af036226cc99a89d5072e333a544c65d15112b9e4d98701266a2752544c3e907d603b423b49338ca211ba46fc19327b1230e24c844c910b12242374877a71a4d04153485b86023f7242bc34d07b121561a686bb065e07bc913481d8306084c3bc84f51266224c4478891118e206c9169213035e0b8c178941a903346549eb44b1a5b612c23fcd01b223a0be47c247ef802e00540e0819e8e931d241808e008e931d2479b82eb1e451d2617483031fc51b76a6a8d368d47520c2294625962a2c9461d8b128af3084c29892988a2718d41b9829287875aa41e1451186860ce45b444618a86485a1eac4fb02a20d04a0e42a592ea23e415d896c851f0274b0e4289872e29f20f4c40b0d8a55820bdcf8d1e620bbc7ae410397122dfc1c48bae81f30b4434740bd8ea21a3a04dc18f0442082408b80bd2335025e03083e925de026c07c8085051e05ec07c8089012e104c0f485f7247255ec081813b0196554a081c1e9012e17dca9a832300c2492404d80f901c202241de92ef082a0fa4a0b8227021e08841ae824525ee4c9414e828302060eb2122c2ad053107a604d80f901c201849eb82b70ec6576cb73417b813603e40708089077a025c977806102f604bc0968129025607a415b85ef2ac907a604483bd082610541f485f72a6a1fe419191bd25ba5c2431b923d06ba11fc37785d50ea21a3c942417b813603e40708089010a0ef404b92ef00c20fa4152814d0bee55ec0c7822124920822081c6a31c6103e60818413012e03e404d8061008e022c13182a5025604bc012854f27ae112c3a485872a5e4efa0a1cb03020e2cdc1ca8c18820f0e1c9af4103882a104c04b809b07aa03e409e8061008e022c13182a5025a05ec0958129025e4f5c19a866900de041c08181e90f8a1f24408882b283e050c04d809704c60a94096812b070635ec14e80d3082a104c334969c82870cd41e4888d2dd623843a38b05280e318c1a790ff15d22fd40a193e9182107a60f4847b160a05cc0a98151189a10fc5fa41e995de05cc0a98151186e10fc5f4410795022a5451d81e9111a20ac3e481792772041ca0341e987060a746bd80d314f20e1c527417ba7ae0a7c19a8fb50cd2490c1a58351280e4d740bd8a6f277229e4163881882f70efc15f88071172490c0f0866902f62fd46088b0502a230ecb038c6324aa2d3a0bdc47b180e2bbc5f48c3b09f619040bd41558c6e144c22040f987aa104c20a8669012e05541318a5f01f2040c030809b03d20a2422741e988261054334826314be0784030842103d22e3c23d8ba5048a0a2414c4245850218dc220808b0a82011422a41e9880a19740769305172e4c945cf8b7d03121c1c0f4888526321444296939e83d32df41d887d902a62b020aac3d501360a7c04b8335082a3ed41fc815503d23ed481d90431e66405c020924d29aa20f441a8837204e201c42f87f705820afc31f8641020603fc07c86250eee3b9422382452081055614f945902aa3e048b3915d007e20048c187eb0fd2218c40187f7058218fc320810301fe03e431486250eee3c648a6844722c609162bb872508fa0f24b35846082ab51640aa8e172306000401f8f3d0bba1fbc1224155a0d205547c143d5812e0f54131857882ab17740aa457981360a7c20a8fb5082615e4a2c906322a617747884579882a3ed420981e920610f56030885507aa026c04b92ef082a3ed4209806107d20a9412085f72472237c0459291002a00bc14c857905061b7440e95d320612076364881d1e5e3f6c178847f206920767da918326e6181a3e0d46f07cd1b7614e83cf06b91b662d094988af34a44a9a83232af609041de829d05320a0c13f82ab186208242bc83a507a2067c0f1876e8af30a741ae85791c620eb40e084548af31ba435196af1a9e0eb40c9871a87ab0184144c045011509e65739491185108d65c7847b174905ee8ba915f2ab641b2083ca95147613dcae48a888137025c04d82a5002e104c20a866900c208d4083808b02f62e94921959106b505ee20984150cd2025c0838ac1051208d45b7833507f201bc0bd8b9709ee1b620bdc0970136104c20a8669020e08d4152815d02f655745d5417b8d920d62083c0970826105433483f900de02242bc817b15ee2b34a738a3b080a035c921835115de2c14585864b08f608743bc845f10ae216c29687c12782041a0bdc579011208d404b809b054a009400b833525de104c20a866900c21b741db924306a205ec92a822304f22a246288c4d17da59dc629427987d21014077923482f7025c36e83510826490c20a8669011209e42bc823501360a9419a92ef1f6a01bc0bd83d518c22d3c5fa814102a2303cae043d5a486) (ReplayFast.packedGroup 6 0x252e1f686ab09ad251e35d86f29267156c50241af87d60fb494e81af13724cd44fc41af842206140d7492d8a8627e2489c7010eee1ca2487c93509ee28220efc5b70b4a16cc2d6893113f2281438081de91b300ac00d88d8920715744ac48fb83de48ea47bc0430ba25254a8748d983a205323e7c6bb065914368d08156896711e420c444d8ad2159c25942dd8f16493a0c5c7cf0a1a0b741d585b70b4a0fac1f688d90d5650f42ae84d5027a07340e2844d171e0e0c0c58a05143a250c1d281530432051c3be9376831711e446f8b8f0706062c03783eb07da23eca14814711ee0d0ca53893522964564282915a91f70e0c19a88f7074a051a47bc77726de27f4b0a893891b30fb498d42dd8a1a00ac00d83ed05ba156c5ae4885a22a0b8487842dd8056006c1f68b5d0b6e00ac2d2801b07da0b7435588d885bb062c2db802b294e0b742688f7f05da0be4878911505b20d3c44248d9829a135a450d0d905de448a442c3e90dd6537c94147cf8a1a1f3ca53912a8fb3477c29147cf8f9e143417382ff294e006c878859b1efd1f3e28683eb0fb21f3ca53914a8fb30fb4a5391588f9f14342ae83eb11be1f3c28280d3089a126c50647cfa94e456a286c50d202600ac00d803d00823b8ca988f308a1b0fac812901329aa40f2272c0350b9651cc8c144df8eea57f2253c78b07b1128626b873909a9122e2688452876347d41fb418b87620fa420e861d23521274489861f0932310c24289f1142a565444988c7043a28942fd847907da24f4af189a9284228041a3818a8857172431f91e911ad0ec68d4849b1305055e2f2815684170264316842a828f27740a389e507d6156c5b44147828e25442ae814704162542110c3e907d624ca105c0d31a1d051e1f5822113b2051c107890309423ac20a3c20b028e27843b984df094e008c4c683b5133a08844ec848b0e9e060c1d8448b8ace15ac4ea8d87139d082e245820b04424f1c4ec448b89be0fb41f589b3266a27540c2814713c21dcc4ce8023131a0ed425385670e9e0ec61d887d909ca122c4e844e5829e243a26fc3eb07da1c0c5734221894e051c4f08773133a008c4c683b507d60fb42b282130a6a08842be888f112e2284a2f8ae6894f008c4c683e907d6191c32589dd110a273a110c4fb1259051e1d88023131a0ed40a389d90aca1dd41098535171e274411089d5030a1c0425384e10f9e273c32588a109be13948ec850c8f9f0fa424284190c322772253cb8f13a2008c4c683b523b6122e0a9892c8763008c4c683e907d6035c06d8903139e122cb6d4221828e27641f483eb07da4cd42a1852327b21d740fc8477139e26cc1c7853503421c741f483eb075a56e489a8459226d051e0d080c98a9e30ba011c221028e032401183b125c227721d8c3b1151e051a1d8c1470192088401189b313ca25441f589d92b7211e475840238056006c0a68023270a258c11383dd0eaa4bdc13a85b70b4a1e2c3559259270a4d7425383b1143a2864add8938894f0e5c1c589ca87634d741d889cb138e29f449443b1844e038467f8a2880474d7411380230b5a0ec4a18922704be4a7caaf8295247a11e425389c3128d0ec62db85a50d560b7600d802b029a4a2a110c14707d6156c24e844a8193051c11080e10191051e5748c37028e0b742ae83b08af7385470044f38c5200421d8c96311ee2a2432992fd097a25544af894708f6247460c945112cd0b760a38ae9186e0b7449288cf12410b7616e83b1119e49544a343b1a4aa252a16ed35d151214b447b82dd119e25cc2db802b26ba0b6c544852d11ee0b7442a88cf130e16dc2d2802b26ba0b6c544852d11ee0b7442a86ab119e4a0c1f483ed2842262c1a3852d071a1c0c3b9869724de236446383b125ca25621d8c3a520123ae40e78e0085bb252c4d7899b04464d449e683a5097a0e341eb89a50f16309419a89ab09f615ea0a3cae9186e23dc2968a8907d20fb410788fb26ba051c16e898b12f2267c4cd856b01b20e340a083b103061c0c0d787cf0faa1e8c46d814f02a649bc4d089ab0d7213ca4bcc5b700560b6c1078a8907d20fb4a1088cf10aa261c4bc897312fa0d1c27c856b01b20ec40c18141214d262e4d788cf13150b760a3935d11ee2a2416e496b89f613dc4f98b8f13d10b7601585b706160b740d089b713ee272c2b5896a936f083c2968b01136e15ac06c8397185206142a189ba985305441d9932127e12c06107852d1601051e47b8a89028e03644974147a6ba23dc2968147124a233c94189290306250c1c78703041e06842db802b0b4a006c16d814d10aa24fc35587730d2e39d485480fb123342447e84147951224649ae8147030624a248cc56b125d051e9ae83b3041e250c494838f028e07ac4108c28828f16dc2d285b30b5a0fa41f6814f02b224c427986b9028e24fa48ac7630565243e1f483ed09d923fe0a988fd89ee4d2247dc55b186d23de47b854f121d23de01185ad07d20fb447d88f70426244c3c788fd255e17ec47f891918da0e9c19a937b03e24664132825f28420d34484818b122923fe3c788fd26ba56e447f48fd88f2480247dc8fb18a22454489878f24aa464c95588fd123131463c593cc91fb0e0c47e814711fd23ee46788fa986f2ba46179255186d310e5128779142930de1118c37286230c261bc4bd1305)))) (q (q (ReplayFast.packedGroup 6 0xcd43e78a16924326c40c1894e923b248429a891c9243256c297895c923b14cc50349138a664fc2487c6fb0e021c0cace489f870a227a484d2f507962432481c77707964c1c47a489f866e364a446c23d04720d3c3e7481f8c3e5342359c78d2bdd141e11e82390a0d191e1a884a683af088c0eb4507869a1f3a0acc89f103e242440f82390476557c0ac4495893627fa22fcf3505c63f8222ed5b9122d05660ac881f047208ec9288980870f034cb5642b991120fba0acc45d103e240c23c823904762444a2a82b10ec61d540f893f5134e05644ed922528620cd449d958d1441056640f891d28aa0ae4481845d08f205641c48387144e12544b0445d903e243c22e9625057211ec481891088bb207c22e823904765894928891088bb1174487881f047a08e411d945505621d543ae81f903e20e0422f897112ea0f749e683a7128a56e44c4445f903e51543b193f5047608e492889a7103e243c22e823d28aa1d7411d8239056207e41c0876327ea117c4d88507066a0b1c82d8fdb12560d5cac6861f21f617142ee8603236a52e2283c23904d65344037892b2832187c4ef445fa8aa08ec11c82b103e21d541ee94310eaa16e411e80290b4e00649e683a7029a1aac881445d921e207c11d82b91206244c0acc0d9043a08e411d945505621d8c323875d03f207fc9fa89a702b20cf449d41598efa0ebc44692e9105a14b442c845f08ba0fe421084f10a5227fc50586b302b2141a48ec23d047208eca2a925105621d74b4289c085730ae411c823b24a227ba489c383052d243e44f881f1213284c481c23904764942085c0d9021523ee7ed8fed05c63cba46fc47b25d523662a08440857303b432e82b8913f207ca2a823904760ac40f887552475207e4b693531325207606596ac86f708f411d83a106f5205e1d5874c902702bcb56480d874e1d3611d829686cf0cb419587530e990c5e1b383168aaf06742ab47e387d21bd435d83528e3313ecb0c46fd859a0e0230dc5ed04ce49f22dbc01b0d4a1d6cb248e308b6717742e286028b5b17442e18fcc8b4b1d8c3aa86ee8abf1adc2fc43c78eee4d541e345598f0e288a2abc23d04761c641c045478ca21e1c2448a2289674e6c1e2418b80361a7c353944a8037006c0c543ed86a231b21f5c3510c3609b21f4c78728e90f6e35d87892c550ea635d833087470e6c6bf42dd8dfe1bf43f140238ad6008a10fc14119a506be10c92c0828f0e2c298881c82234afcac440c981a655ba015c38f2535008e32591b0803700ac00d83ed0192135409e814d019204445c78c3102222e3c1f483ed284203242db802b05b2134c1d1869100460cd41d48ad08047051c1f483ed022213b40f780c92c621d4c2c4876307d607fc23b82dd0eb6148c0a786ad171e50840d7893f1356283c4e3821903120b1c18b8817102651ec406899925a20e1401141af828e0fa41f6811109da07bc06496310ea616243b183eb03fe11dc16e856b0eb6148c0a786ad284213ec3bc8925126a24a41d98707058e551c4098815101a227c968864b070a06ba0a3c3e907da044427681ef019258c43a98589029e2e3ca10802b003624e450c89a50682134c26a8691027a463410f8a1d029a0e8c4df82c72a8e204c40692d1070a49540a3421f81920fb40888b8f09a616dc2d294f683bf14c410987752c2d074eb08881e8223032408881d313fa077c2ac94351861077e0648c2e83a7032461780c903a6151c2ac8c3083a703241f5943d0896126c50a411181920fa41f6857509a61a4408884f707b630bc35288df1286243c297877518a2051c10f83931226236c49088970c3e12cc2bf411181920fb426986910b6e16942d985ad126213ec5018c2f0d4a237c50289f90a5e077c62881468193074c088855f0192155c1ed455f83a604442a780c9127213e450c85578aae11244a84557819603222a3c93909f228621edc4f511b10b764f6896b125d074e0e981a1171e155c16e42219f76529c84a41d387da2e3c06485b7005616942ad86ab2c8e135a088c55b0192032c2a381d313fa28143ba811112b2084c011898f019202bc29685b70b4a16cc2d6890901ae11242a18a01044227e44f4818508f624c48e6816b0175074e2a381472d8a0322088c0c90392073c0e98547028e4a2c47d83e90f160f6c1a886eb083a106408892828a8f032448181cf0abe14b42a3928b0d22077a2afc55f120724cc4ac85b30b5a16942db8931042e0324057852d0eee06d247dc5b70b4a073c2af894a91b313dc49f40c981920fac24d844e8193153c0648a1509ee24f22a9c29d05320e6414941af8046248a064c1af01910b7616e891d09f615744af42dd8aba259a0d7cb8f11f606bc16e8a2509f6285216ec3e907da13b424d841b05ba10620d7c3eb035e113a16ec61d2cb64a0a0d7c49b127903260d789fd0aa603220d7c1af0ab628141c185b70b4a16cc2d6893111b24a2c348890304321dd429681412c2e24b20d7c9330e3a06bc501855d12b2153c2a1896313f906be2ae89590a5a0b740a389330b6e16942d985ad072a24c40a09411271e06ba16ec2dd12a2126c500496393f20e5c50282130d920fb44b184d7027a59824b1c5b71b01255624d967089c30ebc270882d260d25461f4841b0832187c941491d8aba247247dd6310ea60fa41f688fb09d9) (q (ReplayFast.packedGroup 6 0x4b5a058c74d0706056415d877d25d64bd495e852d0a6a14c441680af10b202c405989b48163155c1bd8a1080e31d341c18159129a26bc2ab839912d2253c48e82bb25d50046b8d93df111e143c2bc8629113a1a6434a89ab0846051409f85e1002101561c380230e9a0e0c0ac83b500e2015447a8905121a084c0c183cb0ad6036c480858125ea4bac416852d0a6a14c442c81eb122e242c9be933909c61c34210831280ab01c41c380270e9a0e0c0ac83b5045e035c0588565043a015440696ad015e04243db87b90f7a1ff4429922d112a03dc0c18e51199e1e8c0d589f511e6051409f937d26720a9c02b8277030103de1df80f680ab02c410e856502b2035c038835f070e1d341c183b5045e1254490894f11da2734b5680af02124fec43b87b70f7209dc3fe8853245a0aa49be81ab199e01540a2813f030112560ac874d07061df440992bc816301c41c380230e9a0e0c11e823913d6257410781830162275c16489a3092a248c4844495847208f40ac820f0592268c86989fb105a51ec0a989368593056406b874d07060cdc1e2882d0f7e204c08440b191de203450d8813059101c61c38027004605641da823d045e08e425982bb01ee02c44f588ef12fe275c32583eb101a285c49b8a1b187601c44d190d313f503de0ac83b5047a08bc11c895311d6253c4a2864b101a0fac4b48965123630ec038894921a6255a058c1590966035c1c38027076a16e411e80290b4e08e400c818301622034adc898907d628ac3558941029a1de44a1910301ee26b48698494816302c401344b3804e11769a988f88797203422e43138a4612d4483422b8e9a0e0c0ac89d713d61ddc95e83cb105a209c3df88590ffa226499c82a9006208e411e89a321a627ec0ac864b11de0ed4117897f02ae22343f98a170f5601c4a4e40b1a6a60a92013c0230e9a009c4b080b1074a2492058c74d01620e944ed40b1942627bc40b8a270e9a0e0c0ac858125ea4bac416852d0a5e2164505937d0326108429284b527dd009e0ac89110046284c4f7874d070602c40138a27101a276c3be92f525d64af4416852d015e2164059d2f326f9009e3a683830a6a4bac4ed8399004d02c63a68925074e0e645138027ab722702011c02702b20a7c01080ef044a1accb7689ef0966289c011892507be02cc4c08351069627045108c3b134d008e513891112c2083c2b5815901ae15b41da85b90052009c2da80b1076e08ac3c880b313821c0c0c183131416067c38d82090ede053c35681eb004620843b989bf14425abc4d342c98306083c2b5815901ae1d341c183b5045e04249fd87b70f721ff440d8853245a0a9c154936726fa06c40d5827700aa0b24299814503031e6c427931481670e643a640b1944e24444b0820f02b2192c2b588f10e9a0e0c1da83ad13b6155c3bb890314164af4416882710521c0429980b101661f5441288590ffa22fc44e87290e56060490f930b26720aa42f1867309e512ce35989ef044a25843a683a1074e270449289db030624444b0820f02b2192c3a6838312760d0c25988e5105a2164a3d933902a6054442342a582b20a7c152406980d25422547c6130c1616ea544c9dd03a91f8e30c87e294fb09042fa85ed0569299680482f11fa928a60c292d92b9a573a287c1850426143a469c0fb006a234cac948a389d64f8c35e82d891031c0420083fd0bbe11644518881261128968098e8f006e40f4a6a9024944714fc2c481ef259928761d581d8908f211c0ab46078bda08e44dc46058c0e163c3024033806635d204dc5ef2c41006e00d809a9433006c9ed430f80360c3a50ac01b21d5283e00d8c8a941b006c5ad447f803611fa504c01b1835281e00d9724940b006cb43419b8036066a501c01b2c01280600d9674831f006c0c749fd803659924fcc01b267527de00d95fa93e7006c9c349f1803658f24f6c01b243527a600d944c8f3f006c3cf40df8036037a4f2c01b2895278600d926893bf006c9c449dd80364b2a4ecc01b2665275600d929693a3006c90249cf8036492a4e5c01b2455271e00d919a82c3006c0b0402d803600b22ddc01b0b75270e2ae9270937f0e349f343179056209c40a881b062d21ae2b78d0b1a9234e469f8d4308b221aa4ddd6371dd123f60a9877d11f926e600d91d70c6a11fa4dbc71f0c8126ce6258fb8935f1d341bd83ab129926ae11e8239060a56024d4d1c70759269610b92e2925b24b422749a1847a08e4a59493f8b4624fa26fc21309bd267e1d093688e930e0c3a4474b872a1d2a49cc77b1271267604f96c8926b16e449a499b8f124c8a37ec1950df9215e3c5885693331734a67480b8ba2202a4c9c78f2401263e35a9634931b1df4611498b83c234024c3c1e11c0d260e0f08c9692fb0784726497983c2392a4bac1e11af125ce0f08dbc92db078469e496b83c2332a4b3c1e11c9d258e0f08e3a92bf0784724495b83c238b24acc01b053e056495249518ef22b6a4a5d6732d8502ee10e80ba92870e2c532493f8b565a220bac21302e924f619d961a92730d245f941b5842e06d249ac6bf2d6924ce1cb965c92630834b04472d8eea1cb243fc5cb235d0e16297887e81d70e145a0406d81d601b2497d2dd2b6d24b622a854b088124a62dc85a70dd61aaa31dc5c90c7524960ac89110576276a491c3c50ef6) (ReplayFast.packedGroup 6 0x14bc58e44b38966126c2b685712b6a141a259c4b300aa355470485c328b234fa259c52d08f2112c23c80550a5a15c42b7857308aa107c20c80a100c2574202ac765040614b425984d529d20ccc02a86eb0ba61d7c6f585558fa60d5a259c67300aa133c37584b31a22356c6978d431a9215642e483ef106620dc41f87f70d3234d42c095291cce1b62259c4b3294e1552395cc9d18fa326c34cc4dd240d155602a84cf1ae2383470880590bca13742008849108a1e9c3d094691b6e463418581568967178c2f584150822492402694a71c12323c25985548d2b007ca99467380aa133c33986950e561a642f1472ba94e330a34cc6990e5613743c8d4a71c191caea538e108d33529c7118d71240e5c1c42446959a22356c69a8d2f195e350c6a483f309ba53aa339c52d082211522f1d4a71bf916762b685711e3515566978e23191e172c8e4454785de0c046d843eb87d60bbc1f243eba94e36da1f1c56f0ae20f2ca6d83eb1a0908ce1f28d6080ab015429683e3046638e420886990b0108ce11983e30bc6015429682ef09a614b4a748db919d610442c094dd0d2a11521f1c2330a8e0f8c29684d3078a12a4a7486710aaa1794a9c45558b9e155469382ef1b6d155e70294f51b2d15562e7823110661f8417785550c5218ac2ab94f51b1d151e11983e5a94e38a2119c5e300aa35846888d5b19be171c2a382330ab219cc69c859d07ca1f7c41d83ef1a5d160629685808ce735846ad871f0a8e171c29686731a6a104434cc455078a1a562d895288ce7156411983e30bca47c22f1c13d255110a633a86770852350a2cec52d0bca34d42c0c41108951566314862b1a7253d468a45578ae215bc6dd94db1c7915562b8856f1b96536c72a45478ce219d4a6e8d42885353a468f4387a9b6134a02acd550a8e0e1c2148d2f1ab61c7c02a8d48885335542a383872a2a529c7118429136d151e6aa83871ac25164714450f94a6292c2978a4c8a0f3844a538d4889e7183c2dd44e382d605b464444b3820236a224acdc109ba36e2249cd390a0a350a22ec2ef1a49108e445853c835f054c0d743eb9cae0c146a143cb8796343466f82ef19d50f2e2ce8dcd05da35821e2c4d929ba134a1dac04f00a20fd21c3c5c10b8a35821bdd4e91b6d0d562ad86a525190c4e4f08a1885935b9418296d4855301149d042a5a7fa4f8a13bc215284a29fc084422f825a41e2091c123095d082e1058d5c83c3228c0ae84ec8163174c375867880ab1b341f78021907220d445d8799234d00460088021091e1944335822f03c2008402a823d04721d4c3c782a52bbe02c2117c0110a8e00820f0c0110042123c46e41ab9db23c2c1778f0083030c147aa40db830a244a010c9110042036c51041458a9e136206dc1e10042015411e823904ee036c0a290d306ad05160f0805500221d3411e80290476006449d82a9030206ac7e88fb905e23c840a681cd028a03f411742a9927601540f0827701b60cd43a6838300de276c4ff877b054f13e4b0a40db81b60d141a3892a84ef078402a874d074a0e9c11e80290032289c34b814d123107860f080210e9a24944d3898114420d2c1d383a512760f7c51389610512284a0f0c0210e9a078451083a70732289c61d89c0845f121411e908b219a0bbc7e241e18616008402a892515a20d5c06d4145847a3b5477882ef1dfd041686082ef211102c61aa8ad701b5008601080b1124a0512010c23900420064008805501622494117808b0c3e09b419a888d00de056406b874d07060ed423c81e1127608544d389db02a20f144d2882b105a1f243df81eb0b4a05cc082964d03464fbca1e8960845f08e40c0822f123e187c137422f8e9a08f4014823b003201cc0d58fd11f523ee41788f21029a07340d08ed524f64ea47df41ab835608aea5390c0835701cc17783050b9e41bc7a2814d039a068477887b12305060611e8070816302c44c040db847a02ce8508fbb05de421202ac74d0b72169c0598055124a26041d386ab01630d4440f4055802219440588055030223e202ac0b300aa1d3410e80db03020a9428383a5073220344b7891f128a25c4b7c898881b7004432880b080ab004406d81590b72169c48682bb12fe275c0c0805481b7124c06d41818022194424795d48163123c05840b3816605160088485027f3f14a5390b481ef14cc51440b388f216e42d380b313364d1435540db8ca2266c05840b388f2004405980db0ca2575405840db816611e4008874d0b72169c50980db14421aac3bc87390896115421780af06f6282c4e081890e9a0e0c1d383ab13b62584967939081b71d341c182390c3e2234a68826f134e24ec19a835100de05444ed89a5272a4fba059c98108f200443288559016316e42d394c90d5501c673f8ea11d31015640686aa8023015400884790b7200a42d3801900e227bc23d8a13269a153caf7899b0f061aacb8a407180aa0044038847b26a625da038c6b326a625fa02ac45d1221009e2aa88c280473d4c7a282ef1e4100463a681590046009c1c38055096600444de895d07320dec10789d714360aec164822a80231d3410e8071016200444068399139214d44b8874d070608e41f589c5124e0d1c38c4011843a15940ac80d70e9a0e0c1da88ed139a26c4325855706f6274c4f181850a6239443ba890f0022))) (q (ReplayFast.packedGroup 6 0x1543b28203015a0e1c15a8241066235541489515074654948c6875f0daa0b846db804328010e8e17c8290870f0e8c148852d0ae215bc17d82e1070e37321d1c29100aa37a41d182ef1b5d0e8e29694fa852334bc0568d550b860fbc02a8d25106a1e640568d550522327c6a4429180aa349441a8799015a3554a8a82b51ac21b3c936425ba376219c12d423f847e0a4467882f319e50a4617c82ff1b9d08fe6928cdf05ea34a2056c055040615c43b2857308ba02b4148823f254e10541038331009a0e8c1fc83f109261414021850d05c23212286d4670ed914167088c8f02e200d403d44938f5a20f46ae82e11b6d0fe611f82070a5a134c3d1858087e335246978d0b2a2231ea1e2c2fb04650e8e29685710ade203211fc0ad08ba08fc7158db8847f02b46fe829108ba14b42b8856f29b6134ca788d351aba0bcc41e8df10fda0dac6cc822f047e331a148c0ad08ba14b42b8856f196a135400f94e9040e33f41718db8840f15c42b987de815b081c05694e908ba0a4467582f91a3d0a46103845d05c60b8466f41fd83fa0b9417d8d1e83fb07f46e6428b82e200dcabf924c840f02b4a7484cf0eca01543ab86f304060cbc22e805503eb1d5c0fa94e483fb0b941708d60815b141c2498791078a14b426a84d308ba0fc402a8505047217b410187650a1a0cbc34185bb29e204b41fc84dd0516106c24d849d015a53d42228298815b14b4056804908a502b610180550eca0cbc09687570ae215bc0a683a3015a277c9518c7f1b5605c46c440ad840e07f414880c301590a2e2f682390ed2081c02f8267008e00b412e828b0e85124e1e2852d09aa134c22e83f100aa141411c85ed04061d94286832f0d0616eca78812d0ae215cc6a184dd0926017c20b8047005a10e443544938ada15c42b78c7b02e22bd4579852f0a62124c57d8aa729ea49ca286c52d09aa134c22e83f10a0a463430d850d1a8634bc68f8c7b1aee00dca82450d8a1a0b846e0450d8a1a36dc6478d7702e2014401a94a510dd14360218d5d106620f443387ad1aee3d5c642450580aa080c3b283311afa34446b8918d1aba35a441988671aed0fc629684d309aa0fe402a82030eca0904198918d07e2481c2828699092a383418681570fe620ec1f785c91ca9141629684d509a601543b2820304820cc48c68e111b8a0c3428283ef0a1a20ca282c5051c210fc629684d309aa20fc41983f11c220fbc282c5c91cb90fc641f8833108a1e8402a876504060904198918d07f2141424a8db71b820fbc1f88593000a12ba282c8490f4e0c340ab445d80aa081c10181f503fa37743fe85051b5e11746b685970f7a376a2cbc05508ba35b43fe87bf1ba6133ca6e8de90b6217341f78833107a20fc3da85971bb2378c6eb94f52a52364465e94271b41165e02a87bf099e1d943ab86f303fa081c10181f51bba15b42b8849b2b69117602a85051b5e080c3b2832f0ffa1efc6e981fd040e07d46ee861b191200dc1f8883310ce35dc6ed84cf08ba37a2282c7fd07f21efc02a8dd303fa081c10181f51bba0f1429685710eca15bc11e94db025a134c6ed918d29e21a0c26e833106be17b42dd8d251aba20cc41f88671026105c64480510802165c25585051bae53d42228d91197a1e5c6f3481380aa07f4103820303ea37742b685710ade106c6ec805f008e15dc0168c4708725472406d4db231a134a3fec0551ba6375420a8c89082237642f59249009a01546f385c92aee36823dfc0550a5a15c42b78573196a007c3df8dd50fbf17ac20747bf80aa374c0fe8207040607d46ee8cf1106220f43d68833107e14b426a94e90eca0cbc02087690eae15b43df84170c3637646b685771bc60adc6d08dd729ea364433582a117a91efe02a81fd040e080c0fa8ddd09c6527464447bd89ba1a64a3f94688f730a7414c828707591db602a8207040607d40fe8ddd1a9246343afc2e11b890fae19c8be0878b174c1e240558ae215cc02a92a704821db43af875707d629f415a85d30dd60994949849b08364c4c4c9835c8f6f36dc1768cf88f63011c0a6463b869a0534009825e87d718ec29684d329d20faa2a3c5471bee0b9c6e643c58a5a168c1e2463b9a5e14b431d83c51a9235842e683ef107222ec33887b10f72355436687b68f73015429683c50b4635842e683ef107222ec338826525261b243dbd3af1ab51ec602a852d0c7613641e28d491ac217341f788350f321ec409785710ae64a9c3b287b91aaa0fa413285ab0f6e126c20d47b9aa2a52ea3dbc04725224c4c1ae9177029918ee3d88055048208e43b6875f0eae29f415a84cf0d02174c3758cdf0b761aac41886230e3a20dc6ad87f70c751ec62b8857300aa4a9c120852d0eda1d7c3ab84d309aa29f415a85d30dd60994949849b10d6106ca7a929125da4c4a0d2c5d105da06946428dbf00a255dc6cd47a38ae215bc2b9801d003e155ea7c8440896701141bdc0cb0115069667e82ed1b71015602a8d55034a12cc36485570f4616cc45288ad2366468441d8d5d06f6001c6618e231b5209ec14a8d9686f716cc456883b1aba14b409e84d505da0dea3d1c4b30d9201546aa95150f45155e25986c900aa3554a8a81a50aae1e8e69786438b8631da2abcd550b8a16cc45688a910761fdc6ae8def1c461c948e186430aad1e6e2e18c808ce7) (q (ReplayFast.packedGroup 6 0x15c434b8c4e80ef13742b6857115ea2a9c03b858d08f61b2c2bc41a5816202b40fe8dcd194e363418a83e51aa9048e0908059107e20cc6ae88490fda02c47148c8f0b9e321a090cd2f0a0e016463d82c51a8613740fe8d1f0162358421481cf015a0154393959b106620fc4338699062a048c6888d5519be0f940e883a2800f32bc103800680b3069409080b1015a080c1e58cdf2a4a10541e28cfd19ca01642f28cf9008655e4a154203858a02c40e781fd00aa1c9c0e88047029a166c08e8dcd1a3e37046db86750b9e35ca0d2c2c50162073c0fe80550e4e06940e880470b36373468f8dc51b6e1254021841529fe35542eb86cd280106960908d0701620f8ca9284dd082a33f2090c0b1027a0b1426b40b1839e02b402a872709961ce41018121034a02c46aa82b52a2a350c6a48d2f0082170c1fb8833107a20d441f87ad0f321a6469a823129fe167c148423198f60ed401941a583fa347c090c23102420ad40d28203294e323c6618e111c4605acac99203070d08c609082b5034a015439384cb294e330c7068e110462167ca7f8e231bfa564c28486988463529c0fe8db7034a330c0e780550e4e04846aa85c52a2a1ce433c86c91c3d0486101803f039e0154393873909a202b426581fd0dd6174c05886ab1b8237143db81210ce217441188415092a371a118c1cf00aa1c9c05684d10e7202c43db85d1034a07f465d8dc5040632140b594e11b35069610181cf00aa1c9c39c84d1015a07f42b8857308920fe40588231190a37143db816b034a510ca9e43f980aa1c9c2238d551f6a5454a538e231c0a180445482338fee531a118c0550e4e073c39c8203007e134405684cb03fa1bac2e9841501621aac6dc8dc11b8a1edc090867109ba17446e34203839e0154393873909a202b40fe9525016233aa0e7c0550e4e073c118823307f20bfc10143f98466529c6f742338466356a148c6790d92180a119c1cf0462355469785c3052201041fb88370fee156431f4231839e02b40fe80550e4e08cc1188d1e846708cc05681cf0dd615b42b88bcf1e3508ce0e780550e4e13446fa82ff1a0d073e0e78232878b017c1f241cf839e37bc0e794a71a510e1e01a8cb0839f07f402a872706020c0c68f8cdf025a0e1c0038caf039e591a1c3c3011a5e0c0c66f81fd1a3e02b41fc8833107e0e1c68883e500260f121fcc5cd03fa347c02a87272b3631ec023859b039e533c6574387860235241c383c50026081c34c8d3487cb0994a6543c586020c0c66f81fd1a3e0154393855d0b350e1e1628d431cae0c046f942c580aa1c9c25484cb099a0f8a118c55b016102b6056823083fb07f417582e905ce358402a845d0e4d0a4602a872704071344a9241fd858a07f428581fd05da04f416280550e4e080c6aa83cb09960ad46b28d430f7a0a4463d804f00661eb441e95511a5d0a4669a80550e4e1ce4a8a94ff1a5e167c2d580410b860fdc35588350d92229a101c2ed027a0b141e582031ac90a3651c8a3709ea28f2101c0550e4e34bc02084cb1a86356c2e483f7106620f443387ad1aee34d420a820718f6013401941fd858a07f41018cdf294e33e2101c0550e4e1344101828d1ac207442668d431a920e1c6578d2f0b9a00f41d18207052234d21d1c01327910e1e6ad85c700aa1c9c0e884cd1a86591c00f8d2f040e34d4b908d76852352546bb428d85de015439384d107c9080e02a872709a2080c1778e5f00aa1c9c26887570eca1bbc3b4856d0ae2199cada4203800e32bc6a4875700aa1c9c26887650dde1da42b68571089219b4ada41fd83fa151c69441fd852233ca0faca31066e28d20efc28d06fd02b60ef83a300aa1c9c1018d6105ee34a40e881f51a1613346a181fd066a1d5c2b88765015a1bcc26e86d1047e31ec0b88af8847f011c2cd4203878a077e0fa82b50ba6015439384cb066a080c2b88765070e0cbc0ef813d05f208fc6a48d431a161ce40b683f883bf015439381df08bb134466f41df8ae215cc19a876504060e1c19892a700aa1c9c26586910ada15bc179845d092613446838d0519fa13745ca8b9b1726077c2ae8b1a89270154249872688bb0cd43b28203070e0cbc0fa82b500aa1c9c22e84938e72134411f445d8ba60fc630f8678870f07d415a85d300aa1c9c26583350ae215cc148823f0e720e1c953861b08ba341c6828cdf19fa31d417084dd02e20fc4675445d83ea0ad414883870c3601543938335047e1ce42e984cb0ae20be41718d491a86342c68f84e307f313741f8c6790c3e2af21c3cce505f234420fac33500aa1c9c101876504820cc40fa83a309960e1c17c82e12a4a341c6828ceb0d060b6400f8cf9040e17440218cfd07621a621c3c3350eca080c120833103ea08fc02a872707461ce42658d491a86337c0b682e31a3e1a0c16c801f07e2174c10386791a6a1b241c343f183ea337c69780411a923554a8a86d528010e8e1d18d6105fa337a1d1c2f905f634320fac3350eca0a443ab86f3066a1d94101824106620cd40fa43878d325b742c6429180aa134439342319a4a529c6e940ad9cbe0bec6a4405580aa0e8c14880ad1aaa08c42e2803f0f4a374a118c3a300aa1d9410180ad070e0ad412083311aaa0a442e282312a2a549400384cf231a32f46e98ddb1b5e0f8469388f70cf620cc2fe8dd68747) (ReplayFast.packedGroup 6 0x1cf24e9cf49060a42ba4e7d6ab04c1273661d8ad29393010479049c5842a29323d4c1010f512706487832e937f07fc32282b6937b1504a7949b9921e0cca4aec95d068e2eea4aec95d159d25de4bb826a936f12e427649b5aa9a13149e749b3957213dc5c149b18e2e1c4c54749afa412135a4d6c4af24451026565840917ad26ae22384d2934f1de43b98c62934b2b545868b0b18762b7a4d1c5cd0ba247cc823491787021c4c48b49898ba6141c355497fa45e06ca4bbc5ed0a0925c6283850909ad080e101823092df0ab41354969943e14d42978b4a8de71d8c3aa86f2867f0cfc8f349238bd65aaa15ac3b904620ad449149658ece080427849618c7228124abc71307011fbe3ad89568a3327f4377437586ea14643f746db8a6a1b6a4aec33b158d255e31c890e92a72c140a08b4e8e33193423f966c82cb00740b2420582824bc20f9c2190e31044e0f982050225253e96191dc929b156c22a45978f16165a37ed49305b1066637e81989293243c11849458eb60dbc19748e7803a239a1aac3552bd925067fc8fd305e23c92484cff712123daa49dc77f09c524de29a950092570aac19949278796097a492c3230461078690481e087d70fac572491f923e30b2491c7130b75239e00988e6924334c436085ba8ed343dc1768f8282f705ec3b49629207d247e57584f71841247620585f891e32f844788c2a92370a7c0ac8a0092334c9c1c089178e2e16ea260ca070981244ea79854908a924462ad84d2921f1b0c35f85ba851b2a1c146490d89a2115232dc29f02b2196c32b847f0b4918ce319823092171aa42dd490985da4372483c44909b1241637186e90461240e582894b18c105960128164827704ec4ac490181f63b8a478c34115c905a6478817102d123e605180ee91ef07c49b848f5889e1154479c54329e523c673b816d1d6d05a60b48f7291df3ab4914910891db090403c8209138e1412475c77f0e79239e00f8a028e471c8c29e483184ca4a4a3d4c16b10621ea403e48e5809e55da461d10b060a3d9245fd59b0d9a229e393883485a70b4c2dd47a38f4644fa18ac9fd0629008636680212b35228e9e192a68233170c08c489d8b86556208bc227022d226618d9476912b0bf4804488d87960982440c12d005921de0c287012151204e40989b284fb09f4a46486f85f20bf47e8486b940e1e5a430c5b105ad149e0cd852688a3031422880ab05312166503852290a70be417e903e908f1d4c3b1866a9053067c10448279ad657cc65f481f8e4a1c8c8b9481785320dc414e4813860a4242406c0ff2b26218424147fd82c213b23f9c65f09291f2e43e84fc8f7f11fc0fe47b78c52478a3d3d1cb08811e9615d8b5e8f470c147b847978c661102101ca0704051e467e48f4f05da42323b7d2312602536a0ccc19900591db617f83011ea51cee118873b07720eb23b4c17b060a0bb488047658eca0be41708f5a8ecb3da417690d68ebf3eec17a8f208eaf0bb417c90d88e5706640ca802c8e4f1e6430246f180624792367c5870b0a07bca2446cbab0a486490a46898af629947934687940a1b7a342d285089d19be25a96828cdb0aac104466786d648c2303c463254d180e0338063041117f609c868d295117d62e0919e8bc7011c2a345e182c2052ca9d45df81da50ea1eac4fb0ef2578c8e983d48b3b029c10445978d761bc22c6c703071e1f2a2c0c211068639ea0c7c209031e151a2bcc4a325cd15ce35c86f68ae31b140b195a3087e00b406f8199041101a6034857102e205ac79245719d0605b47394069a6ae3a3a003c00700d115be00393a08553001c154456d800e181a04dc0070135158e0038a888ab3001cb514547800e19ba147c007051d006e003801a8a1b001c5a1443b800e10ea285c007295d0276003809c8a13001c3444507800e5a02282c00722f5138e00396ae895f001caa44495800e1a1a249c00728051176003940e8853001ca0b43f9800e27721fac00727450f8e00388e68797001c2fa43c5800e47521dac00724890c5600389ce858b001c8eb42b5800e4842148c007237d08c6003876e8413001c104420783061c0c8544203800e1a24ab341fd93fa1bca0e7c007036e19ba0d2c0070c6226e2092c00f000a02d2091c5ab0d0a0cccb5c93128243017c133931081630e5497440ada3ea0fba03bc7e70f3229d202cc5a30c4101561d2835c800f001c16280b109ad001e03b81cf03fa0154393813d03a20e8c02c8d1f1a6a08bc003405980ee073c02a872703a20e8c02c82070bc5016602c850700ee02c43ab856d0ae21d946aa86ef07ea4d1c78d4077858a04843c880590a0e048409182c500ee06940e780550e4e02b40e88124834b355418a8c8e815b048c2838699058a01640908077015a07f40d283a31b6e0f946b841a58246141c1628059024201dc092c0b11c520c1467c40778162135c021942b1066219c34c84dd039e02b40fe80550e4e04f40e883a3034a19d4257800d080254546aa8077190a0f94395407789ba010ca15883310ce19d4257800d080254546aa83fd024a12ac41c887d117620f43d686990ba2073c1c180ad03fa01dc0b7820307ca099463582310d921672118c4010bc2177c02a85630461080e20085e10bbe01542b18c69040608c627e869b0e021dd444e88812795080e02a87270ada)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30a66148041007a3b3a13ecceb07ee3bdc85f90710c5609f2675c83d106e1ed43fb80b51dfa47b477640e186a60d74b2d89a1010a106435d844f18d616942ea80e10666584c2cd40e180c20d741a986bb077617dc91c93fd01c21d0c00d928519961a3a673c43108fd145e20c95d12a46145c04d486f90de3c8417d8f5299cb0c0c7e84cdf85d60c047ed417982f20864b284cd3994a16ca4eec9dd06860d1c5c4492789c6249a605c27f07592fb65d28ac109ee2fb46298b471676302a4e9c9d31f79332e09787b0998f50e4661c12d1c8d15c62b8823d21a52eee3c586bb177532266448baa997f2b741994cbd95b60b6a65dc7bd1f8d32c631a8631120932be56d94ee994f199c26b47578eae3d3a64ecc1b0aba1ec264dcf3905da412264bd4651209323e60182348047204c0114c6f808631ba4b2c965124125261dd894899171d8c6214c89846a317240cc819280932168d082489903082415583a8984b010c61246858b52168434248d9812e236263fd6271c6d31f684f8ef32136425484e9097007a17241fb85db106620fc200849909b63c6a63dc6c30d8a53144874c77882a5c7a63ad70d011526de01e89b698df00ec01f8ed098d71d6c3a886ee98d353cc2294c5d96de2e94a0c8ac08d631ac40a896f298a347d41ff40598b560162627c7fb15f1312eb1989e118872d0460d8a032c652d162bc8ef8949f2d14527847b169d30de5918ba7175e2a145bf4235846a297a618cb97175a2e94b078ac0985f27b423a4c2d93c20ada614cef700723d2a612c03d1da903a6074879e854f1dec1534c23921e27e260dc01724fd300e24d815497e718a45034be197c20bfc1738f5e97c343a41768f74979f3d447e682ed211d2d2e433934287eb2d2c0dc83f4977f51144fc4bbb869a5c4a4b4c57512d106be27b81ae854f0d24153418b971e062a091c68d02452866a2a8a18861f1684187493f8b6224fa4f2cb8f13c927465c789d0943f1a2c50f4b93842649d2337c7150cdd207640e8010971f58940084b85810e020c044801100590f2e12083ca92a313ec4a844e18a6613823e6c20d1851147e01b851e87670ecc3e64b75807620025b4c49724ad07a60f493e296bf1b14ad14b5d871e46424f9c23d13e52d6e7a38fbb060a42820dfc1c9037e0aa25a5c7b102560fd204ccfc11f2602647e14b4385fe0c047b64b41802a4ab258ec0ef04110b4e0ca82d282ab19a424b801102aa1844a64962313a92c2657c85b11c6d22e656b87690b9646ac31f88b90fda201cae18ce71e852b5e79e82ed20b128062e48faf1401026604c8fa891cf3d2c7df82ed2111177e7938ffd200e0104a6a44f185da43820aac6690c32239c1ac815511aa19343c786692486239c2ef8121082a1864423849718de48941cc81ef1bf213c4045801d05260d6c78d8a2b12ba420c56b94a71f652b5e80990651b6641f21adcf1b246d05563598669082a239c30c835b15ae28ac24b801102aa011442388d98116007436f8f1a82ab239c14c81550f1a4e748e7866b0c9a113c05588d882ab19a430c835b15ae28ac78d8669082a211c24b84f109d607dc0f781ff040215bca1d8015089e055422a48e78cd2177c0908611108e125c00883bb11ce1e3c46a864d13aa5c4c584829705320f3c02282a9011607e40e7893f2b0d2c2e7a78fc9060a4342584c64d0776125c584937b053a07b44ce82cf291d2c261cc83cf1bf2029c2b748e78cd2177c30c835d11cd2c06a41844e91cf19a41dd81210c2218244238497065a0cc40fb81ef055215bc14c8adb1bf21a162d886848bbf19a420a84970ca6264c2ef88e70116011414e829904fe0a0c00a892d07592bee8608fbf060a3d2a57cc44f0882150c22a4af5a10a3d1c1768fba840b08341024af383064fc2575c343157d2ba61979645138d2b9e1dd8231121e08ecb48874c9383270411c832a95bb0a641498adb85320dac14e4ad39fda529c88849f9ac8a27e2565c3a124621282541c50909dd27365838add139a2c22478ca8311e10fae1f58343066e2b4a525c3a105250b4e3a682d306fd15e678d86df09de1036206959e894704d410444978196128c5258415092e15e4b8288f391e60a62563c09708312af65438b50954f2db45d48ba718762dea544c35107592a1e5a98b2f18762cd253fd2331ee6400417690e494fb2f645db8bd718762efa532c6a913a90b4e14382d306f903ae0758c028bd316c431a85e90461294ea3b826e949b058427740a7814e0a4a262c029098910a626a84291969128e25196a69497128c3344a3796722dd2515d115294e3fc2514c6190cd124864908230902704f44094a2793fa57b238cc64f0e3128863c0873e943f0dbc16b4a1b8c2216ea3d3c7a70b75285e1b7850a94271864a604a118e1a08c2505c75d0e7d25863ad89608ae30eec2b84a078b922806ab9863e879701e41e54665a1a64ff4a1042a5854a434a292c7510eba19920cdc19b0a4905960b28208936726cc5c249ff97362b1427b8ba8913b046444e89fb80863b624dbc0411d9905760ae89b693eb16ec48ec6c1123927be7e28f4d05f24262082c1051f7d278e1dc820893bf0a4421484d68c5b010c9d644599e6a5b8c82343c1881a00b204cc62d013211641e08de293bb2ae41a28ac293b72b141a38bae8bd317a436349d78f02) (ReplayFast.packedGroup 6 0x13418586bb0752561c19a80b90dd2133ca77943f19d502e6af68453084201fc3d8943d0342011c008806f0b4a31ac26986ef1406157c34684c924621dc4281843508ba16ec0e285bd281a09d405c81a30ffe08a41f790b9217642fc392891f021629a2114c833107246844458307049208a42f290c4860f415482887250a7908a62ee8248817342b485190ab1dea429482680b907e6176c3ff8c851065068e0d190bd218a414c62883ee8347068c1f790b1217642fc4648725084621120d1c833107220fc44588c9218e1c8c86140b9a15e428c8558ef5214a0c1c4cc405780a6006c2098417183602e437a8499090a068cb6f8af501f20a6414e838300ae151425a84cb18d1068e37a93e305320a74657838315ea03e402bc6c908f21a9c34f81a300ae175c942408d811a3c820d1c4530a5a26cc9758aea81f31d5c7e440b98036104c029835327c60eec60d829919e632bc658801b082e014c364801108fe175c02bc3f511cd014e00d8413082e11e4037835d13ba367c6ce90951de6425c84f8c7d07e600f4005804d00a6015c41e808b0f6a011c7a380b9016a083c0d187dc81bb3d2c17c9094810b3ef4a5390a280370214601844f003608a45a08439044e025c06e80f915f216842d8863713a103e630d8af9086a1fec3c58cea81bb10c41e3408581ba006e22785af003603e44ee860b1806021422a83351302113c479847f0df5021622a8229089e300c04288f2803703e4114801b012e2774364851b201e40c476f901d0ae3170ca35803d28e1146ea539153228a3c4c2e2851a81f3006c569835d0ae2596c2278353077610e437286ed06be08a4601898101f2025ca0284330fe515c621c8c0304522604435844e8a37176c70f4439958e08a600d813e82470d1c56040e385320a741d0948281c3529c7b3408d85c63ee200dc08d012e006c22780e301c250145a08226822f182c3df408d8036038c070808d082a50145a08227089d0236071801b089e1064235811716820234ad68122811b106400d808d01c710e400d80dd822e0374227923d044d006e28d965b0c66038c114801b089e300c97f8571012e2604b8f84190eaa18bc32c897b0c261efa4bdc9dd103356d451545718a3618cc071965b25fe08a4078801b089e206437d843112f6182c2b8497b8832101c23f823b12f63be240cc51b0c66038cb2d92ff0452006c60189dd2b6a426a37dc6f50de631da319c44f11e611522d7c637053115c623f897b246d1506a5388e68a37006c6018439010a150420a94050242115c28d89dd0c16306c008844f0862115464e847f0de659346794541980610e40428c1b0036113c20c8061080e101404580470a82266c4ee8b5b195e2bd22a0c0110a82339c37a454193ba3c6c84d451ba12a3eec84b904b18a2357228bc60b08fd10e660193930469089e14c86370aa5037e3c28a10810b025ca0296328037113c00d80df010a1e2c113811701ba0edc21c44c78732520a261d6630a0d10e6b2d9553278a020421c86eb0dca182c1af8b6908820ed42a1851b09a510e620c931706be2be21facc25294e50047e6435f8c5e18ca06fc01b010a2d041a6844f01be048e40c84310aa5021600d808502460edcb2d9553044e4f1408b80dd1806313c5634123810a025c00d8c0316820d7c3fd8123078f50142a941d7874a075a1afcac70109037e00d844f191e162c4de8298810b006c1db8c03010a10543fd80df2aa6596c1138117278a037457c435b8a864fda06fcc0300360d649f18059089e306c09180df085e09f665a8e370ab64b12091cb411806313a070c0e3022d037e60d83b7008e1ec4045822300b60fd423a8755255502161ac801b010a1064046d243080a0d6a042d243180608d491e8227022e037420c80850102596c078844f27fa15c4a5185af0be650e401682cd29062d1200dc35d06a61aec2278c0300361054309808d2cb6020404289a1098d023600d841506a64f8c1ae86eb089e300c0088b41011a1504a028431151e306c5a08011024633ca00dcac70035023604b8b412c6650142a0401b9612596c1ae801b089e0d4c21889a1197e006c584835d06a6596c4d080850102113c219802d19860384011401b86ba2c24ac883532cb62684042808101e20cd435d83bb089e023434886e901be009406e8437087202ac00d8ef90f6209f44d995ed08fe32d44ff8419013614b41c986fb078d09f603f840b1429037eb2d89a1010a0204016844f19d6037c1dd851708a9037e26190fe811b0d4c1ae8b092cb6268404280810776113c2d28cc7005a037c055801b25ee1ec40468419254e528c63f9438811b02ac21c808d01e201fc87f840b16be0a949dd835f185216f413e4cc786a60d74584965b2b9210649538cc729452c26227835d06a6300c5a08541086200445848cbf8832101c23f4b098b4a593420c8c1b00c2022c0238cf28a8308d43c485850a8233aa3f9c121197d131e3f980f9810a0204b2d860b0dd61bb435d80f9087202ac54784c70242091497b486b86a610549f1835d0dd61bb45a08c1b2c6650146758435151e33c458447f3ae3e5014aa589ed024200b4168c2d10665131e1dd955f0fe60cca07cc60b0c261aec0168ceb10d610d454784c701f1048e0238c9d138e048c2694cf398fe008a678d58b0f6133ae3cb952f09c5)) (q (ReplayFast.packedGroup 6 0x2462029c01b008a022c029819d0f164f341d1801b008a022c0ce80530f16018402e807f183606ec932922503da106422484450a5232d20ddc01b008a022c0ce80530f164f340308419088a112423c8c032d8a0dec5dd83bf076e017403f805b18362d0403781bb2dbe1a4419a80110d9232d435286a70d3e4c046168459038e30c42de81dd08ea28047944475a94e22e222cccb10525071e5e78fb511ce0fbc41a879928d6529c7e041bb8af6006a0cec01b008a022c02981c7037606740f1c1e30745067602981c72032006c0228c031886034c045806100ba06ec03f805b1836106424c8449045a082437a8cb50d4a067451b83ad0109071e00d80450116034c1d1801b0ae6111422480d30932014c1bd822d00360114045806100ba01fc02d8c1b168202bc67a820906a61aec199876f038d0dde7e08f9319763ee20e3c1c7052e0ddca77819f18d6148a0e3c36d2a6e263c1d641bd838e06f4104437b8036011402f837a84171d8c3f740538036032c02941238b3e4ac2029c05306b201bc10583df1806048c2428c888247116400d80450116082c02983592cfe0e8c60183df00b6017c030806f02460f643aa84751911048e14a8bab03ba048c79d8f411e4a36cc7b5445980a6300c1ac95a90441082e00d80450022014c1ac89dd04161164601849918861d8c46c8f0888b3006c022808b00be016c60d81552c660ac413f829505aa2dbc5c3889f16f9082e4ee805306b20882029c01b0196082c04b801b008a022c02985af01a60e8c22c8449088a4f8c28d876f09a9146e00d804501160e8c60d95870ea60f740f6851a8b671d4c1ec45af8416014c04b806f074e300c5d5812308b211e424c93e31e3630c222ccac70415014e1ae80528417006c06583bb003601140088b411836022c4e3805f08b2082c19589f90ea61d8c1ec83990a1515ee48385738036011463a455f953a318c23d8c448a3701849f18cb509aa14a43b7875b2b0d082e105801b008a022c06983a31806021428d81dd1e41146e17f8bfc89473394790420b88b2006c022808b00b601840088b41138e306c14a83a50172140cb86844509324f8c78d90731f92432410590b8893b529c576445986ba10ee4ee8220878b0f0c2bd87490bbd04c609884a283c701140db81c30add014e00d80450116017c02e8b4106622efc645401b8036127402981e318361ec4178c3a5053906ee3b387590ded014e0dd8c0300a626040f180470036306c20b963318861ec43b187550cb6483446c835d13ba3c2212bc257157d09e655a83371571095e1e38aa0844f32c423f41d9874a07620f1c01b093a078c00d841718362d0460182f10dea499480c869f0d4a095c1ef95ad0f160b642b9922507b20f140f88223056e089c0ee839908a614b45f68f8b1efe3cc43168f3e84af0bc400d841703c61bd4352901916820044029809708f2300c037963315820a7414c827f05060eb423f943d04ae10ec2888f0904f22e9447e8b968877151403f84cb0bc10bc60f1801b082e11e460182f107be10ec78d8f0918da59fc14e8299073209d40918c3688770f7c00d8053012e11e4601806f27c631b4b3f829d05320e6413a8c5d186d0f1e55b95b915890bc617881e30036105c0088053180658cc56089dd17560a7414c8f0904fe0a0c27d83c7012e4f8c21d8499154d10ee354873113d21cd44b242f183c6006c60d8053012e10ec1ef82f11e3631fc0bd42f189b256c49f182d908860f0ca5389bb08b25464178443b8036135c0f18417180627745d5829d0532199c78483c31f1e535c9d543c789323c6a0f1cc1b0b5e006c28d84171806014c04b85b32b5a51945a08011078e4f74352869f0dd21b8c14c829d19620f3c1cc847f0aa610ec32d871b0abe078c33645bd8b7a15a42f28c6317ea254c54a8b4f18222c140a8839701e5179627b8b0d0e5a2ab22decc53168e1cb462645b3802258cc1a9865b192e095c23f86350531095e12b855e878f1ba4371801b28ca2d040298097090a0f1a004c5c5001116be00d851b082e1694a328c1b0b5e1e2cb2a89711c6d16be28d84d90036105c63585a500a6300cb1983531276157429ec29918160a7228dc01b00a60d641ae8c03012e4f8c9958f1b066a11e40378c3108730e9c14e42f19e5a40a41788fd880a7006c029849d168110d682790890f7a42da211c83310ce015a124c72f0e1a1e5c22941bb893a006a029c01b093a014a07cd6df0d0604d409889e305ad014e0088c1b00a60edc07c804725221ec4045822300ba016c1fc845d037206ec3d783dd0ea61e2c1ac833329de042e91884d281f3014c00d84170216306c12496df01f21e2c7da8c2911ce2f3c1fb88350f321e44211926515ea0f1464f8c9b1f25108e00d80531836042c12496df0f2230a420b8fb511ce0fdc41a87991066219c5e780f90f161b241db841300221b8c211845306be0fd423f44238996015c2d98c9b24fa0fd62eb926c878f1514a0a84cb08a60d7c22040f986b203e457a8bcf0daa58ba183c33916e1092608584d70453482401141a390de2d6a085d2370036014c995841708264f8cad68f1a81730edc1e783991051015e7e08fc71aee3ee2029c01b0826105c60d847900a6015c02392910116121464e845301720d4c80c86f50abe1a9c34f9285053102e6229805b00ba) (q (ReplayFast.packedGroup 6 0x23f4101886e952b274425f8a8d92b20ac2545c2ad0f3d1ebe3d7838b18292a0e75f94a71d211b1e3638c6494db2ebc5d385351645294e1a58a52947f3f7c80282eb208928f683894a71f5128e654b8a33953229b461d8a76946328c451e8a33187628fa51bd0cb1e3e03ec76344f589ea13ec5644a2da43a0ada211d4a70845284674e94a71cfd1e2627c92a28a331e2428c4a05818a03440164a039e62529c7bf4a01806e0104739451f8016147a18ac23b049e0ab418a40cd84de0d3ca3b40c18182033401649ff81f63ba24fcd4a7020927bea5390b0845708ac7e849e38c060c8458e49df9daa529c77b49bda92e21aa4d9c35d1343092c13749158db226e41ab413b856207e40ff813a85a32454168498fa3fa0982234c41f08d210724bdc26f06b925962fb841c9277579c13749238cb60aca48fc2b313a20ac43b1875d12b204b45454919a8ee1072489cfcb294e42ea168c9d1056207fc168895881d72ccc59c80ea9217463490484d49147228c8ca468d8d1a134a47ecf7d294e3cba479c9a70eea319a46cc7ef294e21d2461c1e309dd1e8e3d190e291730bfc1808f84913f52c483348759ff64384177913290df44a4a538ffe90d7271c19945cf9016173c2e2916890b721d42734829a006529c89647ffa3be54fa3f9c7530fe31d6c3b189208fdf0b9c18087dda94e43e23e5ce9705d63a023d7cb53071a2cd23d2c4d7241202fa3d1ccdf21f91e5e3cb87a305d6216a3d1d10105ce40fa3cbd14321ca0bbc80041e38eb61d8c3b3892083bb07740f1903506063cba320d57d0c811676051859c8a1704b4285479196da0ce455f47878c5213923b7cebd01f63c5a3abc30122391d268d584e486774b4c30e833a8e5f529c7fb472d94c20d1c51747258e5a1c94572472d868e0d0c6154725868a2c1a391c0d32c251bee1078a388ddf08741098a2c8d8f14cc62c46738a6a19ca34ec6a112151a563e782788af315e451746898f4a2e0a19dc6b3067519b649185bb140a2a0a074c65301d1197e7eb82e5203518ce31982fb05ca3a02319ceab05c23a5a317d0d51fce0bbc88e462d92ae0a541be45e5850e16ea232c46501dd0cee30c833a8af32ae415d8ab28677126c19d8a2b13ba1e3c42389930a222774b89830688eb2e2415d8b62867711d419d452381a2012a19dc49b1e365c8c423849715a6148c78d801115a60cec27d8a5d1cda034406281610af117868fc91828bbf3f94a53910688e311c486b45bd890a113a2d7c7df08350d7e24d8846855345fc154835f215d15ee7cb8fe90d323fba2a8ce6d0aa24262198c90f066115ce2ee94808adf02843cb452989ae13642a194da8a4728bc55f847b1575146e118809b0d8d14562e98620858b18c431a82c48a234ff420d450790721b343e544758c2218244ee878f092e004478d83070fe21b148ee91e70ca60ad4918433b94c22e9c23d972317210c1e1838ac306762ad2183c347060d09e6288827888e3447c1778fec88b31214b2643c58a662a321d4c78709c50dee1728fb886db230c7f2435f85f63ef218ec13105b50aa68bf909284fb1d8c9f9420385fe0ba47ed41558dd2141c0aa41e386022bc20eec7a31ffd0726141890e838f5afc80941c19e060bbc78e41bfa2d60bbc87b41a5a2ae0bbc877419da2ca0bbc87941558e3624120a1c31d06da0822087c10f06020b9c87c410fa0360bac7eb410da3ba01fa05fc7490d1102665f090048103244c227407f8cba5b9a02ec4070879014e0e581c10411006e00d80cb00a6006c02286950115014e029801b015e33d2029c01b00a6032c00840538036014c02e810f021a0a44040405d80a6006c02281e30115014e00d80cb00fe006c029841702aa10540228c1b0116017402f805b013202fc37386eb07525b7c0a19243279a067434f85d3185e08d20cec76503ba3cba0a1cc1b00360114045805f00ba014c37583a92dbe016c2e9841702aa58cc6258ac10562071c34e8511052a0c2406981428133006c022808b00be017460d805300fe105c20a80bf0c161bac1d496df13de1b84373847f034a0d7c2a08098817f006c0228c1b00a601fc2e980bf082e055420a87fb00b21a1c0ce86ab268a034c116827d03771c343e9419d80a6006c20b815500b2011460d85d30ade1aac2ad827d25aa135203fc01b008a0674087808b0552006c0ce810f1836014c20a81bb0c16184c20b81ef00fe13640e4899b1c6e31fc223822d0b621e2c3df83cf0789067600d80cb00360674022856f039e014c20a81bb00360114045805d00fe017c2b78c1b033a182c30980bf082e055426c84d7037e145426494db033e111c2d886b508e2008c0e396330cbe1e2c10141c78036011413f92b68377006c02281bb021e022c0e382a983860e8a0e3c01b0376043c60d81f100a6105c0aa8059082a01bc26c844708e238dc0a293e3191106ee00d80bf008a06740dd8291039e0fe20ddc01b033a014c20b815500b202fc20a80450376277c26c84d7010206fc2b785151c6e067c36f87530ec64ec462140bf817e2d020ddc01b008a071c087808b03c6006c0878c1b0376014a114d2fb1475071e00d8045033a277c040856f039e006c029819d13be06ee20b815500b210540dd84d6810302044ec41bb9c6e4f8c114419d83f20434154405380a6032c00d4195832a) (ReplayFast.packedGroup 6 0x2fe65fc8e831fea3f9c6248f9697f3208ca538eaf1cd24172274c4e904612ece0958bb2967b3acc1778ea292435a34acb420191860804490403b8076334a4a3d4ef05ed1b6e36d8b3c91c71e2c1a689468fe74e2c47144eb8fe613aa5f6c2ff22712d6e652952a943b0a543a140778b8a01dcae147dd8fba3f8a4e9c5bf16b61654712476d8f1e0d72251c9d30eda128a474c453090a53ca0d6d40b27fa06b22b0c70b267d15369ba8b8488ef2784b5d429b853623a21d5c4770fe90a6e1d580d30536158450e84cf0a9a2fb4a798bf1890a11525f6c0d315dd284eac284fb2c850f0636f8bbb0781275eaf589d6917322e450945e18b961782444c88907ed2f86136801a8fa300ec6c595548c231f4490a443d89121944202841908de56c4308860908792f3e8308f9905de415a33ad3ab0daa1b4482244b1a7722a6a001c675001e000c25883f68217125c085411f89f60864357811e9797085c27c86af069233725d4d31f003604520bbd5e91749044627d8219022205da2d7c5af083d2e8e9fe931108392e76024804725711a5634a89dc8de71bccb1f49b798de26da597c29926ea0a141d64a0b8eaa282a50ac61314290fa65978b1f17522e5425a83e8965f2cbc29a8531173612d45d14b2f96362c9425a8672963b2a145314b07893658ca57ec2690035288e131801a8b1314fc25a8a230b121d6cafa405b80b603ba2f8c3230be124969eb865d124902f63a980bc911b08c4191888c9467082c1994a1395fa3fea4d4ce9302d63cca123c5dd048d2406a5389009347172c8fc959292ef434ca1c840e91f7182c64983b491d71cdc56440e381c6114a436c70f11d521864bb827285930b24882904705da3e423f1c9a324811f2e11c806b005917c62f882308ecb1f2c17383011d551cf635295f889e313c47fd455790da4d0a150cfb11f3e0a847e244378a8610dc229451d8eca23ea04ccbe12826026209bc7530eb64e04268873c815304dc054851d0aad1beea1f89a88d372fe4597853317e114462e085108c9f3a2475382ef1d89193656d886115b91446366869a87d314cc29a8b9c87372c74aff8abe83d3083437d410b8fc614445198cc303d20fa4085878f19da285c83c88cb0f620e6c1ac831f046219343298adc87371874327410b83a20e6c08547e3893623743f142b5850e0a5a0f4ca330a22126c46e801114262d143f188dd132604843c78ced0c2218241ac831f056a19340f4801b160e106a15ac2b50a152c1e3c792ab160e19aa519c49b11ba1f8c288849b11ba2d14509899302421e3c46e801b0cd60d640af841a8c9f1e3c1a588c5079e4abcb4b864f1465144624d88dd17950486090851097972f2c3f1c7e306b92f2e24d80110f1e135c46a86691426473c326864f0c3a18442dd93bb096e0d6400d841b254e057a292c9f70a490fa630c83e88db71b6c61343e9a88a0fa25dfca07225916b62d68fbf0b8a42f25ddc025097229320f0d3e303c121d612593d6821f043c43a4a81a83e2a0223ec45708f92ece0dc814c82bf1d8c869833302be46da5c1c2e12111239e9cd8aa4811b088447394a701192dc688e82ef21a92da67658ea905de3a3a5a1c5650ad215ac61a4b098dd64aca1e5c3cb04c10b4e01282d305250596043826a814f1dbc85c40a38526029c0518164960f0e8c8db4a37946e2d0c58349fd855623e208bc9fd022e1bda3abc2e1220d07ee1798756839f07ec0e741f3868e07ca0ecc0d303b118b6389862c942f1d4450b419580520652360c6c116112d8e1cd937891e715d447940df876e037a187cb8f061d220604496e0847b08f444049818022125c4c049b58b4626d231dc3510c7525863b189608bd318c42f448778a6621da476c23911d9073e0f681ce89c308442704a178eba285a5adc03702312d6617d910693eb12dc4fa4b4d970a106a363c6c716a22d642978b4c96a70bdc2cd917c87b30f641eb8755288d2d1e0a5814900591b1e36385350a62317a5a1c10101fe39c2274c4e904112d06132889584c6107a377c2190ddd0db61758fb886073fe4a53911c85ef0c0c5a082f7112a3c9a17bc2f705ea3cda181c36d16863fe41818f2483c71d4c0f14b458832107c030928e88ef104423b4b4185f20bcc17d8f769673107420f848d081d2cd69ff8ec8966704c416a4b1dabfe1bba584c40b09d512a6156931081ef12a407b419983320c42583ce9f01fa3bea545c24d15151e7e126879e92af04bc3fe48f78b0a23dc2c3480b93a20ac40fc89568b9f173c405901b0b82405a567c12902922b3a4f7c9ef1f812bf67b7830522651e26764878929cd06960d2900e951b021c5c2828185022a32578d3e50b362bb611189c285af0e6416b4aeba17a529c7e64ae59f020bb487a47f18ea61fc42f98882959f0d5c2cd96b88113022400d4ac987a21e4a52aca5514ae30ec5314abba4c22a7255cc9d1264e2a3254bc1011cd128c6a5381c092033b0c1778ea483b315740ec44f5920228c454b440988122f2c27a8ace937b0b3c4de4a95952a04ea55ac14b07592ace94a8ec909f6539a54fcafd09b129ee8ad94a7207129ce5d9809294a3024ca538d188c4b18945914a459d8603ec78e4a33876e0d2c282826e9463294454f95b914f524065188a33183229141448a7291fb1dbca5389011d1d21be23d8c068407)))) (q (q (ReplayFast.packedGroup 6 0x141e57985c71332141c6af42b995e6171c4cc8d5f0572141e6608e211c2621742228e02857314dc57985c7057239846a680431096310a15cc2b91a8e357c02188891cb50ae62e38d5f0572328c6ac80430a0e105c73242b99abe173415c45379abe1734579899919b2335415cc2b90a6d30c661a80370b8e357c618884b1112310e2228e42911317344444c359abe566c41e87ed29163562618cd5f0b9a266466c8cd51113222429b4c2f806e01046394ab98ad615a42b284ff10f221f441f88391571212e42596d695e7171c4cc8d5f0892110c66c8cc119925b5c42891bb0f4220cc8f08ca92e165c422e3c98715e6357c4b385c7133225ac4b6804307ee20cc8dd96d7088e258a579cd5f12ce25e44c38537111620e46ae896c9333357c5798967185e25e438f8999130d30be5798d5f12ce25b4617895f060a13344c54c2f930e00f4b7d4b33896a2d0a201c56b0ad2100a584c4111c352bce2b585670aca1264242973518712ae622d83fc8a0f15a42b285069333159c2b29503133129ce8fa94628a0f141caa7480d8ad615a4b5b46dd84f2090c4ee455196121cd436e451f94a204542a88221185a285c515851f294e446c88885cb101a51f427d8a9a8a3f3f9c7fb85c90a3e5a82528c411146b08846168a1701f628d47f38fe92ad23fda51ad4a72236443450cc5cb184d285e75794a71d0528365069264836314d40d849e78d2e050460d49ad87162bca4a0d3810bf21cfa0c0c9410302306c17687dc83030bbc0c049898636287a49dc93b04e51c3e38787d28cc305041dc44898ca210bc24493bc80f301e433044e980f213a22cec0790b3913ae03c84ea828701e40a1492580f224922f8c0790be1223603c888c90c301e443048fb80f223ea113c079044d25fe03c8b32814701e405147f180f21fc2285c0790a1519b603c866c8a3701e428d415580f2055218ec07906390b1603c82c4826301e4098405380f2014a4b8c079196106f603c81bc898701e4261492780f2249a214c079085117a603c85e8920b01e44b848e780f22622407c0791209180e03c8602831f01e40c745e380f2178a003c079000d15b603c856c813701e404d456380f2158a2acc0790ab1151e03c8546851f01e4147450d80f2143204ec0790139142603c85088a0b01e428247f380f23782257c079095d125603c8494892701e424943f980f20fe21dac07907690a4603c8290846301e4118420980f208223e8c089258d1efe04492908f3f4b3425a951e87c701e424b801123f60f8c34e42ad80f20ab42b6476b85c20be47ac476785f6306a3b0c0790b3a0a4a36ec079135a1cc45844281802a0a020d8c891245a223c40d86dd0361185637b86150f7d0a0601282808eb31e7c50c40b18a6a02c239dc6b9259905d60a08535072e05d45c980ff12fd1c4e1a58c6c8e0f054c3be84f72c751b766b7935883f307e407546598cb211fa33ac27f290917fe61d8b548bcf51dc8ee92a6877b279c9b9959287730ee47b7427ba366468413d42d38e9a16ec149871305a50eee19d96328773529c79342f5a8da527427c94ac85bf0bcc16f82f51e450ede13f8ab886f3012422a41f984fe0de40fc87f2867f19d4aee8ff0861b09fc14385e684e30cfc3e541138e0e499a049ca35101e239a03cca5114e6044c18683bd07720a64a4180790bba024c2e183bb076e09c41ab86c90bfe22bc45487ed0fee522c39d42718126529c6ab4113861a17ec03c824117c20c342fd807904820ef41db82710676044cb19430d861a29cc14e430d861a1b7239dd1ef1a6d1b761de83b919ea02bc14c9483012600f4a5386dd1aad0c3650b8a5114e60c3429683b9077a582a186c30d14e633b439d8cb719560bbc66d473b812600f41868a7307720ef41db87e30e7607441d682990e3a520ca538d5723d634da39dc76107721dac3ac8767077a0edc39d8d4b03421f4414c94831c810c36676809307760edca538d1b061a1bac1ab430d80f20eec1db8d23061a09e403c824107760ef41db826b011218748ce4a178126529c6a8466383c62932294c1e10a5119863318661131121be4378c10898313042dd48e991d211524fec8f30afd1cfe4e5873e8e0f2f8c8ee82d88a9716c42a541898e0e062204ac5cb0129000e2e6800288ef08ec23b45b9806e398a21ec81d087913062dc84c0839f07e40e74213869e006a0f4c21303d1018e03189fc922b1d8450b47178cf224520ccc7170331278e1dd89e281730e9405c49bd8e9a26f2529ca5304e5228e11c88a2862b0ef418a40cd819a09ca4dac3bd1901152e2dc89b4898316ac26041d78a96034c0eb4c2d9db2529c78249318d4a59020bac17501f624c252aca5514c113ce30b84f2946b08341078211146926ce4d98356985708eca1f9483033530a6465823c97db1a9c30986f494973e1c5f6902c93470a7452582988f6f002ca554095812a564c3db86290fa214cc4d14c2780a247224f3c5c52382279a60dcf37294e3e1260ac2e10fb9302e07e91c889831af426041d583f207c40ea496992d2315a1e2c535078906be3ba81ae97774a9c19649cfa8ee273a32bcbbb0eb61d8c31c81e28b670d2c2d98ae88ac3195c2b049d3806e274a601c0c5047929ce0578a7285475224149418983120a8a063c86b0666031cab84bfd855e0a62496c0d31259) (ReplayFast.packedGroup 6 0x32f2232c2f90ecd118e8ee866723cd116e91b845b1dc63a3c809903d203e03ecab4445ba94e3af48af876f1432451a226c27f052d10b64f6805a884f05041c883b8884b461c4bd440b8c6208c2193c025059a0a4a18fc31f064e09aa201c8e905310ff61d094f115950feea538fce87970a7c0ac89e0876709b4139805f0795001600287cc876300141d940f3800a03ca18dc0050fb507ae00281ea857300143a741a98e6a1cc411840a5814a27247df40a5808600fc7a5408b8c3a09ba044c23d15d1003e007860304dd003e49d918f04120294232400da24a3fcc17790da800b003400294a71a8d00367078005801a0014007841112d9003e006808b1aa50036002808b01120034650841113050036006800f02d60ff2045c089001a003c0d4816b29ae31e2044c089011625b20d4c00d001e01042b4856510f6421a044c089001e022ca6b897c8117104c0024089882a001600280891922256c0078d33082e535c7194089800a003400780410ad215940b584ff10fa20e41fb85c91c69003e0028dfb130e104c64683b1001a05ac2b485652da62142006c00d19ee003415c84cf001e261c70583b110a21e8422684871b69003e0d48449130d003615c800d099e262c24c800519f6221c0068b33090a262a006c005001a262c67d8413001a001467d898b001e1044684400f801a31cc6178d030116003c0b88cee801f0ae42b385692aa220cc8d08867095a113408e8ce92dbe0c2c18d840a801b00141fd85d1080602246ae883310ce003c0788425084e159c2b484ad001a4722212c2b9000a06a42b3856912be256c256844d09a204744b9930d2c8e1ffc443400f87f63574419886723760ae404485d303520124002856b0ace15a4008842512be256c25684ab089a17ac007811d0b3219c44b981cf20f210b42dd94f12cf6258a212c08907f600142b485651aba20cc41c91bb10ce21f444584fd0d921094213c4111c5d10962b585670ad212b4255800f023a1664338842d03520ae42b3856509a2591c96281a10e3a14ec621408987f6022415c8e5312fa13446ae883310ce11342438dc8880702240028403084a38cc209897c884b100c0028425082a256a212c417080702240028ca11306104464843fd8ad2159443d8d5c811715a42b2808b09fd0fee4b68089000a354c2088d328117159c2b4887910fa219c41c8d3b09550226002808929ae34cc209896c81130ae42b385690112260c64c8c791aba20cc43384ad089a04740458c828113170c01b83f71066219c04482b90ace15a44b68d41095a113408e8d1d011753c423196de8113170c01b83f7107a1fb4a6c40058112001433d883f1066022c1fd897d2aa2260a1fdc089000a0fec33d40058112001415c83fd0806394c2678d0888070ff400282b90806257c267898a8807518c1fdc08b035211141fd43fd811602241fe85c71cb10ff604580890b8e354c04585c7011217446ae8ab9106605b441f8de50806288c6c2408b8f7e0226044808b07622134420845a811706a4044844501160fee41f883307f6210c427856b0ace37b42c8842487f753f4722408b83520224222856b0ace15a440683fd07f6002c000858f07ee20cc8dd8427082e3252044c1a90ad615a44c389670b92141c022808907de20cc41f840307fa25d402682670115141e4c389830b92558c40643b1835211142838e20800b0ec44348841000a116e4c394631092386a1d8c0051c4e11341d88cf688174fe467143b18572261c29c8db4800b15ac2b38569081612b425580050761102e2b5856910d21e84420883907f60ff42c7845a876300342c983b107f906a64b585670aca15ac205854308a610bc0d48b3309a906a60d4848b0571102e29b8c38835306a424281a9108a0ae42678889093247742b585670aca2f9c61c89eb287e19bc602885d09d615942b581a9108a0ae426788890932159c61c943f180a19bc4f591dd17ce102c23f869d109516262c487530f3d2226444896b893206a2444c5670ad215945a1842f188d217615c856b0aca1a9c354884b987e30ec6204845888606a229cd18d08c653c229bc4850351118e15c856b0ace15a42b284d108c5121e15c94f1231a15ac2b385690aca118e267943f23ba311c2438c3283530ae40d4890d131506a615c884512be132c29b8463007a159c2b28979035214e444594ec908b14dc2318e270f4220e41f989668f3f1d443cf4463930e14dc42284630826323458494d91a59118e3f291bb2d9e380c231856b0aca126424d8c3c908b37ec4c388450f7d21264068848908b2114424c417191921160188051101a21243d6949b1b4d1efe70d9463107e22942ed942f1c4119eea31880d194114de66087bf198a19ec4258ccd0a6e32a44b582b90ad6159c2b48cad1aba20cc8dd8867268612ac2568cb90b32003ca78890b085a50fc8ee8cc908c630ca3dfc7bf107e20cc42287a10a6e32a415c85670ad2133c66684ab095a164c00283f68f7f14dc6548403101a518c6598c7119ae099c3df467b8a6e32a426882b8889b19ec093844c909714dc65484cf057114de4b585690aca334466080410a6e335c2e183f70b8e20e4662887d09fe05ac2098c708a6f33444b58417082231c429b8cc48b8f29cc95a45378ad215940b58e191019141eb6b8e0285732bcc2838c310571)) (q (ReplayFast.packedGroup 6 0x2c3a183c4fb0dae1a5c571428b835e012413080150aa60d5a130c09b0c3e012414c804701360984066841c84c3026c023826f035e012413f82ab048a062c14e85d5062a2a22122c019002a004c5a341af8136011c024801304d609cc2f68261035e091408a81db15a22942122c1af008e026c1398049023656bc04d804704e6012408d81af048a10e456842458136011c1398617002609ac2f6826100920a6415589e504fe091408d829d035e005c16a80470092096447384cf060e2ad41e984d1029619c40238049005e005c00a801308aa1044ad8850d0516140c0cf4307a94e0b8475280fb1e050a2e14580fb04be3a3c7468e871d12493426e96ee85173b9c7718e6b1dba0a2c76d42598e9e18cc07d84ad04730b9476b41af8136011c11c409b808e012400c8017027a026c12c967f07be31b414e829907060e6413a82d5060e1e2cb25922503de0f9412b84ab09c629040d780e9099e43fa271c27509c60544285850514ba03cc5bd450b970203cc531450584ea2a14adf8a5701f6285a271cb6d16e62a145b344ab84ae1e4419c8b7316ce2a1458943e588f22fb43428116860f31b41ef967f060e0f9423c8e6d244229521f2c307154e095c61b862509f630644998b7284b3012414e809b05e20d6412c829907a20e6421c8b9d008e0064009920b083e107423c83e52caa230444143e584ea0e0c19a813d09a2089c71f85ef123a095c5b581af02ea295c58e8a5c82eb03cc5c08b7716f613dc0ba41af963e2c6c0d78b2484f3054407942598136012414e83990532005412c85132d760ed41ac425980265a5400b809b00920a741cc82d5053209d41e7838308720bc45ce8335008e00bc00c8015027a0a0c9eb83590dd625543f19433073608d412b8af90822182c547861308b656c42cc8b6b01e205cc3e2881b26b503c6078853f1f3a0fdca55883301f612ac4338edd1aee3b5a078d4a71462452407d8c2681370d4c1f280470092004c04d963304b203c408a827914a22fe204dc0470092026c13c8a348137012414c828304fe0a7400c919509c62ad439a873101361a72271c01700920a6413f82d504f21f8c0248047016e03a431794a71b5912fe0248047142e10b607d8c2c87e7012414c827f156a0a721f2c04706a60cea18ac28306290f5e3ad89450a160cba1b7c78b10ae2154271836f0a150f2e3048a1a87531d3c238437f8b8639bc8d28e868613169432a8658807326dc6378edb00723ca2165c719075109c6a0582710dbd0ab62ad938084bf3a54a538ec08473187c139422980f22312015c7030fae00aa0f5c1831e19077e4b49140834f1c9c45941898312566a0cbc3b906120be41718fd4831b065c3ec406b80d60f920c4c83d0f5a16e209ac0cb1751049600889e1085903e607c8fe70c363a0c7dd80e11fe2049420887a915a504960348fe71d0603842c48fe92882527207cc01f2d2a529c30f80f90ba617b413080e104720bb486a8683026a13cc33c8d6313960ff40ef40f9803e5a5430e861b0c3e147c07c8124826308a458241258836112454f40f9803e17b413096950c2e3e9426b84bf243a2792033c267003500c60f7803104ce07fc03381310c8a07dc192886105aa0b64345827f06fe046c83c81ff03de0c9407c89ae80cf00c413380670c8a046e30e861f0a3d03a605b8a4701f63c041778ed8816f2cf474140678c8a019c0c08129016d019e3228067002e17b40f781ff03ee009447680e9244a0f5c3aa8a1c81d300c430f81f700ce005c2f681ef03fe00944768645025203a40c6811a81d3174c0ff89e50b6217b411c869c80cf00c4033864503fe07bc0fb82390c3e2764060964701c22bd4074811b0c3e174c30e88090d422794559899682374b1431680eb075a0c22074c645006208e403380c12c8e038430f861d03fe07bc0fb85ed244a0f7c1eb8755052a1d0c28281632b6a265a05bc18120f245f2018c645006203842f6801b0ede019c12f832502b64c440ff8fd303020ba42e982ad01d23f92018c5ed00361dbc033825f064a056c18593110c8a07fc0a783cb1f763a0c8be90791db209143a18275001b3fdc07d80311ff23f4c33b90df1a423f9c1f98833107a20dc08d88670f6a1fdc05b94b7024a1bc4165808f034e00340c484cd26863fba0d3c1a7116a189c0f5476f8bda019c12f83250c8a0f2ca538b7081d34a4c96f80e9052a012a156c5d305590f2e03393110c8a07fc2f685d30bc61884156c2ad0d3e0f2c3a14767808628022c4c041007e55d229fd0132022402c7eb87bd1f350c7629f85888287050c18e474f85f63052390cf1b114627d236ec2db0db912be257809b08391a8e89e871f227519ee30e801a8cdf011414e45f394ba29045318a5703622e4a2f1c61d0ba3006c19d43699f263f1c3de8fc083d7060c0f5882106d1171e6b385950c8503860708f2486db0404a3e430186020db22e1c03d006e010c73545998b6204bc26684bb033e1e9c22945938a2623ea2c8c04905221f2a2c7d1e7081e17cc5dd456ba2de1c848b84569a7320c6a2b3c59f0b4228522b2c12d298514ee12280648a7340f4a53915e8a6f2894a53914b22be1e1c75e450f853a0a641cf81d10d45141e56d83ac89ff08b42f144fd806a4c0a1e2c50f078a2a4c2988a98895b27fc7e844ab9f8e03ec7704487892a) (q (ReplayFast.packedGroup 6 0x3ee45a58fc6813702cc3a7837b1fa10206a538b82801b006400a8013168e029c0248299053a003404d8081069e1aec1a680470032005429e85070a260b2c1529633022a124406388fb2a25029e0408019011716dc2ad89308103003404d80470092006400a808101160d2c4d0824b10ea183c30b830f053216ec13f82450a7a1a742cc8910811700341ae8049001a0a74040843907a2022c32992010452042a045c00d0092026c040804701161d8c19186c50d8628b420d841d0932029a045c00d00920a741e782f101020a6413f809b002e0054045875d122a03c40748375033e148422940f183fe24aa074c2b706420822045c00d00920a7404d83d101020a641418015124a08c42f88af9093211e40068b9d00920bc404d843901020a6413f8335008e005c00a8013027a029c0458caf21a6499a053c41127c63c6c22d408b853209d414e83830baa095c1cd8c3708ee587c78d8b210be612ac0ba869702a62e6a040c00d00920054040829d0532144c04580a7173a58cc2a983d10815029e02396e1001a0124040829d002a0a64289808b00ca08c43b8850f01360d2c00b8027008e04f404980a712f6094c02482990136011c0098e9b23ba4ecc26688e8814f0d2ca738ec9066a17ec13290d325461e24a4f408b8092003428782990136011c00c83230d7e1b0c045834b04de185c279928515de1ee2045c0490102143c5ce829904ea0a74b198bab098e10e41cc8453175a14b434b8b7d16ba2c82040c00d0092005414e82990a2602041af8299046218c49a9855306b9020600a8049001a125c14e850f0136011c1e887810f1a0eb440b808b01022374116848f13c5022e045876c8103011c0098ba2804f32f42d88adc801b009c04d804700920054009829d0532029c00684550d0a03c404083df13261344231841b11c6107c03f8a2d0366045414582590e590206024829900260054023809b004e029c006868501e209fc14e845503a214f404087390e6e1ccc32e82310d7e4f5c1948017090e249cb1c81150dba28ac07493450519029e024809b008e005c2d586c3197a0cb42f68964801b11e4024829904ea0a74013809b008e005c00a8013014e0034a858cbd06d616c407881af2cfe31b41ef859703b60e6c13c961f142e3c6c21685f2835f029c00680130092011c04d8027035e0a6414e89dd08c62ce478d8a2a835f012400b8299053a542c37a400d814e012414c80270136006400686bb2cbe0a0c23f86f4801b06bc01389dd014e06bc0238027097e012414c827501360c2c00c8013142e2fe412e828307e61a742ea862f03562704a53814f001906be04d91e708f2012414c8275053a009cb3f8c6d07be0e6442a8f1b04f228aa053c47900920a6413a829d004e026c0238017002a004c23180a701e209fc2f181af095206cc130836f2cfe31b40ed83df0a2a09e4145ca2b01d20a3213ccc37068e095a130c013002a0124023809b004e005c05380f10bc606bc0d9829909520984ab88031158227741a1856d04b22962130c013002a0124023809b004e005c05380f1035e104404d85e303660cbc35f8049053209fc0138047002e1b7451a41b38026009c0248299095209fc14e809b002e5434192848700b21dfc3c5853d037207144da41af8bc6012414c827f004e026c0238019002e29440d794ef2a1a168c19886f3281106be1b3869481e309742a98add06760cacab89632814f0a642d88283197a097419d87cf0ff5009e04d80470092006400b801504d609cc125861d0c3e185c03280270532029c2d88685197a10448f395b508b5029e14e82990a26154c4a489a30f25009e04d804704d6092c024850f01360f7c02382730c2e187c30e826b0496012400a82990a3e029c31b80270f71029e56e89c12ae22cd204dc0470092026c053826101e20f7c1398ad1023503c6053826126560d5a053c09b26a6012413081af06ae0bc414c8047013603c41378013002a0a741cc82a3074e15945ce8019027a09e40d9828b09ea029ca5383e483670a741ab83d104de14ec1278299050617542dd850909a614b41cc83a705e20e0c19a81b3051711e45a041b384de13d4256824f0baa16ec0d989cd0516571c0a78c1101e60c1c5a841b384de093c37789fd1126223c44887c9103648b40d98d2b12a21a5c1e98ae2836713ec0d980fb02e605445fd41b383662d52256c4ab083e11e427a44ab948a529c2568e9684f3012413081af06ae0bc4023809b01e209bc14e8399074e0e0c1208b9d066a04f434884d108aa11e425584f509822734608830716a209e45fb4307860e2a1a260c4c1182e13ec4d244c18982138c27d8b5489c734ac5518c3b15611306adc84c11a56513c56c44c189f603cc0a88bfe8957115423c88fd09e90f9681d8e8f13a640f21e9c5d5098103c602481af0136187413280f127ae0c3c13080470032005457c841109e6116cad895b4851727345f5828b062b2d440798c1285172fac54384f903ef03cc60440f1835e012404d861d053a0e0c14c82650bf609845ce8335008e00bc00a813d00ca144c326850f05160a1c31b84530d0a104429688eb09a211e411885e90fc61ab41ab83a7099a13b40a781f70a56116c07889cd147231845a78c11060f250c5fa40f191e61bbc2bf8893111e1f24463881b060e03c40b98ae1155e) (ReplayFast.packedGroup 6 0x2c82159c01b146d0a96144802e8547085c42d8d1285171ad4347427d90e22cfa114cbc1057629e20e4d3b703924ed20f6c96f276903a624d829726ea0a740748497002218741ae83590f1e0f7446a81ed2d7608a44ce427b8b620b3c14940e9821603a4329895511ce18743b640e9892e004407442798e221c545064261ab52206212ec3992de90966158827d056505a60b488ee8153078c33195db096e02a2122c2190afa48bc4d6423982ba2d320d4c34f07b5060635c92632a8101c623883a92b0501ae0c0806b05f601c20acc29f02b227a40d442338c56359c13d88b084530b3c15a83ca844f1a8c89f420b841621aa012c02512ad082622e897e84030a5c0e6829883fb10cc2de40f5850e03d20f5c74f1141076e1809180839f0e2c0f541b386821ac206dc39701b506be2d385668357172c8f6419f8d7a152a0ccc3fd0cf1010e02184fc82eb01240e74117898616ea08ac55b1241043600b8ace8207005c32b40f58b6a0662078c74f16e1031e5f6811681532e3c18940a78d7e26f2040c23b044d01c617282fd1e4501ae60d87dd05c6060202cc1ab0e9e08e4774402f975602a45d5806b018e2c8c02c8b7f005e2ebc3c780812b7101ae0178baf00b22dfc0638b23071e2e245d580a7018e15d40178a6d175e01ac5914059818e15d40178a6d175e2c8c02c80f117122eac24b8a6108ea01ae038806b174103c61cc8bab26f607b43c789850936583404088d52bd627541be8683059e077400a8af080b3031c9ae8bab092e0164530402f975603c45c4877d018e2c8c07a83a116fe277401781832d3e02bc24d894c81eb03c45c480c7164627741ae8391014e424a078c985074e03a624d878113ae19ac3508a648103125c0408a60818f2eac05e80c7093604fa063c49b097a125c530847517120a6caf58c1d0206029a05ec4790e4502a63598ba6814f0efc24b8a6108ea1acc5d3877d0436126c391866926c22c8c02c85e3175e29b45bf8335021602c438181830d224202040c47b23a22e42038c49714c21d2c1ca92eb250e11ec07a8b9109c210f45cc406b974e125c530806b175e0e54975928708f211ec5c88651085e11bc2028f1a80d7125c53085490e1a2884244838311be2e4202ccbab0ca6267c5d78b8916460e5413f92df03e24b745c889dd094a2e9c536847b25d100be56181411645009e1d180151851006611987e8802b0914004c049053a011c00c8017002a004c00484d1099a0a64017841b083e0164038802700d6144c5808399050e0d741ab861709e6243c347406b802a0a0c035840515f101ae2f58017002a004c207807f243a4f5c4df826506ba150c05c4027883e106c56d806b004e0b549eb91dd0b5d01c602c8047001200bc20f841b00920a6426684d1053a006400b801500261bb40408a8f00e2125456d8027021a0b52040c6310c6a0ed2038c6e50dda184c2f58019002e0054547868f0eba1c244d88513075a26fc31d866d145901660238009005e107c0248299099a134414e801900b2156c34280a880b3011c004802f0836107c2f58049001a0a64268829d002e004c04d8cbd15b60b542d884630bc602f4207402f8092002414c827509a2003402384790ab61264017807100b210440408adb01350166038802f093600242ad80490532134414e800d008e005c00a841d013632f456d850705aa16c402c88cf052501c601784850012156c02484cd09a20a7400680470032005c0098071015216c465e809a805f121424d80090ab6012414c84cd09a20a7400680470032005c00a8013246e00bc03884110c16164c13f853d11c618ec07440718d920a7420e85d518d6169498b82310f16141c3dc868f00e216ec2eb8aeb1ec60412017c009001a48dc2a18499090a126c2ad888100920a6426884cd053a011c00c8017002a004c564802f0baa107406387f101e209fc0538e9b23ba4f941158aeb00e222fc08240f18532144c013846712920804347851a818f107414c829d0b5218c414182870c6a1ee474d88f9033e0f3c274402f8012156c24d8049053a1264564800d246e0a6426684d1002e004c20880c70b6218c41418635197a223401740c78822002400692370932121424d855b00921334268829d018e0d5c1ac839904ca03a69f2802e818f0a7456491dd018e0eb41a58f1a818f0a6414e839915b60dcc1b8830d06ba185c57340bd8092005c00a8cbd15b62b7402c887527c902a63098a8f03fa1e2c28380bc814f4974257402f93f20dda004c049008e006400a8009005e0a6420e80a7018e182c30984d311d2114c5f8958f0c6e02a43d340c78836107414c84d311d2114c24c958f097618dc2798f1a810309cc13c8220805f002402384cf009200340178019002e0a64657808111d1029e023804908b5020614c841d0836140c05986370936145c20e85d3053a02042a89293256608841d386948103107420d9237014e529c04090b1211242dc52887bd04ca413a053cfbf1f9e172405340b38ba62164a5e860b024500260248455009200242678017195e0a64006802f082223a428185ad15d6029c7df9089216e155c45e400980920a64059800d008e00bc00c801306f2114c5f888830932104431b86072dce167c2eb84d3246e09bc3908aeb0d9250040048fbe8167012426984b50805029e1fb94a71066))))) (q (q (q (ReplayFast.packedGroup 6 0x1c08540e38836006c07191110832403c076c2f305f60b84894915721de174c1fe83f081c7106c134841881bf16142c387532cf1032e1148c008173117c7fb40b385f20b847b040a79fba0b9481f407f83325acc33c407980f22a9419b8aa280f30d0c19c8b2c80db501c098834109f62fd2025c60d0dc21b9c003823b058a1852014c0ed0755004e35580eb0cfe0df2003c0130932001c37580e900264f1c00985d30dd6001c41880290b0657ba014d2590e9a161c2c281ef0f061c5a009c5d30dd60a8c0038029053a012c30e82650c1e01b4208888100f24dd414b874d01a211242228a7b002616ec34380a70d0219fc03f80b324b6060455440138dd6004c36c40a78e9a16ec14982d30d060e74b238dea80ff012c014806d000e0a742248a7b246e11142e986eb05461874132860f0822220403c834b08f21d3419a86910bf61c149ae85bb0d0219fc059925b078a2aa43638deb142604f405c407988f24dd43a683350d222aac1ab93e301a248dc4e382230e0a16ec34189b880db2204025860f04d2001c01482a30dd6174c14b806d250a2c0c355406da46e45b43a686810cfe1a0c350934f14fe04041d184d1001a29ec29383c48097001c37580e90dd60d743758013256500a6375802906ba09941ab800700961d3414e82b501a2029c279404b8dd600a41ae826506ae001c3a685d326ea0a7406889c70e2e156c9c09693066500a600386eb00264b1436c86810cfa00a4b2793752b6210440cf80d115f100a63758007265656d437580e88027001c3a682a30dd6174c2ad878514164e0492d8c1f0e7e037cb49860f0bd617b41ac833327c607bc0ff815b0852232cb238bf10491001e44086eb0ba600a41d383d111ce0664003861d00f2194c1ac801b083604840af40078dd6174c01483a70246188413282690d561a041e888e70db224a41e782a30bf6001c0ff80090a46004c2758a490502198a009c6eb00520e9c2e9812305460f3c2fd892907a2239c310826904ca001c0ff80092d1e150c995834b07320e0c19a86910026019432e82b129e60a5422784790822012c22d4009802a151a003c3a726560d2c355867d0d021b641cc83cf03320e0c19a869109de002400b801f000e0a543b08bfd0cba01fc0c787f30b5e116c23c804b0a820dda025c0cb0096254469584f72a0d012e4e681411579001e004801f002e0e9c355867d0d0213bc995834b0cfe048c1cc83cf03320e0c19a8691053202bc025813d09a205d42a3852701aa001c20d8479088a01b429b80cb81961bbc4a88d2b0d8e13dc4fe8b4918aa06c460640cb851a27345f58181062a2fac4d38a87294207da05cc6c70d36269c54394a112863022036c335246e244c14686c7155208540848951134e49ac3dd86d6809704ec0328013ab6a48da004c3cf00260024502829880130a542ce802d0012012a009c3a70db2048c1e88199002600741d1806d2d1e045c2a18a95055e02e2014c6eb0ba60664151835715fa0d7413290d301c60a5401480c501960344008820b10d6271c2238445054a243c38b801f2e5e32d2014c35703320a54465801520f20e8c014886b04160a9663d84450835038e375835d0c1e099457e83570ba6066415196ad05320acc07188cb002a21ac229867d2509038eb5686eb0ba60a940718523061e0a04487886a854b5ab415242b3ad5a066439c84d1054b012c3558b2f0cfa21aa151c55d0ba61bac14d86ab0d021354375829b0ba61aacafb80d311d20802111d2951d92290c95140b5801602d210fd407149e04c40a0834701c10846527855f030a04c2104c5891e5107a673c82ed1d49075e342829880a30a8c987805103ad074e30f83512e75073e0c1834304220e440a882c7062e0f243a2874703a6073a0ebc777075e595c2738bcb0d5e170453a85db0d2622943cc883f0fc20b744648649057106161cb8660830307a437789c482ef103411c4007800e11b420740d782fe236a002cac105662e940bb8bad01ae001415240d795822c8406b8005005e2e1c1a482b3174a13ec1ae8a2a81af088c06b89c316f9035e5608005005e05dc5d6869705662e9427d888114be0874381838d27c214bc0eb8b9e800b05dc5d682b3174a06045c38005164215740eb80d304460e945b1918b23122e7c5c68b7d041214bc5b7838d21cd00160c08b8702ee2eb41598ba50a6a00147288891245a035cadc8b7d07322b0410f8b9f0a8620a206bc177072e2eb2002c177175a0e5c1598881046a11e40c08b8722f22e7c0c28177175a1c045d285350eea297c0bf88db0e521a444718b6f15822cec0028b7d01ae4d745b0418182ee2eb444082b3174a060423c82350e4645e45908b9f072a05fc41682b682ff1f544128ccf02fe4c2a0c0c3bf05662e940bb8bad13020b2c5908393059e4ba49b7852f173e4d94ac58ac109ee2e5c54793b306a60602167c34315810b2e0bb8bad05662e94728889b105e0ade0bb8bad28222b020bbc98101162b04ad582b3174a00bc27d8a2b05362c841598ba5005e13ec0bb835d0fa61c3c3868b7d173e14c412242b3a66e0acc15b8b96856712645d682b30a5a0c745cf934b0a662c8215bc2b30a5a1264560858b133600bc5c38bad1102297c27c88cc8567126415b854f0b162e1c4cd802f0ef6220452f82b3015e06d456042b7844a) (ReplayFast.packedGroup 6 0x2df45608289028208345d28a7100550abe41b87f70b8d09fe006968a83c325fc157855883bb001424d8a2882cb09fc40540e5882a0394003851d0036078430f80070a3a174c085867903324d14ada8a4a81cb025c2949102813b1e8c0ee8031825a54ca016c61d05da185c30f840b0c3a0bb49da86170c3e03944788a2b2b6a0ac40b2824d04ce03e4018851f018208b404e80d10059059614089d102ca067a158c61d0c3e28acada8617002a247c12682670062147c100822d013a00b409784ef13560cb2072c61d05da4ed430b861f11e228acada82b103fe03941b8868108190dc60708a2b25ba13b42088415142e05ac0988ad28563279415887430b621a04018875506e1039630e82ed276a005430f88f1145656d430b80e5033e10364e88241052e0e0c481440b84ca0a6406882d106ad0fe624c970e87a70aac4f2420994160f4a021c767008608221f9c2e71eb10fc61318a8c85c70bf413e837713ce0b8a1f3cb3116ae17fc59b43e59b46529c68b40cf903a033a1f1c8810961011640e804483eb22040fa406d910201b21e0c81d0781087e440821e819722040654211910208420bbc81d02ed022e40e808a84f3207413c4025903a0092054c81d0151072640e81c884e3207413843cb903a0f2a184c81d06110d964408364824b220409243c591020f121eec88109fd030640e80c0801f220400743d3903a2502049c88101250f2640e89b88777207433143b5903a1caa13ec88104f9040e40e8102875f207443543ab91021f0a02dc88100b50ea64408b0687432074519439d91022aca1cdc81d168d0e464408a80818f2074063419b903a066a1c7c81d0a4d0e364408b4480c72204031438791021e221bdc88116690dde4408aba86eb220427a4131910204c21b8c81d11850dbe40e8a2683c720740f1435f903a146202ec81d00b90d3644085788683207434e4337903a245a199c8810abd0cc640e87fc865f2204527432d903a2582195c81d18450ca640e8a4c851b22041464321903a243a11ac88104690c6640e8562851f22041474317903a283a18ac81d08fd0c4e40e8a08861b2204b19430791024672180c88125450bf644094e685db220494a42e9903a27c2171c8811d910b7e440940685bb20741fc42db903a271a0b0c81d02c103be44080ee845b220411642d5910228ea016c81d00590b4e4408a5a859f220452042cb910229e2162c88114ed0b0640e85ba8573220453442b7910228ba15ac88114c50ace4408a6a854b220454d42a3910229ba149c881153902e64408a668167242405980b8850b0a1474241198b2a0462142d4a71d6909ee2ca84e4816b00d407e80b51815092663680118936092496984970022156c4fb91fa84d3156c24d8497002214949698609108e0f8a124c0070cd108ee225856f08a9085e3e3936280a3085c689882b118e21cc3e4882f00a108ce7e68f93275a3efa114d005294e44ba113d0050f363fea111c947032d082e33d92d280a7014c2294121a65a006a085c10b053a00cc09094a7206504860198121088e082c3148a070065082ea539022824300cc58a80330cd2178c296810b0cd22374003801b0242529c8198e8b006e1902085c1ef021600cc8198193052a3ec4315842b1d1507bea5380328243048411341938cf619a2076c5c501d9042e33481930216178a0c9c29d000e174c30c84550332134428e4097812e04fa067c1930e7611840f780ce83ef0cf418c4197832e0b7c07082ff05d23f4a0f2c5d70c8506ce610833717dd06c63268299050a35120d2c4492601063e1d38296830305041c580f282fb306408081b282bf0eb407583b882b70e8443641358482252a090c81f0ad5045e03a800b0de103b62df9032808b09ec2f282da8067011401981090bc500ce019800481c7005411e4033822e038c0228033082a3aec09f80ed2222001c91f900f190e1fac3d58265061e0a048318135002213cc1c39151033e05ac0068f7c822f00cc14f804501da44441329063000e48fc807813f01c6105475d8035009e07942ca8c870fd21fdc8ab91550bd624bc8e480fb1e260a548d69128806704fc09a80e300660cd408b812101db403c07680448243025c1dd4117a01e00cc17d82f905e60b848ab8f7d225258148774033a2a2403c09f9111008a001c91f811704d23aec13290630c3a455c09a861f1cd200cc5598ec9266e1a5c9304033a222011408b82691d76403c09f8007247e321c3f587ab04ca418c02780331efa39a407d8f1301a6005430f87e510ce187492195b52a66166c26d84b921de51a48a74117a22201140848004808b19a40228f13022e454c09091530b7e4552090c005027e403c14f83e72d321fa43f383bf10061e6416095570c02181407d90630bae1b2475d824b2a6a209c8884045822e0a7c8a99155008a0014807812104c6418c2ee942f114a22bc8d087ed237222f2090c121052a44a4807811704fe454c09f91550b7e0a7c75d8035190e20043f387990c020efc2ca817d0bc1048608b9155053e41ec807887f0355045e08b9129201e5c5c08b829d2252034c00a900f05ce166c8774117a01e045c22a844f0532520c56d90ef05da06942688f7c822f45540028045112a0a5483d9153027e08cc8314045a01e0014071911104e6018402282f905c23df460190ee8213)) (q (ReplayFast.packedGroup 6 0x1114441819b17c64774194947706ae1d6cb62935d2e322aa436383c509f61a6c3d78277010a03541e7859080e7007404a95330252003c024859b0746001c039826f002207749eb897706b101ce08584cf09a2003c1d180950092001c20f844503360074a9988cb1f6a17dc4418be323ba0ca4a3b83570eb60a7c1df96c52e32028429b8969057e0f8c541880500e620ec40083ef2029042e05084cf09a2003c1d180950092001c20f801d2a66232c0c9826f0bee220c5f191dd065251dc1ab875b26ba5c644d240a3874e1e14104409589a211540858a2306fe028c70e80071f6a133c268800f029604844898aeb13be02547e38fbf1f72421c093883304b6219c7e1819f28d10256a5391830fca219c85b9089012a51a4859819f89b6181a0a5c4530c0e0034465814d02c204ac9b584028217028c00384d108aa104c002c0a104de0012051c0a1099e13440078007003a288c023801b0f62020c11f84190256005c0518499053a0a644748473287e1bec6158a89077e0a7c085814b294e56d480f414b814256d48a3410b9f6a052ca538b7502163c5a0a5c19f1f6a0fbc14e829911d21bec61583bf053e052a0cfcf9b2022404c3de8fd6829720f440382be8147048491b89ef086a3094211924c803b001c20e400f82960524069829d073e0bc41008caf0372071400786e301460d4c00e819f0735028e4b88081099e0d3c0d286c10145069648d818a801f034c14e81c503720804178814909a2001c1ab805508aa114c0558319001d067e055848a82b31aa40ac832305a1064e0508004831f0284ad34135845a151a090c3fb217d047e1a582d6803b007430183ae82131d9414240a184160cec08492d280db11140d2402d80da00b4b34406d8242133c5118047005a11e4268838d08325ce422a8083014254cc0ba823d025201b44bb811f26d65724ae3823b0aaa1aaa08fc47908aa034c1978175015e02840168419071a0cd409e95232ba216ac239943f06661aac54483970c8e20a41c885350eee5a7c0c1811e8243011c016847909a2133c1c684192e72115404180a1062604a4095806d0242548cae885ab08e60e3c13c86aa824311e401684d12e721154050838d01060c4c094812b00da1064023823d0b1e133c098936b2b92571c194823b05be1aac15683470fa60e0c515826d09f604d2036c59f0b42548c9b58440805b04c400382350c3e0b7c016804b868e28aa016c4cf08f2134422a82350c3e0b7cb9c80a106f204c401683312dd100b60988007099e11e42688455046a187c16f84fb2e7202841bc85d3082a09ac95385e723ba067c1dd828300da4b140c7802d044100f67fb803d113a1654a69403d807a27ea00cca170032012c20b81211456425400d84810c3e064c1f14121882e064c0628a2b082a105c00d861f047256d2025ca170096006203bc0c5165d012e02584170065012e0908fe708f242541ef801b04ce417403b911b145636cc83b82670a9e012c47b8387082a1b3a03bc4790a9e006c0a2808309a6114418b4019942e44647f3911b00ee19a4002826d00be081c887844f003200fc22580c501c2038c268862e840f44647f3911b00ee19a4002826d00be00cc41183bd1e0a03142239117040e0384071831721aa0b9c8838a2b08320a542bb9077035621fc45b829f10c611f42f34207807e570c5ad87e90b2a1e7203bd11b1fce208c88c8413221a28ac2ed8a7500ee229445788ab1152038441f87ed11761fdc45e80010802137488984cd099e445c88e871f0c7a14420fcc30501c100662df8019230507d635286f483e7183435b86f683d704c419784270721014e0de805283c7078c26241ad890a2a42014c7510359009632e8028802f005c01241e183ba2eaa032c0650021046e08d827283630e0c0fc41ad8eba0f5a0c6c20d1cf502de31980b683031b141384153853207840d8411f90de0b12053ca2b03d6029a085cf0f1dd63c0c3de8f1481e73b547e68fbf0ae23f02074c1f506860ce4159402fa6ea038a015d4a71f01004600892d300090046002802b00220774074402b8ba20012008c005002200ac079829b073e00ba079cb11162e0aec167402f80560eb41d48722805700440ee838304921e3c25e83990c4a2a8401592fd163d00ae0ee802f068e2c943b982cf162215d40f984fb0a5a19cc8e88b1908f6192c08f93eb16360fa4210818d0cc900460ee802f07060ac4008802b04920f7c1cc820f01e61a5c0858773157e2a9c1a38141294206b45ca410b83ba00bc34b820f0ef20a2429a82b7156e0f1c07f820681e707740178ac5056a276c5c0894303022dcc0a981ad173500ae0ee802f0562004413480f30ee61a5c0d083ad069a024c4ee814129420384015800d04fe232c013816117660ca418895c707965112008c1dd00220d72079cb8b16ca0aec15a402b8d120b4a008c1dd05620d6419a838300220e640158ac5056a2e040a080f302a62d7c5cd402b841e0e6419a81dd005e1a5c3b9802b156e0a24102814129422dec5bc831d16ed00ae0ee802f0ee61a5c158820f073200440d083830056050415b830d040e03fc085849f04ad0c3629a92fd157d00ae0ee802f0ee61a5c158820f00220d6419a81a1070600ac29a92fd157e52845ca83e923b9083e106820f056d0ac60ee802f07060c341d38399175a) (q (ReplayFast.packedGroup 6 0x11e412b823504d2044427d825504e2003c9d381b90a6257620d6c17d00e504460be807304d2064c14d871312ba02e40dc81bb09f6064c3898779043a05040888bb50a6209143878bb0822313ec3bc8151219e0444348852d0e8105f605c823502fa06dc13482710692184427d86cb079a090412b852d0a5e06b400741b7850a09a40c9967f0696067c0db8c1882fb0a140c981c32cfe09a41a5869702fa067a0e1c2850e3a15d413881b703860d1416b936e836f06dc12b4285850a06e2144c47902fe095a142c235051209a212bc47b04ad086610e8219050905fe9838395105a05fc8bc800e855f187c0ee41ed83da072212dc321075d08f614f9482843f0ac416882ad05be24cc13e420981f60a120fed50d00622b6a0f7d077294e3eaa0e1c073072609c20dec2e11d49004e33c8012836f12143914147890a051a078c62f01e2197a0d7c2f90771069e31c85d50581035e380839701ae49ba051c0a304b630ec104419b8d521a844f24181874e494c0f887d32bf21c2435489e482af4d740084155807a285a0a3c45925f206bc1744133818a07f2073c3a70e7900761ef80e7074e0e9400e40e7807a04fc20c8aeb246e1b5415a8405054500761cc83df01ce253c5f0824b04a6020c0438065003a232c0448753244a07c4a9187f529060a64223972905da042a073c2a500790076131803d054a098c636967f248602ac01e8087049604cc0328155043e1b64aa180e7170a154c20c835b14060bb41808a7b088e0f641c18399003a0d1c0d2823d0472051c13b40e7a6ea5b6407383992d620a620aac2b5054a47740c084cb08a104ce01e81ef1e5e40b4818816d0daa34aa016c4790dea1a7c5f684d11b2a106401680e580ba112a00ec4790d220a8c0aa917903360394265844b08aa1a04057846b0336083c10e84050d221324099805d037a1aa409282cf10ee0072072c4d509420b6429682cf003a049438080d70e5102ae0d18ac7082602ac19f86f5007a039426c815702da34aa0abcf291e663cd47958bf30bb63cb4a00844700710396055803d10a63cc2055c4650079025e30286d522c100f60378019294e3fdc0378019012e0384020803d02323fd201ec03d1db2006c0378019012e03840208ff70b920fdc41b87f7106620fc20a82671fd23e5c06294d507fe2e1431f8feb08ae0d6ca8d403d9f76006c0378019012e03840208ff70b920fdc41a885f10664684057803d1fea105c20a826701ca187c7f48f9701fe055c107828507aa120a04bc01b00de0064a53806f0032069c2e483ef106e1fdc419883f010628ac5f991ed012e3fac7d58ff50156105413383170af5069e037872f003103b61da8380815b153c15a4097940e16543cd406181560caa02fc1ef012e017c072841880bf00cc02f8061000a3fb2030d0330b9240b403083f7106620fc07690310daa02b2076c05f082a006c80e8267099e3e7c34c902a80c303b4818841500c2006a076c5fb01da1062030c0371d16020ca7190330b92031418b8061205503b601b80971d15030e0d38d66815b03b481994010b2a0fdc056883680bf0c8c81a80330b9a40b4061902b00be12cc8198061082a40c436682af07dd02b63fb8d6680c340b480e841904ce02b47cf405f8066030c815902d206a173402f80611f3e4074056c0ad0d31030e0978ccb038606dc06182dc86470394563813e82330464a6942d98aba1352079c2d917ca03e2050c0af294e03ca016c0a100590c6605083e683d702840f542e381420b8a10fc0a1043d032e05080ca842302841084313814252fa130c0a104c10c3605089a4860f028428f43018142254a13ec0a104f90bf60508bac85db02844b442df81420eaa16bc0a107390b56050838685a702841bd42d181420dda098c0a102610b3e05088f28597028495941078142041a162c0a106c1078605081e0857f028456042bb8142263215bc0a1060d0ad605095b48567028418042b181420bf2156c0a105d90a9605095a88547028416f429381421e4a142c0a105a909e605082ca84ef028456f427181422f0a134c0a11599096e0508be884af02845e3424981422c12120c0a1179908f60508af68477028456a423981422ab211ac0a117b5083e05082a4841b0284151420b81420a4a05cc0a1017108260508c06840f02845e041df81422f520dcc0a1165106960508afe833f02845dc419b8142316a0aac0a118c1052e0508994824f02844c8412581422d52086c0a11619028e0508c4480e702845ee401d8142319a007c0a117a5001603984cf09a2003c1d1809500920014003801d083211140cd8499090a006c51188cb0d4e1a9434f835107ba016c092830f076e0552039c0a1099e134400783a3012a01240028007003a1064222819b093254cc00b8a2300e6028c4b4810b814256d453d40a38d52028a039c0a1099e134400783a3012a01240028007003a1064222819b09321214a9980170036288c2cd88cb07ba04341ab95b500b61b0c187825906820a540d881de803b001c0028a230036003c04a953309a2104c00e96c51b2a16143a9810c803b0284039844b005a101c2178431003a0d044b48a7a80e700cca538f9f20fe40c200ec0a1080a101c21883152b69001604a800f099e1344003801d00e6244c20f80050bee090491b953311960e8c02480af08f2) (ReplayFast.packedGroup 6 0x1a0c37e831f28a600bca53802a812b007ca5381fb16b244ca00fc01f012e48248c6809503a2134a04bc193003e02540e880970163001434681fc812f007c04a81c500320c7c1359453064a038c2ce8200812b009c00fc193012a025c0038683003209bc4c4952d003e0e64212401f800e006413786d3003e17f43418113101d025e04a868307fa006404b81928057006401582b101b9025e07b8272812b529c04a80e703262bec48380970fc62d040198a97016100ae0158a171d7a05b473c40b1a0d60c1479e4097803239e41828ec2812b529c23281f90ff100ae923931c803300640158095012e0014a5380bc812f00ac00c88d8812b0064015803fa94e02c2015c01900560a7406081928057006405c809500de0554003803f04520bfc015403fa94e025400c80b900de055401f80c30326098c04b80071f6a3cf4aab88a5115e22a48d087ed0fee460c00082470616531c7bd84471215030ea538f82807f001c7da8019007e0bfcae187eb0fce20ec3cc81932aae098c843905e812b025409680952a66025e00c829c812b006401dd4a711710066a538095012e00640028afd0baa006c04187e31446011c0e3803b039a0a5483c8115153e111c2a78103056a31ac0768a88807700ec44f80c305de3c748b485732aa9030e3ee86cd21e900ee06782ef1e3a45a401d906a8033529c04a806f02aa0b8406390f721e2006414a90750c56030c87a8db30326099c82c40c38daa030a00cc09500de055404b874f0032105c48640c7a94e422204bc095012e127400380d7294e1da457280c7115e22a414a87ed0fee22f40d5945681af025c04a849d000e3ed401c91830fce1e64a5380c79f6a2b940c9955704c62b5a04bc095294e036a04ac0c7008e04b483c8097012a166c0e882990cce134a04bc0c7025a41e40378155195e1f8c17d94a71e3a55543f38799012e45a420b9613047d031ea5380d7018e03fc34183fd0326047c0628b850272041c1ab82d92e01041e0c980d7018e03fc0628b850272020c00382130dd21b8c5f18a1f0462135418496e72a4103fe0c980c519862e12063c06f02aa11941fe8683018e03de15792c4818f01bc0aa82f91f06172c06b80c71f02181414a88a90bb23d0a06bc0f701ce0ff407f86d90326021c56d8299195e358cb498327069619d40e580d681ff084c56d8d6281ef01bc0aa82f908ca3e0c76883fd0d06172caaa87e70f3203dc9628f81018e338207bc6c9055e33847c040e795b65bd2070c0a507ee2bea00cc06f00320b8487b90f11e0643d436a87c081b701bc3b5801881b312649c940d787fa1a0c0a18959059a0eb42ae96928183020c11f812d0181033e87a8f0300764162063cf810daa3dfa05ec06f00320bcc17090e081730bcc0d740b181620bfc27840b187e60ee2045d089294e3ee2039c20f041a082c61d82788097064c025932b03e604341248d2b00a20e64039808b15da08e2045c697043214d41cb93df2c06085c0d286ff0a862efa039c10d049211e409880bd22f208e455480d7034901461248d2b021a1a5c13b830d069659fc11c95b90b1a04c4aa182b480970e9c14b870f03761f4c2ad870b291e23a2007c00f265601ca007c00f04e201441cc804a80a3077c0c9805102fa191c039c00f04e101460078051178a077c39e81b680a3064c32381df02222f5c0db81ac801f003c039808b001e01cc99b81b703bd003e02881b9044a077c1c9871d01b201440dc839f03224e940be82690326003c0cf834f0d76514c1a1803d018e05a48c2839a801f05f4364805103721c7406c839f04d202e410d8193067a2384415882d0f92205444b861f0452181445291a1016209040a39437019e003a058c33d02a213dc0fb94b52839014613480b9034201440cf833d01b6077c14280b1043a57c206dc051077e036cb95835681b709a4028819f067a573c41687d510561f240a881a10282073c2c080db01c2081c037800f0746234418e84990b5d014602880b901fe03ec07380f703be06841348777068605040da80e10a5a126401380de81cf03dc0ef826903260d3c11a82051272039a07fc0f703be0e54134819301fe0d3c11a82a7040a039a07fc19302aa0d241ed823481ef068413487770172064c29a8285069e0d0c0da80b101fa0552028c395017201440ef853505124baa028c19300a206a411a405184d20d240a5812700a2090418e81630d8a13bc07b800e81cf003c18e824081b301cc0d6804b040e064c06c80b904e2041c0dc95b9030611e412b861f02fe4e5407f824109be13dc13440d9835a081c0258271071202f4064826908420d0c1c2936f001e13dc0678240809709a4103804b01ce070c0e98bdf17b20ae410a819326a22cac1ef818306962ef416383b101b2490c2468bc883a7012c07381c3040e064c99b8bd70e260e9c5db829b052e0b1c59382752b820e2ca1683628387064c99583ed17b1039e0738111036e070a073c0e70326074c30f835100962f4427b95ad14560ce45de404ba6561c74122817d0096102412a894f14f909560c9834b14f9012e0be932b17ae1c740c98a7d0696012a122c19303e70d443c581f30c3e56b44c7826c843b051c27b8240828f051c12b41c382fa2f7a0dbc1b7046a044413841b7846a06dc134877d2b0a0d2444d829b105e599c0dc41b78172)))) (q (q (ReplayFast.packedGroup 6 0x19414981b4803f000400f9375053a0d741ab80d30042288c2a6835b087e05140f981ad08820fe415a8040803f0004029829501a60344062801f06ba0d5c0108a23170a10fc0a281592e0207ea010c1cf2b32033200fc053003e0082029c001053206a41ae835701b2066c2ae839f2a76075402988e9047a0d6c0d5c2070395066e14c80cd03f2039c0cd807515961aa40ff83c8819b050c0d580cd037506a6653817780723e3c1e18119059105160a181bb035203360a08a028083036c50180dd0a72010408c40b583560ad407384b90775008626c80db0a722fcc22380b4803f136426b8449083e051406880c5003605dc15a400b819a007c104400184420d5c185812115d6085c002923704561b340058a23013217d445288ad234220ec12380012a9e038a005c00504562bac91b835d06ae2844137825104a6038c010800b099a477474d421795d6085c511809901c602949d6421795d6284409089d301c5039614b849907f2153c1ad841901ca53ca107c03d012d07f605281fc80970a7c02541ed853e087a007c1ed001d002e00592ba8337066c00741818302003a106c00b0ebd05660ac800e82cb05940074011853e0042105c3d3001d081e1f8800e840b0a7c17142018016089a0fec00b04650096012800e808b0a7c02240cb853e032a054c0a9001d07ee12c800e8393072400741f98a7a003a0fbc29f06c907ce382800e83d3002c1b441e3853e0c9a0efc29f0765074e14f850e839f26cc00741cb9276003a0e2c29f26d9070e3ac800e83830a7c3b041b18362003a0dfc3b7001d06f6140800e83770a7c13e41b9853e273a0dbc29f05bd016e14f805a836b0a7c44641af80160a820d6c875001d06ae14f82d683530a7c16a41a5801628fa09dc13b001d0686516800e833f0a7c169419d853e0b420c8c923001d062e48f800e80af002c02b4183853e131a0bfc65b001d01a6005806882fb002c4dd416d8316003a0b4c30f001d058e9eb800e82c3002c7ce414b853e0ada032c29f00c9051e14f82b282870a7c1584139853e0ab2098c29f291d04ae467800e824f002c49e4125a76a003a08bd21d001d044e0058fae81df0a7c077411180163ca2086c00b1f4d041e0058e7c820b002c7d040ff80163e5207cc00b1fcd03de127800e81cf0a0c00740e380163efa06ec00b2075036e005901281af002c77240cf80163fda066c00b1d25031e0058e808187002c76b40c180163b4a05ec00b1db902d600590248133002c7c9409180163b9a047c00b1f8501d6125800e8093002c7e3403f80163b8201dc00b1d1900d60059006806734ac0a08124805f002c81d8fa31fbe40dc3de902080570d5c86982b4803f002c4d4903a8017002c0c94019853e2462005c00b0032529c00f82e70ead007e00f90e105e6435200cc019001609cc01d8295294e007c00c802f005606f450b402f803e446c17090f6805700bc015803305c241dc31584e4806700d42e591830fd61eac00f90d502e23d5c1b690ed082200ca01dc03f05c2529c00c8e6f003e00ac0178ea521ee3c0cac9803b0fd500fe00c82af060d00ee3d987ab21aa3c0c0b880fb022d00be00f908905c24252015c01f1109002e00f802f001600ac00388d88057007c04c8229000a00aa005c03b000a00fc0058048807f007c00c8900801700ec00287e3006a460c3f5883b11ae002c01d8295000a00bc01f8075088e1d2203ac01f038e04143f1803523061fac431819d00ea309c8a484112a4e00ca03ac03523061fa43fb8295020200cc22291ab0c7d002e01d800500160126a53801f037d002e01d8005003e0064480803b000a02f43f18049294e14b400c8e6f23061fac3d987ab0706007c0e380c101f6234c37880b52b8a002c048808f006601d49f8844302ce05bc9168dff0635012601d8005017a115401780490fc6007ca5380c101f6309c20891488183007c0e04049a94e00fe00f90f505de45a201dc01f007600bc00f94a715c900ee003849c805f007c017803f000a535c087402f805e17ec00c803b000a012483c812f012b1be42694049877e17142fd80191cde02f420e8a53053e2002017c01f005e00fc00288d8807f007c01f402f803217ec137801f0076001404a8901018a012414a80d30bf600142ea85c5003e006401a94d90fca1fac3f3883f0f5620ec3cc802f2aa20bd48a4841f23fa566424285f711061f2c222822d02c204ac0ca81e3051e15841d640958076001400f8019120200ec2fd8005017a003400c841d1cde22f43f5883b04de007c04a9477019a143c13f91dd2aa20b540e340bd803e27e201dc03b0032010c45e87e70f321fac41d801f2aa21da413d942e8173132c474409585320aac5458493052214f499b822c8077529c00f801903d100be00f801916d2235cb5f402b8fde007e0c9802f0076001c015801f003226842268d628077007c04a803a805f064c00f80bd00560064135824d049600bc8c696df017203e2017c02f05ed02f600c809784e6064a015c193003e00ac04ac12d2a660a72015c02b003e0254003803a812b0064021802b003e09bc7da889923061f9ca538799012a0bfc7bc8f832da23e0204ac22922625b44893402b8056007c9e9402b8326007c00c82730056129c03f82f7055200345a9407f8ba601fa015c01f003209cc13585ed012a) (q (ReplayFast.packedGroup 6 0x39d41e183f7107a1eb403e807b020205842089102800b010c6078a1101c20264585883d009e05aca524001800a4f540004005800200143c595ad00321bd4932800b2862077c00f400b803600b2002c00b005a011c0008005007a232c3e8859b002e16cc1524017801600bc2688005000200b43e88c6d07be011c0a6812919960e8c01e801d0826005c1528029056a0e3c1768a7a805f0014000800b005a1f441ef8047029a166c0538b53003a104c00b82b4800b002c01680051446009c2e7802f034a1e5c08783ef106a1e6483f86050d9a0432017c00b000a00b4023814d153e14b400d85d5004e232c665803300020d2c511833500de04f41cc83a7079e002401a804b00b600bc95082b506260b3c0bc402f944600142098017005d00d6005804702c605a40c583bb052a00bc20988f4805f00bc15a810520fe071a019d32b000100b604b819304de002c00a814d025e00b40058005012a0a72016c00b002a0534097800500020f3c00484d3083e11a422480630531002e000800b2cfe002c0008035005a006c019878b2b5a49940ef4033806a0004005801b010e020c1368c6d005a02ac09186d92bc200cc02082968067002c01a8001003609b4041802d18da02ac09195e1007a012c1a383df0732253c15a8033140500b60058035015600f4000801b025600b415240358016025a016d431003f07c40b6401986a2064a005c00103b2064c0058001018a00b400c8193001600049958a2306a20d2c00f9209127e135408f844900be08449ca82b501b6037483f8104803f00640c9800b018a2e14000932b010e020c1a8801f07320ed453f837d056a1d6caed401f8002064c1a8801900160d2c01a801f1446021c0628b8500ba019436c835b265604c41768313052e00e41e884d5120a1124a90871b035e146c039939508f6028c151405d86b60004995816305da00e426a813b08920a5410882028073132c25c810a806b1e941e182c909b20a542238113140d00b60c083a70fa61c3c0e282968033064c137800b083a17dc8fe841f01a203142248e9b05861f2a005c001053a0a640058a230032113c47a818302c5006600082f1003205dc14c8439053a0e641e781932862002c995806f0db20d2c19a847908260dd40168207170a07040258313086e053c18c82ed042a063416792bf0afd00b6000932b02ba0ad40168a02803f288c0fe400b800210e414e83cf0732064ca18834b00720bc420f847926560dd400f800b006a00b408c8110806b024407d825e8017002c06b402d80a2050418c401f82422bac08c80e280330a741e883cf0732054c1a581928003017400a800100321bd4267801f23fa49940fa813d09a20e3c01a80af01a6083c013814d032604a4ae4972b04e6090c09a83eb00de00b4074807901aa56fc15d80bb03662aa438386da806b000402e80190dea134402e8019003e47f400a80010dea133c932838f0805006602e80050326175400085a518d6005400c953302ea034c018812f2b922a7c1aa972b08925484223828b168201b40408407034e0b0414a86230622043c0758a07006901b62d281910362068414a85d704010066000819300ba01dc00285d5069e0cd400a813d053201b40a181d302960544049814d037657240a3801900de05cc3e2881127a2032c0ad8287033a0d7c49b81388033006413740778002064c1a7805d0d9201dc03640818746232c077813480ef2bac07189df184a0284ab58865013101b600285d50b4a00540e18149053207e4073836e80bb000403b86a500da077402e8081041e09cc04380c501a62e140478143036e06740dd86bb15d20b341d68184811f00040ee805d2c5a2fb40e480ec810301dc000869f00ba2fb4352806d03ba007c1078299041606dc1298315250a03243dc40778002017437a406d80021b2457580e3014a229c843405d800201b420f84190036288c109808703fa023c37186a50d4e1a7c02e805f00ee0a544b88081013e3bbc0728407125a07aa03bc0010322034c0a180772e560f0406681ec80bb0a6422781d700ba572a047c06d0002107c00d80870106084c63584d70f4a48240bb80d3052a0454056406d8002023c0ee8479066a056437186a50d4e1a7c05c806d052e4dd4040819b00de19bc511854d082603941e085f902fe050c09c8147057623fa036c69f0d4e1a94371834f01a60a542248077075a5cac068848509aa242c1e0806d045a1324214819503ee03dc0df40b980021a9437181dd08f20cd414c808101b2066c0378a23082617e40bf814302720aec47f81470a8a12d405c419b92ca09ba0acc1dd069e136426b8449241205da047c0010d923ed457580e3014a0fdc419883523661e640ac86a50336023c14b83f50101023e0698295088a0eb451e81e7011d066e0718aeb00021b2414c81e50101056660784d909ae204c2248adb246103b6162820e819b04e427b8146815b03b41d640538286082a020c19713e6078c1114001831e0002010c9dd00ea2b4200fc26d0325000610783570002007c0028021053a034ca99803104fe2a7c3cb91dd015900861ae801f000a17541ab80212a660a540188129153e111c2248b41074100861ae801f000a1754000802103a605240d540218532001400a8357119609fc01383a3022a0b6c26987b9075a07e42a783c906e6) (ReplayFast.packedGroup 5 0x1fdc0c9860f0c2e046c0e68295045e07bc19b8da4800f00140008003055e001c2e984cf09a2066491b81210442284407189130b92235c419886700ae104409f857715a2037c3924007800a0004001801504422844071822b246e00dc368959b031205c441e883901321eb443e82e50a02022c26d812d293a01ec4f7804d0fbe04cc3e54005800e0e0c0008003055e17ec00286910ba6066403480b3057e050c135800f004234ac11d815501f2046c09385c911ae0a5441981ef23665c72002c001000e000c157800904d601ac034800502860dac0928021127e03ca004c00300d6000415789dd03c20c0c34b8acb05f9001e0008003055e001c30b800903320232004c0030345001e0008003055e10ea002c06b00d2050c26b80751b05000e0008afd00020abc00b80150002001c3f18003053a034c0188109021e00140048265029a2a7c224809d11ca2f3c08682eb01fd002600080070006005c14e8031000a034c00a801106b20e8c0a6827f153e47742238449004a16ba002c1db0455000e00b80150002001c3f1800507060e641d283a7079e064c13286170012053406a8a9f0a5a000c0058295088e11249958103031606bc15a96cd01b62394082400b870600141cc83a5074e064c00b83cf001203540008007002a053454f852d000604bc46580270c2e183c132834b05324cac00581830b7a07da005c29901ce058c05488f5022e11e422d83750016041c063864f0f7a00ea005c0fb0186030401f87bd0179000e00b8015000a0534097811d004e0004132834b000e1f8c1f28a11246e038c115808b013207a40058049006e059c1f088d7046e013c208816f10661e54a55813f0006061c07e85690631005e0028001000e005c25180bf09ae1e94918834b02ad005e00283990002001c26c84d7246239d416483c3002e0a5422381130855005e00080070fc600141cc9231078639d446b883d0f6a008c0be80fb0f6e1bc2002c00115fa00041578005002e000414e80d3000e0d7413280272a661e5c54f854f0055005e0008005002e0abc00080d303a2005402a835704ca185c05881d3037a05a412d401780020abc00280150002001c1ae82650c2e009c1d188cb06ae096c07a81150759002e0718a111b860262002c00b27a60012005c0050002001c1cf800b04ca187c1ab9281044a135c15a923102f5002e00281dd00a900160008193000a4dd414b80070c2e183c30f8265017e0d5c26b8cc3277601140b440058002001c0c987e30c2e183c30f8265000a0d5c00584d715964eec1028168801700043f180051cea05ec869800b056a05140b5933702ca057a005c0430fc6))) (q (ReplayFast.packedGroup 3 0x2dc078809b02522a7c46b883d100e003414682bd23ce06e2006c10101f601c422480588017000c00282f704ba01aa002c0010006001401e82af031d002683c822f27d9001e00084170006113c14c863700c100160038015000a000400182af26ea00240c9826b00162b441288935011204dc962400b8002001400380090ba60a740ba9375002a0a5c00182af0bbe088451580d32c8e004c99b80b48013005400193d316a5001e00282970002000c17b85d3032609ac003820d0109001e0cb80690d06014a002c0070002000c1578005033e064c010826a800b0014003800d1766000c0008155019e03e42e488d7106e) (q (ReplayFast.packedGroup 2 0xa94003836700125bd2005c00300020abc005800507be31b4b3f800d1196174c355867d002a0e8c044868106520982006c0010016003400182af000a31b403f83df00d2065c1cc8050801b000c0028001001631b415782ca8017002c0028193002a000c1ef967f077e000415787e304d60e8c013814d014e) (ReplayFast.packedGroup 1 0x2000c1578005001600f4033800700fe0d9c15240078002002c00d8617010e019c00280032cfe00f41578b530732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35145 : (runProg 6 (evenMask 217) (s35145,get4 s35145 0) p35145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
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
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h26 h56 h76 h82 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R (R Z7243 u82 82) u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R Z4684 u56 56),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),(R Z5660 u56 56),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),(R Z6538 u98 98),(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u100 Z174 100),Z3735,(R (R Z7451 u98 98) u118 118),(R u100 Z174 100)⟩,⟨(R u86 Z1052 86),(R Z4856 u56 56),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z5978,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u113 Z2946 113),(R Z6751 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z372,Z4006,(R Z7626 u108 108),Z372⟩,⟨(R u26 Z1306 26),(R Z5049 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6143,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3127 63),Z6959,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4242 u20 20) u56 56),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1499,(R Z5257 u20 20),Z1499,Z1499⟩,⟨Z2479,Z6280,Z2479,Z2479⟩,⟨(R u127 Z3292 127),(R Z7134 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7262 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R Z4722 u56 56),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5742,Z1871,Z1871⟩,⟨Z2695,(R (R Z6563 u98 98) u118 118),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z227 65),Z3771,(R Z7511 u88 88),(R u65 Z227 65)⟩,⟨Z1130,(R (R Z4904 u20 20) u76 76),Z1130,Z1130⟩,⟨(R u102 Z2071 102),Z6019,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u106 Z2997 106),(R Z6805 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4056 u20 20) u76 76),(R Z7679 u108 108),(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5070 u20 20) u56 56),Z1375,Z1375⟩,⟨Z2341,(R Z6185 u82 82),Z2341,Z2341⟩,⟨Z3195,(R (R Z7039 u82 82) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z671,Z4448,Z671,Z671⟩,⟨(R u86 Z1535 86),(R Z5305 u20 20),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2526 113),(R Z6356 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R (R Z7183 u82 82) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R Z7287 u82 82),(R u1 Z44 1)⟩,⟨Z917,(R Z4751 u20 20),Z917,Z917⟩,⟨Z1923,Z5834,Z1923,Z1923⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6614,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u86 Z281 86),Z3854,(R (R Z7530 u88 88) u98 98),(R u86 Z281 86)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z4934 u20 20) u56 56) u76 76),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨Z2121,(R Z6063 u98 98),Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R (R Z6846 u98 98) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4118 u76 76),(R Z7723 u108 108),(R u26 Z471 26)⟩,⟨Z1404,Z5147,Z1404,Z1404⟩,⟨(R u102 Z2376 102),(R Z6211 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3228 u118 118),Z7070,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z707,(R Z4502 u56 56),Z707,Z707⟩,⟨Z1617,(R Z5451 u56 56),Z1617,Z1617⟩,⟨(R u49 Z2543 49),Z6428,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,(R (R Z7206 u82 82) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,Z7352,(R u65 Z118 65)⟩,⟨Z969,(R Z4782 u20 20),Z969,Z969⟩,⟨Z2003,(R Z5869 u56 56),Z2003,Z2003⟩,⟨Z2891,(R Z6695 u118 118),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z334 79),Z3881,(R Z7578 u98 98),(R u79 Z334 79)⟩,⟨(R u26 Z1290 26),(R Z5000 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2193,Z6106,Z2193,Z2193⟩,⟨Z3099,(R Z6911 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z556 79),(R Z4178 u56 56),(R (R Z7762 u98 98) u108 108),(R u79 Z556 79)⟩,⟨Z1452,(R (R Z5219 u20 20) u56 56),Z1452,Z1452⟩,⟨(R u102 Z2394 102),(R Z6232 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3256 127),(R Z7105 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4548,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5604,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),Z6480,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,(R (R Z7225 u82 82) u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3553,(R Z7247 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z757 79),Z4696,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1798 100),Z5694,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2679 100),(R Z6544 u98 98),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u100 Z186 100),Z3745,(R (R Z7491 u88 88) u98 98),(R u100 Z186 100)⟩,⟨(R u86 Z1059 86),(R Z4891 u56 56),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u102 Z2059 102),Z5984,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2955 113),(R Z6755 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z377,Z4028,(R Z7638 u108 108),Z377⟩,⟨(R u26 Z1311 26),(R Z5053 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2304,Z6159,Z2304,Z2304⟩,⟨(R u127 Z3151 127),(R Z6977 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4250 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,(R Z5266 u20 20),Z1504,Z1504⟩,⟨(R Z2503 u108 108),(R Z6288 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3296 127),Z7157,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R Z7271 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z793 79),(R Z4728 u56 56),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),(R Z5747 u56 56),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6568 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3795,(R Z7518 u88 88),(R u65 Z238 65)⟩,⟨Z1154,(R Z4916 u76 76),Z1154,Z1154⟩,⟨Z2083,Z6031,Z2083,Z2083⟩,⟨(R u106 Z3008 106),(R Z6813 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4076 u76 76),(R Z7690 u98 98),(R u65 Z434 65)⟩,⟨Z1387,(R Z5099 u56 56),Z1387,Z1387⟩,⟨Z2345,(R Z6192 u82 82),Z2345,Z2345⟩,⟨Z3200,(R (R Z7043 u82 82) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z689,(R Z4460 u56 56),Z689,Z689⟩,⟨Z1542,(R Z5309 u20 20),Z1542,Z1542⟩,⟨(R u113 Z2530 113),(R (R Z6364 u88 88) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R (R Z7188 u82 82) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R Z7307 u88 88),(R u65 Z66 65)⟩,⟨Z943,Z4757,Z943,Z943⟩,⟨(R u102 Z1965 102),(R Z5854 u56 56),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2820 63),Z6631,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3861,(R (R Z7541 u88 88) u108 108),(R u102 Z288 102)⟩,⟨(R u26 Z1241 26),(R Z4960 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2135,Z6071,Z2135,Z2135⟩,⟨Z3071,(R (R Z6876 u108 108) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z492 106),Z4138,(R Z7740 u98 98),(R u106 Z492 106)⟩,⟨Z1413,Z5181,Z1413,Z1413⟩,⟨(R u102 Z2382 102),(R (R Z6216 u82 82) u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3235 63),(R Z7084 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z712,Z4510,Z712,Z712⟩,⟨Z1629,Z5487,Z1629,Z1629⟩,⟨(R u49 Z2547 49),Z6439,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R (R (R Z7210 u82 82) u88 88) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R (R Z7360 u98 98) u118 118),(R u65 Z129 65)⟩,⟨Z1016,Z4812,Z1016,Z1016⟩,⟨Z2010,Z5890,Z2010,Z2010⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6712 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,Z7585,(R u79 Z343 79)⟩,⟨(R u26 Z1294 26),(R Z5010 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2235,Z6119,Z2235,Z2235⟩,⟨Z3110,(R Z6916 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z579,Z4186,(R Z7767 u98 98),Z579⟩,⟨Z1471,(R Z5236 u20 20),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6244,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z7111,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4628,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5629 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6492,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R Z7229 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R (R Z7251 u82 82) u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),Z4706,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1850 100),(R Z5702 u56 56),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2685 100),(R (R Z6552 u98 98) u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u1 Z199 1),Z3759,(R Z7500 u88 88),(R u1 Z199 1)⟩,⟨Z1069,Z4896,Z1069,Z1069⟩,⟨(R u100 Z2063 100),Z5995,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2965,(R Z6760 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z392,(R Z4038 u56 56),(R Z7645 u98 98),Z392⟩,⟨Z1350,(R Z5058 u20 20),Z1350,Z1350⟩,⟨Z2321,(R Z6172 u82 82),Z2321,Z2321⟩,⟨(R u127 Z3162 127),(R Z6993 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4357 u56 56),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1512 26),(R Z5290 u20 20),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2510 49),Z6304,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3300 127),(R Z7172 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R Z7275 u82 82),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4738 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1900 102),(R Z5751 u56 56),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2739 113),(R Z6584 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z249,Z3810,(R (R Z7522 u88 88) u98 98),Z249⟩,⟨(R Z1176 u88 88),(R Z4920 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2108 u42 42),Z6038,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),Z6822,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4098 u76 76),(R (R Z7695 u98 98) u118 118),(R u65 Z446 65)⟩,⟨Z1392,(R Z5124 u56 56),Z1392,Z1392⟩,⟨Z2352,(R Z6198 u82 82),Z2352,Z2352⟩,⟨Z3210,(R (R Z7048 u82 82) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z695,Z4470,Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5431,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6408,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z7195 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R Z7316 u88 88),(R u1 Z92 1)⟩,⟨Z951,Z4766,Z951,Z951⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5860 u56 56),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u127 Z2840 127),(R Z6656 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3868,(R (R Z7560 u88 88) u108 108),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1277,(R Z4980 u76 76),Z1277,Z1277⟩,⟨(R u106 Z2181 106),(R Z6083 u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3087,(R Z6891 u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z518 15),Z4148,(R (R Z7749 u98 98) u108 108),(R u15 Z518 15)⟩,⟨Z1438,Z5188,Z1438,Z1438⟩,⟨(R u106 Z2386 106),(R Z6222 u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3248 127),(R Z7092 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z716,Z4532,Z716,Z716⟩,⟨Z1645,Z5498,Z1645,Z1645⟩,⟨(R u49 Z2551 49),(R Z6454 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,(R (R Z7214 u82 82) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z146,Z3716,(R (R Z7401 u88 88) u98 98),Z146⟩,⟨(R Z1021 u88 88),Z4836,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2025,Z5955,Z2025,Z2025⟩,⟨Z2912,Z6727,Z2912,Z2912⟩⟩,⟨⟨Z353,(R Z3963 u56 56),(R (R Z7592 u98 98) u108 108),Z353⟩,⟨(R u26 Z1298 26),(R Z5034 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2240 u108 108),Z6124,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3119,(R Z6946 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z585,(R Z4206 u20 20),Z7829,Z585⟩,⟨Z1481,(R Z5245 u20 20),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6256 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z7121,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z744 79),(R Z4640 u56 56),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5643,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2633 113),Z6500,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R (R Z7233 u82 82) u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R (R (R Z7255 u82 82) u98 98) u118 118),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),Z4716,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),(R Z5706 u56 56),(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R u100 Z2690 100),(R Z6558 u98 98),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,(R Z7505 u88 88),(R u1 Z213 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z4900,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6007,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u26 Z2983 26),(R Z6793 u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R Z404 u88 88),Z4048,(R Z7649 u98 98),(R Z404 u88 88)⟩,⟨Z1366,(R Z5065 u20 20),Z1366,Z1366⟩,⟨Z2331,(R (R Z6178 u82 82) u88 88),Z2331,Z2331⟩,⟨(R u127 Z3166 127),(R Z6998 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4364,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1528 86),(R Z5301 u20 20),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2518 49),Z6316,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z7177 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R (R Z7283 u82 82) u108 108),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4747 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1907 102),Z5828,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2750 u118 118),Z6600,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3817,(R (R (R Z7526 u88 88) u98 98) u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨Z1181,(R (R Z4926 u20 20) u76 76),Z1181,Z1181⟩,⟨(R u106 Z2113 106),Z6051,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3050 127),Z6838,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4108 u76 76),(R Z7713 u108 108),(R u65 Z452 65)⟩,⟨(R u26 Z1397 26),Z5137,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6204 u82 82),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3222,(R Z7054 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z703,Z4492,Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5440 u56 56),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6416,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,(R (R Z7202 u82 82) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R Z7322 u98 98),(R u1 Z104 1)⟩,⟨Z964,(R Z4773 u20 20),Z964,Z964⟩,⟨Z1978,Z5864,Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R Z6679 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3876,(R Z7573 u108 108),(R u15 Z309 15)⟩,⟨(R Z1285 u90 90),(R Z4990 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6095 u118 118),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3094,(R Z6905 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z531 15),Z4168,(R (R Z7754 u98 98) u108 108),(R u15 Z531 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5192,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2390,(R (R Z6227 u82 82) u118 118),Z2390,Z2390⟩,⟨(R u127 Z3252 127),(R Z7097 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z722,Z4540,Z722,Z722⟩,⟨(R Z1654 u88 88),Z5505,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2595 49),Z6468,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,(R Z7219 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3725,(R Z7445 u98 98),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1045 u22 22),(R Z4846 u56 56),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2030,(R Z5963 u82 82),Z2030,Z2030⟩,⟨(R u49 Z2926 49),(R Z6738 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z363,(R Z3982 u20 20),(R Z7596 u98 98),Z363⟩,⟨(R u26 Z1302 26),(R Z5045 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2252,(R Z6132 u98 98),Z2252,Z2252⟩,⟨(R Z3123 u108 108),(R (R Z6954 u88 88) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z589,(R Z4224 u20 20),Z589,Z589⟩,⟨Z1494,(R Z5253 u20 20),Z1494,Z1494⟩,⟨Z2471,Z6267,Z2471,Z2471⟩,⟨(R u63 Z3270 63),(R Z7128 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4676,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z5649,Z1765,Z1765⟩,⟨Z2645,(R Z6534 u98 98),Z2645,Z2645⟩,⟨Z3519,(R Z7237 u82 82),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R Z7244 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),Z4688,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1791,Z5662,Z1791,Z1791⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6539 u98 98),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z177 100),Z3739,(R (R Z7481 u108 108) u118 118),(R u100 Z177 100)⟩,⟨(R u86 Z1053 86),Z4857,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z5979,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u113 Z2947 113),(R Z6752 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z373,Z4008,Z7631,Z373⟩,⟨(R u26 Z1307 26),(R Z5050 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2295,Z6147,Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R Z6961 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4244 u20 20) u56 56),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,(R Z5262 u20 20),Z1500,Z1500⟩,⟨Z2496,Z6282,Z2496,Z2496⟩,⟨(R u127 Z3293 127),(R (R Z7135 u98 98) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7265 u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R Z4723 u56 56),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1886,Z5743,Z1886,Z1886⟩,⟨Z2700,(R (R Z6564 u98 98) u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R (R Z7512 u88 88) u98 98),(R u65 Z232 65)⟩,⟨Z1133,(R Z4908 u76 76),Z1133,Z1133⟩,⟨(R u102 Z2072 102),(R Z6023 u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3002,Z6806,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),(R Z4064 u76 76),(R Z7681 u108 108),(R u1 Z415 1)⟩,⟨Z1376,(R Z5071 u20 20),Z1376,Z1376⟩,⟨Z2342,(R Z6186 u82 82),Z2342,Z2342⟩,⟨Z3196,(R Z7040 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z676,Z4454,Z676,Z676⟩,⟨Z1536,(R Z5306 u20 20),Z1536,Z1536⟩,⟨(R u113 Z2527 113),(R (R Z6361 u88 88) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R Z7185 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R (R Z7290 u82 82) u118 118),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z4753,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1952 102),(R Z5835 u56 56),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6615,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3858,(R Z7535 u88 88),(R u102 Z282 102)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R Z4935 u20 20) u76 76),(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨Z2122,(R Z6064 u98 98),Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R Z6847 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4120 u76 76),(R Z7726 u108 108),(R u26 Z473 26)⟩,⟨(R u26 Z1406 26),Z5168,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6212 u82 82),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R Z3229 u118 118),(R Z7072 u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z708,(R Z4504 u56 56),Z708,Z708⟩,⟨Z1624,(R Z5461 u56 56),Z1624,Z1624⟩,⟨(R u49 Z2544 49),(R Z6430 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,(R (R Z7207 u82 82) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R Z7355 u98 98),(R u65 Z126 65)⟩,⟨Z1004,(R Z4783 u20 20),Z1004,Z1004⟩,⟨Z2004,(R Z5870 u56 56),Z2004,Z2004⟩,⟨Z2902,(R Z6702 u118 118),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z335 79),Z3882,Z7581,(R u79 Z335 79)⟩,⟨(R u26 Z1291 26),(R Z5001 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2198,Z6107,Z2198,Z2198⟩,⟨Z3101,(R (R Z6912 u82 82) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z557 79),(R Z4180 u56 56),(R Z7763 u98 98),(R u79 Z557 79)⟩,⟨Z1468,(R Z5220 u20 20),Z1468,Z1468⟩,⟨Z2401,Z6234,Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z7106,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4550,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5605 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),Z6482,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,(R Z7226 u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R (R Z7248 u82 82) u98 98),(R u1 Z8 1)⟩,⟨Z758,(R Z4698 u56 56),Z758,Z758⟩,⟨(R u100 Z1799 100),(R Z5695 u56 56),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2681 100),(R Z6547 u98 98),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R Z188 u76 76),Z3746,(R Z7494 u88 88),(R Z188 u76 76)⟩,⟨Z1063,Z4892,Z1063,Z1063⟩,⟨(R u102 Z2060 102),(R Z5990 u98 98),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2956 113),(R Z6757 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z378,Z4030,Z7642,Z378⟩,⟨Z1341,(R (R Z5054 u56 56) u76 76),Z1341,Z1341⟩,⟨Z2313,(R Z6164 u118 118),Z2313,Z2313⟩,⟨(R u127 Z3152 127),Z6981,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z643,(R Z4252 u20 20),Z643,Z643⟩,⟨(R u26 Z1506 26),(R Z5267 u20 20),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2504,Z6290,Z2504,Z2504⟩,⟨(R u127 Z3297 127),(R Z7164 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R Z7272 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z794 79),Z4730,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),Z5748,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),Z6572,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3797,(R Z7519 u88 88),(R u65 Z239 65)⟩,⟨Z1167,(R Z4917 u76 76),Z1167,Z1167⟩,⟨(R Z2104 u42 42),(R Z6034 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3013 u90 90),Z6817,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4078 u76 76),(R (R Z7692 u98 98) u108 108),(R u65 Z437 65)⟩,⟨Z1388,Z5101,Z1388,Z1388⟩,⟨Z2347,(R (R Z6194 u82 82) u98 98),Z2347,Z2347⟩,⟨Z3201,(R Z7044 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z692,Z4464,Z692,Z692⟩,⟨(R u86 Z1546 86),(R (R Z5310 u20 20) u56 56),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2531 113),(R Z6372 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z7190 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3661,(R Z7308 u88 88),(R (R Z87 u82 82) u98 98)⟩,⟨Z948,Z4763,Z948,Z948⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z5855,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u63 Z2826 63),Z6639,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3863,(R Z7548 u88 88),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1261,(R Z4962 u76 76),Z1261,Z1261⟩,⟨(R u106 Z2168 106),Z6075,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3083,(R Z6877 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u106 Z503 106),Z4140,(R (R Z7743 u98 98) u108 108),(R u106 Z503 106)⟩,⟨Z1425,(R Z5184 u56 56),Z1425,Z1425⟩,⟨(R u102 Z2383 102),(R Z6218 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3237 63),(R (R Z7085 u88 88) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z713,Z4512,Z713,Z713⟩,⟨Z1630,Z5495,Z1630,Z1630⟩,⟨(R u49 Z2548 49),(R Z6444 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,(R (R Z7211 u82 82) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R Z7361 u98 98),(R u65 Z130 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4827,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2016,Z5902,Z2016,Z2016⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6714 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3903,Z7587,(R u79 Z344 79)⟩,⟨(R u26 Z1295 26),(R Z5011 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2236 u108 108),Z6120,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3112,(R Z6922 u98 98),Z3112,Z3112⟩⟩,⟨⟨Z580,Z4188,(R (R Z7768 u98 98) u118 118),Z580⟩,⟨Z1478,(R Z5241 u20 20),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6246,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7116 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4634,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5639,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6494 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3495,(R Z7230 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R (R (R Z7252 u82 82) u98 98) u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z4710 u56 56),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1851 100),Z5703,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2687 100),(R Z6555 u98 98),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R Z7501 u88 88),(R u1 Z200 1)⟩,⟨Z1075,Z4897,Z1075,Z1075⟩,⟨Z2064,Z5996,Z2064,Z2064⟩,⟨Z2966,(R Z6761 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R Z400 u88 88),(R Z4040 u56 56),(R Z7646 u98 98),(R Z400 u88 88)⟩,⟨Z1362,(R Z5060 u20 20),Z1362,Z1362⟩,⟨Z2326,(R Z6174 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R Z6994 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4358 u56 56),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1513 26),(R Z5298 u20 20),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2511 49),(R Z6310 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3316,(R (R Z7174 u82 82) u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R (R Z7276 u82 82) u118 118),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4739 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1901 102),Z5823,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2743 113),Z6591,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3811,(R (R Z7523 u88 88) u98 98),Z258⟩,⟨(R Z1177 u88 88),(R (R Z4922 u20 20) u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2109,Z6039,Z2109,Z2109⟩,⟨(R u63 Z3037 63),Z6828,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4100 u76 76),(R Z7696 u98 98),(R u65 Z447 65)⟩,⟨Z1393,Z5127,Z1393,Z1393⟩,⟨Z2358,(R Z6199 u82 82),Z2358,Z2358⟩,⟨Z3213,(R Z7050 u82 82),Z3213,Z3213⟩⟩,⟨⟨Z696,Z4472,Z696,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5432,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6410 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R (R Z7197 u82 82) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R Z7317 u88 88),(R u1 Z101 1)⟩,⟨Z952,Z4767,Z952,Z952⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R Z5861 u56 56),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u127 Z2841 127),Z6663,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3873,Z7567,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1280,(R Z4987 u76 76),Z1280,Z1280⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6084 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3088,(R Z6901 u82 82),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z519 15),Z4158,(R Z7751 u98 98),(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5189,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u106 Z2387 106),(R Z6223 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3249 127),(R Z7094 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z717,Z4534,Z717,Z717⟩,⟨Z1648,(R Z5500 u56 56),Z1648,Z1648⟩,⟨(R u113 Z2569 113),(R Z6456 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,(R Z7215 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z152,Z3719,(R (R Z7406 u88 88) u108 108),Z152⟩,⟨(R (R Z1022 u82 82) u88 88),Z4837,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2027,Z5959,Z2027,Z2027⟩,⟨(R u49 Z2914 49),(R Z6731 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z356,Z3971,(R Z7593 u98 98),Z356⟩,⟨(R u26 Z1299 26),(R Z5042 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2241,Z6128,Z2241,Z2241⟩,⟨(R Z3120 u108 108),(R Z6947 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z586,(R Z4208 u20 20),(R Z7832 u118 118),Z586⟩,⟨Z1482,(R Z5246 u20 20),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6260,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7123 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4644,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5644 u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),Z6512,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,(R Z7234 u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R (R Z7256 u82 82) u98 98),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z4718,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z5728,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨Z2691,(R Z6559 u98 98),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R (R Z7507 u88 88) u108 108),(R u65 Z221 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4901 u56 56),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6008,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R Z2986 u42 42),(R Z6794 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4050 u76 76),(R (R Z7650 u98 98) u118 118),(R Z405 u88 88)⟩,⟨Z1369,(R Z5067 u20 20),Z1369,Z1369⟩,⟨Z2338,(R Z6182 u82 82),Z2338,Z2338⟩,⟨Z3175,(R (R Z6999 u98 98) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),Z4424,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1529,(R Z5302 u20 20),Z1529,Z1529⟩,⟨(R u49 Z2519 49),(R Z6352 u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3321,(R (R Z7178 u82 82) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R (R Z7284 u82 82) u108 108),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4748 u56 56) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z5829 u56 56),Z1911,Z1911⟩,⟨(R (R Z2774 u38 38) u56 56),Z6603,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3823,(R (R Z7527 u88 88) u98 98),(R (R Z273 u22 22) u38 38)⟩,⟨Z1190,(R (R Z4929 u20 20) u76 76),Z1190,Z1190⟩,⟨(R u106 Z2115 106),Z6052,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3051 127),(R Z6841 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,(R (R Z4110 u56 56) u76 76),Z7714,Z455⟩,⟨(R u26 Z1398 26),Z5143,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2371 u42 42),(R Z6206 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3224 u118 118),Z7056,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z704,Z4496,Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5441,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),Z6420,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,(R (R Z7203 u82 82) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,Z7325,(R u65 Z115 65)⟩,⟨Z965,(R Z4778 u20 20),Z965,Z965⟩,⟨Z1989,(R Z5866 u56 56),Z1989,Z1989⟩,⟨(R u127 Z2850 127),(R (R Z6683 u108 108) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,Z7574,(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),(R Z4996 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2189,Z6098,Z2189,Z2189⟩,⟨Z3095,(R (R Z6907 u82 82) u98 98),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z550 79),Z4170,(R (R Z7759 u98 98) u108 108),(R u79 Z550 79)⟩,⟨(R Z1445 u76 76),(R Z5209 u20 20),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6228 u82 82) u118 118),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3253 127),Z7100,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z723,(R Z4542 u56 56),Z723,Z723⟩,⟨Z1655,(R Z5506 u56 56),Z1655,Z1655⟩,⟨(R u49 Z2597 49),Z6472,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z7220 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3726,(R Z7446 u98 98),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1046 u22 22),Z4847,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2039,(R Z5964 u82 82),Z2039,Z2039⟩,⟨(R u49 Z2932 49),Z6747,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z365,(R Z3984 u20 20),Z7615,Z365⟩,⟨(R u26 Z1303 26),(R Z5046 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2261,Z6135,Z2261,Z2261⟩,⟨Z3124,(R Z6955 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z590,(R Z4230 u20 20),Z590,Z590⟩,⟨Z1495,(R Z5254 u20 20),Z1495,Z1495⟩,⟨Z2475,Z6268,Z2475,Z2475⟩,⟨(R u63 Z3271 63),(R Z7129 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4678,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),(R Z5650 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,(R Z6535 u98 98),Z2647,Z2647⟩,⟨Z3524,(R (R Z7238 u82 82) u98 98),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R Z7245 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),Z4692,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1796 100),Z5683,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),(R Z6540 u98 98),(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u100 Z180 100),Z3741,(R Z7489 u88 88),(R u100 Z180 100)⟩,⟨(R u86 Z1057 86),Z4858,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z5980,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u113 Z2952 113),(R Z6753 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z374,Z4018,(R Z7632 u118 118),Z374⟩,⟨(R u26 Z1308 26),(R (R Z5051 u56 56) u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2300,Z6148,Z2300,Z2300⟩,⟨(R u63 Z3136 63),(R Z6972 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4246 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1501 26),(R Z5264 u20 20),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2501 u108 108),Z6283,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3294 127),(R Z7136 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R (R Z7267 u82 82) u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R Z4724 u56 56),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),(R Z5744 u56 56),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2701 49),(R Z6566 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R Z7513 u88 88),(R u65 Z233 65)⟩,⟨Z1136,(R Z4910 u76 76),Z1136,Z1136⟩,⟨(R u100 Z2073 100),Z6026,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u106 Z3003 106),(R Z6808 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4072 u76 76),Z7684,(R u1 Z424 1)⟩,⟨Z1381,(R Z5072 u20 20),Z1381,Z1381⟩,⟨Z2343,(R Z6188 u82 82),Z2343,Z2343⟩,⟨Z3197,(R Z7041 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z682,Z4456,Z682,Z682⟩,⟨(R u86 Z1540 86),(R (R Z5307 u20 20) u56 56),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2528 113),(R (R Z6362 u88 88) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,(R (R Z7186 u82 82) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R Z7291 u82 82),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4755,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1954 102),(R Z5836 u56 56),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6623 u118 118),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3859,(R Z7536 u88 88),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1235,(R (R Z4936 u20 20) u76 76),Z1235,Z1235⟩,⟨Z2125,Z6067,Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z6855,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4122 u20 20),(R Z7734 u98 98),(R u26 Z476 26)⟩,⟨(R u26 Z1407 26),(R Z5169 u56 56),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u106 Z2380 106),(R (R Z6214 u82 82) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3232 63),(R Z7082 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z709,Z4506,Z709,Z709⟩,⟨Z1627,Z5463,Z1627,Z1627⟩,⟨(R u49 Z2545 49),(R Z6432 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3432,(R (R Z7208 u82 82) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R (R Z7357 u98 98) u108 108),(R u65 Z127 65)⟩,⟨Z1005,Z4809,Z1005,Z1005⟩,⟨Z2007,Z5871,Z2007,Z2007⟩,⟨(R Z2906 u118 118),(R Z6703 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3883,(R Z7583 u108 108),(R u79 Z340 79)⟩,⟨(R u26 Z1292 26),(R Z5008 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2199,Z6108,Z2199,Z2199⟩,⟨Z3106,(R Z6914 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R Z562 u76 76),Z4182,(R Z7765 u98 98),(R Z562 u76 76)⟩,⟨Z1469,(R Z5221 u20 20),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6236,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),Z7107,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4552,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5606,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6483,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R Z7227 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R (R Z7249 u82 82) u98 98),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R Z4700 u56 56),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1800 100),Z5696,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2682,(R Z6548 u98 98),Z2682,Z2682⟩⟩,⟨⟨Z194,Z3756,(R (R Z7496 u88 88) u108 108),Z194⟩,⟨Z1064,Z4894,Z1064,Z1064⟩,⟨(R u100 Z2061 100),(R Z5991 u98 98),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u113 Z2958 113),(R Z6758 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z380,Z4034,(R Z7643 u98 98),Z380⟩,⟨Z1343,(R (R Z5055 u56 56) u76 76),Z1343,Z1343⟩,⟨Z2318,Z6168,Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z6991,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4328,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1507 26),(R Z5288 u20 20),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2505 u108 108),Z6292,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3298 127),(R Z7166 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R (R Z7273 u82 82) u108 108),(R u65 Z34 65)⟩,⟨(R Z810 u76 76),(R Z4733 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1897,Z5749,Z1897,Z1897⟩,⟨(R u49 Z2719 49),Z6575,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z244,Z3799,(R (R Z7520 u88 88) u118 118),Z244⟩,⟨Z1168,(R (R Z4918 u56 56) u76 76),Z1168,Z1168⟩,⟨(R Z2105 u42 42),(R Z6035 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3018,Z6818,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),(R Z4080 u76 76),(R Z7693 u98 98),(R u65 Z440 65)⟩,⟨Z1389,Z5116,Z1389,Z1389⟩,⟨Z2348,(R (R Z6195 u82 82) u98 98),Z2348,Z2348⟩,⟨Z3203,(R Z7045 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z693,Z4466,Z693,Z693⟩,⟨(R Z1549 u90 90),(R (R Z5311 u20 20) u56 56),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2532 113),Z6402,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R (R Z7192 u82 82) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3663,(R Z7309 u88 88),Z88⟩,⟨Z949,Z4764,Z949,Z949⟩,⟨(R u102 (R Z1972 u98 98) 102),(R Z5857 u56 56),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u127 Z2834 127),Z6643,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3864,(R Z7551 u88 88),(R u86 Z290 86)⟩,⟨Z1273,(R (R Z4963 u56 56) u76 76),Z1273,Z1273⟩,⟨(R u106 Z2169 106),Z6079,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3085,(R Z6884 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4142,(R Z7745 u98 98),(R (R Z506 u76 76) u90 90)⟩,⟨Z1427,Z5185,Z1427,Z1427⟩,⟨Z2384,(R Z6219 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3239 63),(R Z7088 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z714,Z4522,Z714,Z714⟩,⟨Z1631,(R Z5496 u56 56),Z1631,Z1631⟩,⟨(R u49 Z2549 49),Z6448,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3445,(R (R Z7212 u82 82) u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z139,Z3704,(R (R Z7390 u108 108) u118 118),Z139⟩,⟨(R (R Z1018 u82 82) u88 88),Z4834,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2022,Z5907,Z2022,Z2022⟩,⟨(R Z2910 u88 88),Z6719,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3931,(R Z7588 u98 98),(R u79 Z346 79)⟩,⟨(R u26 Z1296 26),(R Z5032 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2237 u108 108),Z6122,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3115,(R Z6932 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z581,(R Z4194 u20 20),(R (R Z7825 u108 108) u118 118),Z581⟩,⟨Z1479,(R Z5243 u20 20),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6248,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3262 127),Z7117,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4636,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5640 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6495 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3496,(R Z7231 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R (R Z7253 u82 82) u98 98),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4712 u56 56),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1854 100),Z5704,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2688,(R Z6556 u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z201 1),Z3761,(R (R Z7502 u88 88) u98 98),(R u1 Z201 1)⟩,⟨(R u86 Z1110 86),(R Z4898 u56 56),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2065,Z5999,Z2065,Z2065⟩,⟨(R u26 Z2972 26),(R (R Z6762 u82 82) u118 118),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z402 u88 88),Z4044,(R (R Z7647 u98 98) u108 108),(R Z402 u88 88)⟩,⟨Z1363,(R Z5061 u20 20),Z1363,Z1363⟩,⟨Z2328,(R Z6176 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R Z6995 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4359 u56 56),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,(R Z5299 u20 20),Z1516,Z1516⟩,⟨(R u49 Z2514 49),(R Z6311 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7175 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R Z7277 u82 82),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4740 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1905 102),Z5824,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2744 113),(R Z6595 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3813,(R (R Z7524 u88 88) u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z4924 u20 20) u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2110 106),Z6040,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),(R Z6829 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4104 u76 76),Z7701,(R u65 Z449 65)⟩,⟨Z1394,Z5134,Z1394,Z1394⟩,⟨Z2364,(R Z6200 u82 82),Z2364,Z2364⟩,⟨Z3216,(R (R Z7051 u82 82) u118 118),Z3216,Z3216⟩⟩,⟨⟨Z697,Z4482,Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5438,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6411 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R Z7199 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3682,(R (R Z7318 u88 88) u118 118),(R u1 Z102 1)⟩,⟨Z960,(R Z4771 u20 20),Z960,Z960⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),Z5862,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u127 Z2846 127),(R Z6668 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3874,(R Z7568 u98 98),Z300⟩,⟨(R Z1282 u90 90),(R (R Z4988 u56 56) u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6087,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3091,(R (R Z6903 u82 82) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z524 15),Z4160,(R (R Z7752 u98 98) u118 118),(R u15 Z524 15)⟩,⟨(R Z1442 u90 90),(R Z5190 u56 56),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u102 Z2388 102),(R Z6224 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3250 127),Z7095,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z719,Z4536,Z719,Z719⟩,⟨Z1651,(R Z5503 u56 56),Z1651,Z1651⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),Z6460,(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3456,(R Z7216 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3722,(R Z7413 u98 98),(R Z162 u20 20)⟩,⟨Z1023,Z4838,Z1023,Z1023⟩,⟨Z2028,Z5960,Z2028,Z2028⟩,⟨(R u49 Z2920 49),Z6735,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z357,Z3978,(R Z7594 u98 98),Z357⟩,⟨(R u26 Z1300 26),(R Z5043 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2248,(R Z6130 u98 98),Z2248,Z2248⟩,⟨(R Z3121 u108 108),(R Z6948 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z587,(R Z4210 u20 20),(R (R Z7846 u108 108) u118 118),Z587⟩,⟨Z1483,(R Z5247 u20 20),Z1483,Z1483⟩,⟨Z2454,Z6262,Z2454,Z2454⟩,⟨(R u63 Z3267 63),Z7125,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4646,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5647 u56 56),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2635 113),(R Z6516 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,(R Z7235 u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7258 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),Z4720,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z5729 u56 56),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u100 Z2692 100),(R Z6560 u98 98),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R Z7509 u88 88),(R u65 Z225 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4902 u56 56),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6012 u108 108),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z2992,(R (R Z6796 u88 88) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z406,(R Z4052 u76 76),(R Z7651 u98 98),Z406⟩,⟨Z1370,(R Z5068 u20 20),Z1370,Z1370⟩,⟨Z2339,(R Z6183 u82 82),Z2339,Z2339⟩,⟨Z3177,(R Z7000 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),Z4428,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1530,(R Z5303 u20 20),Z1530,Z1530⟩,⟨(R u49 Z2524 49),(R Z6353 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,(R Z7179 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4749 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R Z5832 u56 56),Z1912,Z1912⟩,⟨(R (R Z2775 u22 22) u56 56),Z6608,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨Z275,Z3830,(R (R Z7528 u88 88) u98 98),Z275⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z4931 u20 20) u76 76),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u106 Z2116 106),Z6056,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3056 127),(R (R Z6843 u98 98) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,(R (R Z4112 u56 56) u76 76),(R Z7716 u118 118),Z459⟩,⟨Z1400,Z5144,Z1400,Z1400⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6207 u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3225 u118 118),(R Z7058 u98 98),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z705,Z4498,Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5442,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z6423,Z2541,Z2541⟩,⟨Z3395,(R (R Z7204 u82 82) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R Z7333 u98 98),(R u65 Z116 65)⟩,⟨Z966,(R Z4780 u20 20),Z966,Z966⟩,⟨Z2001,(R Z5867 u56 56),Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R (R Z6684 u108 108) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R Z7576 u118 118),(R u79 Z328 79)⟩,⟨Z1287,(R Z4998 u76 76),Z1287,Z1287⟩,⟨Z2191,(R Z6102 u82 82),Z2191,Z2191⟩,⟨Z3096,(R Z6908 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z551 79),Z4174,(R (R Z7760 u98 98) u108 108),(R u79 Z551 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5210 u20 20),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6230 u82 82),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3254 127),(R Z7102 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4544 u56 56),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1656 u88 88),(R Z5507 u56 56),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2598 49),(R Z6474 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R (R Z7222 u82 82) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3729,(R (R Z7448 u98 98) u108 108),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1048 u22 22),Z4848,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z5968,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u113 Z2940 113),(R Z6748 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,Z4000,Z7617,Z366⟩,⟨(R u26 Z1304 26),(R Z5047 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6136,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3125 63),(R (R Z6957 u88 88) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z591,(R Z4232 u20 20),Z591,Z591⟩,⟨Z1496,(R (R Z5255 u20 20) u56 56),Z1496,Z1496⟩,⟨Z2477,Z6272,Z2477,Z2477⟩,⟨(R u63 Z3274 63),(R Z7130 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4680,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),(R Z5651 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6536 u98 98),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3536,(R Z7240 u82 82),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3551,(R (R Z7246 u82 82) u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z755 79),Z4694,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1797 100),(R Z5684 u56 56),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),(R Z6543 u98 98),(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u100 Z183 100),Z3742,(R Z7490 u88 88),(R u100 Z183 100)⟩,⟨(R u86 Z1058 86),Z4890,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u102 Z2058 102),Z5982,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2953 113),(R (R Z6754 u82 82) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,Z4026,(R Z7633 u98 98),Z375⟩,⟨(R u26 Z1310 26),(R Z5052 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2303,(R Z6152 u108 108),Z2303,Z2303⟩,⟨(R u63 Z3140 63),Z6975,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4248 u20 20),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1503,(R (R Z5265 u20 20) u56 56),Z1503,Z1503⟩,⟨(R Z2502 u108 108),Z6284,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3295 127),(R Z7153 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7269 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z792 79),(R Z4726 u56 56),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),Z5746,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6567 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R Z7515 u88 88),(R u65 Z237 65)⟩,⟨Z1153,(R Z4915 u76 76),Z1153,Z1153⟩,⟨(R u100 Z2074 100),Z6028,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u106 Z3005 106),Z6809,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4074 u76 76),(R Z7688 u98 98),(R u1 Z426 1)⟩,⟨Z1382,Z5098,Z1382,Z1382⟩,⟨Z2344,(R Z6190 u82 82),Z2344,Z2344⟩,⟨Z3199,(R Z7042 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z686,(R Z4458 u56 56),Z686,Z686⟩,⟨(R u86 Z1541 86),(R Z5308 u20 20),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2529 113),(R (R Z6363 u88 88) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R Z7187 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R (R Z7292 u82 82) u118 118),(R u65 Z63 65)⟩,⟨(R Z941 u20 20),Z4756,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1959 102),Z5853,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2806,Z6628,Z2806,Z2806⟩⟩,⟨⟨(R u86 Z285 86),Z3860,(R Z7538 u88 88),(R u86 Z285 86)⟩,⟨(R u26 Z1236 26),(R Z4953 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2128,Z6068,Z2128,Z2128⟩,⟨Z3068,Z6865,Z3068,Z3068⟩⟩,⟨⟨(R Z481 u42 42),(R Z4124 u20 20),(R (R Z7736 u98 98) u108 108),(R Z481 u42 42)⟩,⟨(R u26 Z1410 26),(R Z5180 u56 56),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u106 Z2381 106),(R (R Z6215 u82 82) u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3233 63),(R Z7083 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z711,Z4508,Z711,Z711⟩,⟨Z1628,(R Z5485 u56 56),Z1628,Z1628⟩,⟨(R u49 Z2546 49),Z6438,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3433,(R (R Z7209 u82 82) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R Z7359 u98 98),(R u65 Z128 65)⟩,⟨Z1006,(R Z4810 u56 56),Z1006,Z1006⟩,⟨Z2009,(R Z5872 u56 56),Z2009,Z2009⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6710 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,Z7584,(R u79 Z341 79)⟩,⟨(R u26 Z1293 26),(R (R Z5009 u56 56) u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2214,Z6118,Z2214,Z2214⟩,⟨Z3108,(R (R Z6915 u82 82) u118 118),Z3108,Z3108⟩⟩,⟨⟨Z574,Z4184,(R (R Z7766 u98 98) u118 118),Z574⟩,⟨Z1470,(R Z5235 u20 20),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6242,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7108 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4626,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5628,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6488 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R (R Z7228 u82 82) u98 98),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R (R Z7250 u82 82) u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4704,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R Z5699 u56 56),Z1817,Z1817⟩,⟨(R u100 Z2683 100),(R (R Z6551 u98 98) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R Z7498 u88 88),(R u1 Z195 1)⟩,⟨Z1065,(R Z4895 u56 56),Z1065,Z1065⟩,⟨(R u100 Z2062 100),(R Z5992 u98 98),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2961,(R (R Z6759 u82 82) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z390,Z4036,(R Z7644 u98 98),Z390⟩,⟨Z1349,(R Z5056 u76 76),Z1349,Z1349⟩,⟨Z2319,(R Z6170 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3154 127),(R Z6992 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4348,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R (R Z5289 u20 20) u56 56),Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z6300,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),Z7171,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R Z7274 u82 82),Z35⟩,⟨Z811,(R (R Z4734 u20 20) u76 76),Z811,Z811⟩,⟨(R u102 Z1899 102),(R Z5750 u56 56),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2738 113),Z6579,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3800,(R Z7521 u88 88),Z247⟩,⟨Z1171,(R Z4919 u76 76),Z1171,Z1171⟩,⟨(R Z2107 u42 42),(R Z6036 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6819 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4092 u76 76),(R Z7694 u98 98),(R u65 Z441 65)⟩,⟨Z1390,Z5123,Z1390,Z1390⟩,⟨Z2351,(R (R Z6196 u82 82) u98 98),Z2351,Z2351⟩,⟨Z3209,(R Z7046 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z694,Z4468,Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5312 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z6404,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R Z7194 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R (R Z7310 u88 88) u98 98),(R u1 Z91 1)⟩,⟨Z950,(R Z4765 u56 56),Z950,Z950⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z5859,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u127 Z2837 127),(R Z6647 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3866,(R (R Z7558 u88 88) u108 108),(R u102 Z291 102)⟩,⟨Z1274,(R Z4964 u76 76),Z1274,Z1274⟩,⟨(R u106 Z2172 106),Z6080,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3086,(R Z6887 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z512,Z4146,(R Z7748 u98 98),Z512⟩,⟨Z1429,(R Z5187 u56 56),Z1429,Z1429⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6220 u82 82),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3247 63),(R (R Z7090 u88 88) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z715,Z4524,Z715,Z715⟩,⟨Z1644,Z5497,Z1644,Z1644⟩,⟨(R u49 Z2550 49),Z6452,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3706,(R Z7398 u88 88),Z141⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4835 u56 56),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2024,Z5954,Z2024,Z2024⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6721 u98 98),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z349,Z3959,(R Z7590 u98 98),Z349⟩,⟨(R u26 Z1297 26),(R (R Z5033 u56 56) u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2238 u108 108),Z6123,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3118 u108 108),(R Z6936 u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z583,(R Z4202 u20 20),(R Z7828 u118 118),Z583⟩,⟨Z1480,(R (R Z5244 u20 20) u56 56),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6250,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7118 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4638 u56 56),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5642,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2632 113),(R Z6496 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R Z7232 u82 82),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R (R Z7254 u82 82) u98 98),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),Z4714,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1863 100),(R Z5705 u56 56),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2689 100),(R Z6557 u98 98),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3762,(R Z7503 u88 88),(R u1 Z212 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z4899,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2066,Z6003,Z2066,Z2066⟩,⟨(R u26 Z2978 26),(R Z6763 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z403 u88 88),Z4046,(R Z7648 u98 98),(R Z403 u88 88)⟩,⟨Z1364,(R Z5062 u20 20),Z1364,Z1364⟩,⟨Z2329,(R (R Z6177 u82 82) u88 88),Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R (R Z6996 u98 98) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4360 u56 56),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1519 26),(R (R Z5300 u20 20) u56 56),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2515 49),(R Z6312 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z7176 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7280 u82 82),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4745 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1906 102),(R Z5825 u56 56),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2745 113),(R Z6596 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3816,(R (R Z7525 u88 88) u98 98),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z4925 u20 20) u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2112 106),Z6050,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3049 127),(R Z6834 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4106 u76 76),Z7708,(R u65 Z450 65)⟩,⟨(R u26 Z1395 26),(R Z5135 u56 56),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6202 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3219,(R Z7052 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z702,Z4484,Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5439,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6412 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R (R Z7200 u82 82) u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,Z7321,(R u1 Z103 1)⟩,⟨Z961,(R Z4772 u20 20),Z961,Z961⟩,⟨Z1977,(R Z5863 u56 56),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6672,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,Z7571,(R u15 Z308 15)⟩,⟨(R Z1283 u90 90),(R Z4989 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6091,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3093,(R Z6904 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z529 15),Z4166,(R Z7753 u98 98),(R u15 Z529 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5191 u56 56),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u102 Z2389 102),(R (R Z6226 u82 82) u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3251 127),Z7096,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z721,Z4538,Z721,Z721⟩,⟨(R Z1653 u88 88),Z5504,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z6464,Z2594,Z2594⟩,⟨Z3458,(R (R Z7217 u82 82) u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3724,(R Z7424 u98 98),(R Z163 u36 36)⟩,⟨Z1037,Z4845,Z1037,Z1037⟩,⟨Z2029,(R Z5962 u82 82),Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6737,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z359,Z3980,(R (R Z7595 u98 98) u118 118),Z359⟩,⟨(R u26 Z1301 26),(R (R Z5044 u56 56) u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2249,(R Z6131 u98 98),Z2249,Z2249⟩,⟨(R Z3122 u108 108),(R (R Z6949 u88 88) u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z588,(R Z4222 u20 20),Z588,Z588⟩,⟨Z1490,(R Z5252 u20 20),Z1490,Z1490⟩,⟨Z2465,Z6264,Z2465,Z2465⟩,⟨(R u63 Z3268 63),Z7127,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4648,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5648,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2636 113),Z6532,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R (R Z7236 u82 82) u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R (R Z7260 u82 82) u108 108),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R Z4721 u56 56),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R Z5740 u56 56),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R u100 Z2693 100),(R (R Z6562 u98 98) u118 118),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R (R Z7510 u88 88) u118 118),(R u65 Z226 65)⟩,⟨Z1129,Z4903,Z1129,Z1129⟩,⟨(R u102 Z2070 102),Z6018,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u106 Z2994 106),(R Z6802 u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4054 u20 20) u76 76),Z7672,(R u1 Z411 1)⟩,⟨Z1371,(R Z5069 u20 20),Z1371,Z1371⟩,⟨Z2340,(R Z6184 u82 82),Z2340,Z2340⟩,⟨Z3194,Z7018,Z3194,Z3194⟩⟩,⟨⟨Z669,Z4440,Z669,Z669⟩,⟨(R u86 Z1534 86),(R (R Z5304 u20 20) u56 56),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2525 113),(R Z6355 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,(R Z7181 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R (R Z7286 u82 82) u108 108),(R u1 Z43 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4750 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1913,Z5833,Z1913,Z1913⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6612 u108 108),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u86 Z276 86),Z3847,(R (R (R Z7529 u88 88) u98 98) u118 118),(R u86 Z276 86)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R Z4933 u20 20) u76 76),(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨(R u106 Z2119 106),(R Z6062 u98 98),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3057 127),(R Z6844 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4116 u76 76),Z7717,(R u26 Z465 26)⟩,⟨Z1401,(R Z5145 u56 56),Z1401,Z1401⟩,⟨(R u106 Z2375 106),(R Z6208 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3227 u118 118),(R Z7063 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z706,Z4500,Z706,Z706⟩,⟨Z1606,Z5450,Z1606,Z1606⟩,⟨(R u49 Z2542 49),Z6424,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R (R (R Z7205 u82 82) u88 88) u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,(R Z7343 u98 98),(R u65 Z117 65)⟩,⟨Z967,(R (R Z4781 u20 20) u56 56),Z967,Z967⟩,⟨Z2002,Z5868,Z2002,Z2002⟩,⟨Z2855,(R Z6688 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z331 79),Z3880,Z7577,(R u79 Z331 79)⟩,⟨(R u26 Z1289 26),(R (R Z4999 u56 56) u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2192,(R Z6104 u82 82),Z2192,Z2192⟩,⟨Z3097,(R Z6910 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z555 79),Z4176,(R (R (R Z7761 u98 98) u108 108) u118 118),(R u79 Z555 79)⟩,⟨Z1447,(R Z5216 u20 20),Z1447,Z1447⟩,⟨(R u106 Z2393 106),(R Z6231 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3255 127),Z7104,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4546,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1657 u88 88),Z5508,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2606 49),(R Z6476 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3464,(R Z7224 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3733,(R Z7450 u98 98),(R (R Z167 u20 20) u36 36)⟩,⟨(R u86 Z1051 86),Z4851,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5976 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z369,Z4004,(R Z7624 u108 108),Z369⟩,⟨(R u26 Z1305 26),(R (R Z5048 u56 56) u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6140,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3126 63),(R Z6958 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z618,(R Z4238 u20 20),Z618,Z618⟩,⟨Z1497,(R Z5256 u20 20),Z1497,Z1497⟩,⟨Z2478,(R Z6276 u108 108),Z2478,Z2478⟩,⟨(R u127 Z3291 127),(R (R Z7132 u98 98) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4682 u56 56),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),Z5652,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2669 u20 20) u56 56),(R Z6537 u98 98),(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,⟨Z3542,(R Z7241 u82 82),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35145 ok35145)
