import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s17941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347495825432) (lf 57349) (lf 57349)) (node (lf 33538124849165) (lf 14764703752) (lf 33538124849165) (lf 33538124849165)) (lf 5973385289) (lf 3522845)) (node (node (lf 11476885643) (lf 927841586313281590) (lf 11476885643) (lf 11476885643)) (node (lf 68723570745373) (lf 909808495569223700) (lf 68723570745373) (lf 68723570745373)) (lf 876579) (lf 3408225)) (node (node (lf 1677910035) (lf 134155384815624) (lf 1677910035) (lf 1677910035)) (node (lf 57729259970569) (lf 972880879511109688) (lf 57729259970569) (lf 57729259970569)) (lf 16309182643) (lf 1135007172595253302)) (node (node (lf 8117414157133615939724) (lf 1004423677276291154) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 630801) (lf 14764802140) (lf 630801) (lf 630801)) (lf 114852675792889672658288700) (lf 963872580610506768))) (node (node (node (lf 7158066364012550996100) (lf 9298077833243826683932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16443220147) (lf 91268860657676) (lf 16443220147) (lf 16443220147)) (lf 67626206978123) (lf 3359023)) (node (node (lf 85771370446980) (lf 109958679658568) (lf 85771370446980) (lf 85771370446980)) (node (lf 565315) (lf 11006312484) (lf 565315) (lf 565315)) (lf 7852564517) (lf 3309941)) (node (node (lf 48932092846089) (lf 1004421474092253204) (lf 48932092846089) (lf 48932092846089)) (node (lf 120410416455883) (lf 108864268189756) (lf 120410416455883) (lf 120410416455883)) (lf 8121147479) (lf 117653515730960)) (node (node (lf 1269903) (lf 765693303332175880) (lf 1269903) (lf 1269903)) (lf 1089988771729391762) (lf 14093889000144529899582) (lf 963883575726948368))) (node (node (node (lf 13221798021) (lf 100063074762796) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407757334) (lf 115458116829196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6241869853) (lf 3391803)) (node (node (lf 1140957193) (lf 113257214541902) (lf 1140957193) (lf 1140957193)) (node (lf 918844288368394372) (lf 1098968476817358884) (lf 918844288368394372) (lf 918844288368394372)) (lf 13282196226605860044872) (lf 3408255)) (node (node (lf 14698373275) (lf 1004421475300212774) (lf 14698373275) (lf 14698373275)) (node (lf 6241755205) (lf 111063828348996) (lf 6241755205) (lf 6241755205)) (lf 66528306077785) (lf 3087368208)) (node (node (lf 417827) (lf 882798990016725000) (lf 417827) (lf 417827)) (lf 64327403610181) (lf 1056881) (lf 981870486713761816))) (node (node (node (lf 13745036271623) (lf 138546787287084) (lf 13745036271623) (lf 13745036271623)) (node (lf 94905178124558541550600218) (lf 7231889370199221420052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 139103053652125) (lf 3244363)) (node (node (lf 7748434236364146507923) (lf 1117012562409291866) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8486466157489704943750) (lf 118758665027626) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040943823) (lf 918823944650850332)) (node (node (lf 103914386186389) (lf 1004418178778546244) (lf 103914386186389) (lf 103914386186389)) (node (lf 61028197556295) (lf 13288407110) (lf 61028197556295) (lf 61028197556295)) (lf 8389615675) (lf 113254932529168)) (node (node (lf 12282290311) (lf 945863679390810120) (lf 12282290311) (lf 12282290311)) (lf 119311441748167) (lf 3227913) (lf 927853678659469336)))) (node (node (node (node (lf 155659) (lf 1134992876326191132) (lf 155659) (lf 155659)) (node (lf 1466419) (lf 16375513096) (lf 1466419) (lf 1466419)) (lf 8120901705) (lf 3490079)) (node (node (lf 42332338626571) (lf 900822187572265018) (lf 42332338626571) (lf 42332338626571)) (node (lf 12685107357) (lf 8117540251321749930004) (lf 12685107357) (lf 12685107357)) (lf 1990885) (lf 3539297)) (node (node (lf 3691175955) (lf 1004413776973873164) (lf 3691175955) (lf 3691175955)) (node (lf 57730333745161) (lf 1098981670956531768) (lf 57730333745161) (lf 57730333745161)) (lf 68727329300565) (lf 109964249923656)) (node (node (lf 270359) (lf 14967046232) (lf 270359) (lf 270359)) (lf 7583899665) (lf 141304224719069) (lf 918844280247222288))) (node (node (node (lf 4630585349) (lf 85769423847452) (lf 4630585349) (lf 4630585349)) (node (lf 12684927125) (lf 972854491232010252) (lf 12684927125) (lf 12684927125)) (lf 121510733439179) (lf 3162419)) (node (node (lf 112160656171140) (lf 9150548940839411433544) (lf 112160656171140) (lf 112160656171140)) (node (lf 1614019) (lf 7969876235535350530084) (lf 1614019) (lf 1614019)) (lf 134155788124324) (lf 3449251)) (node (node (lf 1946378251) (lf 1004400584444756004) (lf 1946378251) (lf 1946378251)) (node (lf 129207314800843) (lf 972880880585080892) (lf 129207314800843) (lf 129207314800843)) (lf 16712130791) (lf 138546786795536)) (node (node (lf 1826959) (lf 972858889278226440) (lf 1826959) (lf 1826959)) (lf 48933972369477) (lf 2105567) (lf 1135020364117164048))) (node (node (node (lf 1543577607) (lf 109956800512044) (lf 1543577607) (lf 1543577607)) (node (lf 100617260679318) (lf 118756651761676) (lf 100617260679318) (lf 100617260679318)) (lf 8389369941) (lf 3178821)) (node (node (lf 5570207763) (lf 1117005965339525198) (lf 5570207763) (lf 5570207763)) (node (lf 98531217785703672605851654) (lf 882796793409601574) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8255266891) (lf 89620666875920)) (node (node (lf 51129237069837) (lf 14966734898) (lf 51129237069837) (lf 51129237069837)) (node (lf 121509793849541) (lf 9002956971651933814852) (lf 121509793849541) (lf 121509793849541)) (lf 66527500640313) (lf 112155286667280)) (node (node (lf 1466531) (lf 891810587452260360) (lf 1466531) (lf 1466531)) (lf 51132995510293) (lf 3162371) (lf 5637505048))) (node (node (node (lf 9740205143287027277830) (lf 136347495825452) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 138001394393243) (lf 882786895388934164) (lf 138001394393243) (lf 138001394393243)) (lf 138553297830044) (lf 3342675)) (node (node (lf 46731190509587) (lf 122609103093823) (lf 46731190509587) (lf 46731190509587)) (node (lf 57729259987013) (lf 134151828045866) (lf 57729259987013) (lf 57729259987013)) (lf 7852679251) (lf 10939121708)) (node (node (lf 88521223348365) (lf 1099000917779185732) (lf 88521223348365) (lf 88521223348365)) (node (lf 1071978770998051014) (lf 134153975529546) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16980599019) (lf 136347495284752)) (node (node (lf 1360036) (lf 1098986069003108360) (lf 1360036) (lf 1360036)) (lf 118211661586583) (lf 3293453) (lf 963883575726948376)))) (node (node (node (node (lf 1204357) (lf 7379535384781250838556) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 7748299120674179547148) (lf 12282388627) (lf 12282388627)) (lf 136354006221000) (lf 3260709)) (node (node (lf 42334217707533) (lf 102262098264122) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980091037) (lf 990873288862040084) (lf 16980091037) (lf 16980091037)) (lf 1990891) (lf 3211625)) (node (node (lf 14429642899) (lf 9395757068) (lf 14429642899) (lf 14429642899)) (node (lf 118760746303684) (lf 13288128568) (lf 118760746303684) (lf 118760746303684)) (lf 13724936103172250566740) (lf 2952986640)) (node (node (lf 188431) (lf 16376389748) (lf 188431) (lf 188431)) (lf 47834460741651) (lf 9445872513900345000124) (lf 109958679560208))) (node (node (node (lf 2483200005) (lf 9298140883638609985564) (lf 2483200005) (lf 2483200005)) (node (lf 103366039732372) (lf 7969840193544191967244) (lf 103366039732372) (lf 103366039732372)) (lf 8191345281055680184474) (lf 3424567)) (node (node (lf 5301723147) (lf 927853680941187148) (lf 5301723147) (lf 5301723147)) (node (lf 1613893) (lf 108862657576996) (lf 1613893) (lf 1613893)) (lf 16040911047) (lf 3375485)) (node (node (lf 10537361555) (lf 1004418176631062564) (lf 10537361555) (lf 10537361555)) (node (lf 8634004080183119200394) (lf 120958896275516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577880247) (lf 837755296490422288)) (node (node (lf 2214830097) (lf 882795691481792520) (lf 2214830097) (lf 2214830097)) (lf 64327672045651) (lf 2023663) (lf 136347495596048))) (node (node (node (lf 4764917767) (lf 927853678659469356) (lf 4764917767) (lf 4764917767)) (node (lf 1107986125593821334) (lf 1098955282677825548) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 8389369885) (lf 3342661)) (node (node (lf 10403094675) (lf 1117010363385823316) (lf 10403094675) (lf 10403094675)) (node (lf 113812943986823) (lf 882798990016839722) (lf 113812943986823) (lf 113812943986823)) (lf 16846250187) (lf 109964249595920)) (node (node (lf 51131384569877) (lf 122608834625592) (lf 51131384569877) (lf 51131384569877)) (node (lf 120960038027460) (lf 9003002007648207601732) (lf 120960038027460) (lf 120960038027460)) (lf 1153058410315284696) (lf 119852807585808)) (node (node (lf 10773348923200854310916) (lf 990889780730806280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 102762089264516544363790356) (lf 3260675) (lf 136347495268376))) (node (node (node (lf 5033271307) (lf 7516880942) (lf 5033271307) (lf 5033271307)) (node (lf 846779546229620890) (lf 103364025614356) (lf 846779546229620890) (lf 846779546229620890)) (lf 761945) (lf 3408215)) (node (node (lf 83418980732527781374738436) (lf 122607492284424) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 57730333745223) (lf 891810589734125618) (lf 57730333745223) (lf 57730333745223)) (lf 16577896691) (lf 100066497314862)) (node (node (lf 121506840682637) (lf 14966898758) (lf 121506840682637) (lf 121506840682637)) (node (lf 8781650092016033906830) (lf 14093713490) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846315707) (lf 927841584031383568)) (node (node (lf 102266058326154) (lf 1098987168514752520) (lf 102266058326154) (lf 102266058326154)) (lf 1777753) (lf 3326229) (lf 7516880920)))) (node (node (node (node (lf 1335431) (lf 900805694897848348) (lf 1335431) (lf 1335431)) (node (lf 133602945163411) (lf 6272631652368769122316) (lf 133602945163411) (lf 133602945163411)) (lf 16644776136) (lf 3326247)) (node (node (lf 81000833945388945089052676) (lf 7896134315027861192776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1548449) (lf 1098959680724336660) (lf 1548449) (lf 1548449)) (lf 7852597349) (lf 3285391)) (node (node (lf 963870385950048390) (lf 1004410478975811604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 58829979639883) (lf 852024) (lf 58829979639883) (lf 58829979639883)) (lf 16712114405) (lf 109955994812432)) (node (node (lf 1319063) (lf 882782497342062600) (lf 1319063) (lf 1319063)) (lf 133605361377491) (lf 1056891) (lf 112155823800336))) (node (node (node (lf 11074117765) (lf 117653515911212) (lf 11074117765) (lf 11074117765)) (node (lf 134153036398740) (lf 107761535320076) (lf 134153036398740) (lf 134153036398740)) (lf 1810525) (lf 3277113)) (node (node (lf 113259295359110) (lf 9298140910026889052236) (lf 113259295359110) (lf 113259295359110)) (node (lf 97926681115943859833552900) (lf 118758262374436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15503777959) (lf 3506557)) (node (node (lf 12550627475) (lf 1099000915631702052) (lf 12550627475) (lf 12550627475)) (node (lf 5167996997) (lf 134153036005436) (lf 5167996997) (lf 5167996997)) (lf 9150697582724241866934) (lf 981870486713761808)) (node (node (lf 1319069) (lf 90166933094408) (lf 1319069) (lf 1319069)) (lf 64327135158293) (lf 8658067577) (lf 136347495825424))) (node (node (node (lf 11208417415) (lf 117653516222508) (lf 11208417415) (lf 11208417415)) (node (lf 1405189058262908952) (lf 8117306064141126238228) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 68725718491165) (lf 3293511)) (node (node (lf 14161207443) (lf 1135026961187029076) (lf 14161207443) (lf 14161207443)) (node (lf 118211393151111) (lf 103365502009386) (lf 118211393151111) (lf 118211393151111)) (lf 7584211023) (lf 138549404860432)) (node (node (lf 85837127663781805736280076) (lf 1826872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 990904631520952460) (lf 972886378143219782) (lf 990904631520952460) (lf 990904631520952460)) (lf 140754200477912) (lf 100059182383120)) (node (node (lf 1876133) (lf 882808885621522440) (lf 1876133) (lf 1876133)) (lf 47834326425623) (lf 3326211) (lf 109956800512024))) (node (node (node (lf 10403029131) (lf 138546787516462) (lf 10403029131) (lf 10403029131)) (node (lf 1548349) (lf 882786897804951572) (lf 1548349) (lf 1548349)) (lf 942181) (lf 3391835)) (node (node (lf 10537312403) (lf 122609640030216) (lf 10537312403) (lf 10537312403)) (node (lf 7047028805) (lf 11946229810) (lf 7047028805) (lf 7047028805)) (lf 16577880275) (lf 117658683621422)) (node (node (lf 121508719730829) (lf 1004423676739420234) (lf 121508719730829) (lf 121508719730829)) (node (lf 647185) (lf 9003002018643323879512) (lf 647185) (lf 647185)) (lf 2072701) (lf 1135007169977434128)) (node (node (lf 1053944578863022218) (lf 990910671452045320) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 5973401673) (lf 3522841) (lf 1117010363385823256))))) (node (node (node (node (node (lf 155653) (lf 138546787516440) (lf 155653) (lf 155653)) (node (lf 1351112876580175884) (lf 1098999263142838280) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 8120901717) (lf 3359007)) (node (node (lf 13624500363) (lf 100063075008566) (lf 13624500363) (lf 13624500363)) (node (lf 1548475) (lf 111060607123476) (lf 1548475) (lf 1548475)) (lf 106994141370981130044981282) (lf 3440993)) (node (node (lf 1677910023) (lf 1004392886252634124) (lf 1677910023) (lf 1677910023)) (node (lf 7047159881) (lf 990895278289027128) (lf 7047159881) (lf 7047159881)) (lf 9224480056519836713138) (lf 918836589504331834)) (node (node (lf 8117414155484147122316) (lf 14966997074) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7583932433) (lf 1098999263142936668) (lf 7583932433) (lf 7583932433)) (lf 14020102025499227422780) (lf 102262098051088))) (node (node (node (lf 872488965) (lf 7896134290838605381660) (lf 872488965) (lf 872488965)) (node (lf 12013838485) (lf 93467883945996) (lf 12013838485) (lf 12013838485)) (lf 51133398212635) (lf 3408175)) (node (node (lf 112159649513604) (lf 1117002666804412488) (lf 112159649513604) (lf 112159649513604)) (node (lf 581699) (lf 7969840206738331500580) (lf 581699) (lf 581699)) (lf 6778560549) (lf 3342709)) (node (node (lf 84628054144109948558278664) (lf 1004423673115541524) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 129206509478091) (lf 8117477222917199183932) (lf 129206509478091) (lf 129206509478091)) (lf 8121147447) (lf 119852807421968)) (node (node (lf 1826971) (lf 846758097832804360) (lf 1826971) (lf 1826971)) (lf 1089990970752647314) (lf 2105595) (lf 981897974504865808))) (node (node (node (lf 882795696851353733) (lf 900822184887795756) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 100617327796375) (lf 9002956940865608237068) (lf 100617327796375) (lf 100617327796375)) (lf 51133398294557) (lf 3506491)) (node (node (lf 2214731785) (lf 1135020364117213262) (lf 2214731785) (lf 2214731785)) (node (lf 1026930679425286276) (lf 134151425392676) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13282196226605860028488) (lf 3506559)) (node (node (lf 8043618171440365453450) (lf 14966636582) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5167947789) (lf 8117513256112264724548) (lf 5167947789) (lf 5167947789)) (lf 66528306077753) (lf 100059182366736)) (node (node (lf 1351843) (lf 972870983906312200) (lf 1351843) (lf 1351843)) (lf 48933972254741) (lf 17249050873) (lf 85769423388696))) (node (node (node (lf 40133852274697) (lf 117655261069356) (lf 40133852274697) (lf 40133852274697)) (node (lf 103916399648939) (lf 7969759133148945661972) (lf 103916399648939) (lf 103916399648939)) (lf 138553297944780) (lf 3490127)) (node (node (lf 1220629) (lf 1135026961187209306) (lf 1220629) (lf 1220629)) (node (lf 1646665) (lf 120957688315946) (lf 1646665) (lf 1646665)) (lf 16040911055) (lf 981874339434151964)) (node (node (lf 121506572230805) (lf 1004421477313478724) (lf 121506572230805) (lf 121506572230805)) (node (lf 12322920480632667160590) (lf 1098987168515031110) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8255266907) (lf 5637521424)) (node (node (lf 15503646887) (lf 972885277557686280) (lf 15503646887) (lf 15503646887)) (lf 119311441748119) (lf 3293449) (lf 981896874993221656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85769423536156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289920813158002606098) (lf 6051198665889813790732) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 5973286937) (lf 3178789)) (node (node (lf 24740957888523) (lf 9298059835337991585850) (lf 24740957888523) (lf 24740957888523)) (node (lf 16980091067) (lf 972858890352525332) (lf 16980091067) (lf 16980091067)) (lf 1876131) (lf 3162467)) (node (node (lf 5838659603) (lf 1004418175020449804) (lf 5838659603) (lf 5838659603)) (node (lf 119310502125765) (lf 972885277557686328) (lf 119310502125765) (lf 119310502125765)) (lf 112434676557187077582389332) (lf 112161125695564)) (node (node (lf 221207) (lf 1099000919121363032) (lf 221207) (lf 221207)) (lf 925713) (lf 139104664395965) (lf 927851479636181008))) (node (node (node (lf 1409392645) (lf 1116978477548601372) (lf 1409392645) (lf 1409392645)) (node (lf 16443220133) (lf 76972793724940) (lf 16443220133) (lf 16443220133)) (lf 138003542139083) (lf 3277107)) (node (node (lf 1171471) (lf 1117002666804641864) (lf 1171471) (lf 1171471)) (node (lf 1630403) (lf 882795693897973796) (lf 1630403) (lf 1630403)) (lf 7047274567) (lf 3506553)) (node (node (lf 3959660571) (lf 122606552809508) (lf 3959660571) (lf 3959660571)) (node (lf 120410416439435) (lf 118759872987196) (lf 120410416439435) (lf 120410416439435)) (lf 16712130775) (lf 85764859985936)) (node (node (lf 999887088542466190) (lf 990873288056143880) (lf 999887088542466190) (lf 999887088542466190)) (lf 64327403610195) (lf 2056439) (lf 117653516222480))) (node (node (node (lf 2617319431) (lf 109958679560236) (lf 2617319431) (lf 2617319431)) (node (lf 135252212596902) (lf 9002983962463372509196) (lf 135252212596902) (lf 135252212596902)) (lf 6241820701) (lf 3195205)) (node (node (lf 5570256915) (lf 1135020364117442638) (lf 5570256915) (lf 5570256915)) (node (lf 98531217821732469624815622) (lf 108862791794726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7181262891) (lf 10939105296)) (node (node (lf 51129505521677) (lf 1099000916571226162) (lf 51129505521677) (lf 51129505521677)) (node (lf 112713566560397) (lf 118760409858116) (lf 112713566560397) (lf 112713566560397)) (lf 113643749955258445950812216) (lf 113254932512784)) (node (node (lf 1351717) (lf 909824986230177800) (lf 1351717) (lf 1351717)) (lf 64327672045589) (lf 3187075) (lf 117653515894808))) (node (node (node (lf 9740205143287027277828) (lf 138546787516460) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102816351084699) (lf 9932570644) (lf 102816351084699) (lf 102816351084699)) (lf 1827035) (lf 3391829)) (node (node (lf 15944596496389) (lf 122609640030271) (lf 15944596496389) (lf 15944596496389)) (node (lf 40136939708425) (lf 11945836594) (lf 40136939708425) (lf 40136939708425)) (lf 7852679219) (lf 112161125400620)) (node (node (lf 103914654638229) (lf 1004413780866187334) (lf 103914654638229) (lf 103914654638229)) (node (lf 999912930287337614) (lf 8117540285406610391122) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980599003) (lf 138546786975760)) (node (node (lf 1400875) (lf 972886377069330440) (lf 1400875) (lf 1400875)) (lf 9076798002144061571222) (lf 3326221) (lf 113257214492696)))) (node (node (node (node (lf 1335429) (lf 837755300114546716) (lf 1335429) (lf 1335429)) (node (lf 16308953267) (lf 7969660049559096819724) (lf 16308953267) (lf 16308953267)) (lf 14564376776) (lf 3309861)) (node (node (lf 24740957888517) (lf 1116994970223247418) (lf 24740957888517) (lf 24740957888517)) (node (lf 516155) (lf 120956211920916) (lf 516155) (lf 516155)) (lf 1990851) (lf 3260777)) (node (node (lf 12282159239) (lf 14966423564) (lf 12282159239) (lf 12282159239)) (node (lf 14497161414) (lf 14093533240) (lf 14497161414) (lf 14497161414)) (lf 16712114419) (lf 3087204368)) (node (node (lf 516111) (lf 666609712007053320) (lf 516111) (lf 516111)) (lf 102158438020456222141603906) (lf 1153060609606779068) (lf 1117002666804314128))) (node (node (node (lf 4630683653) (lf 1116978477548830748) (lf 4630683653) (lf 4630683653)) (node (lf 134153036513444) (lf 103363488743436) (lf 134153036513444) (lf 134153036513444)) (lf 9224371956933029675162) (lf 3506487)) (node (node (lf 5301985295) (lf 981896874993287244) (lf 5301985295) (lf 5301985295)) (node (lf 97926090784102505085681668) (lf 111061680865316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911015) (lf 3391869)) (node (node (lf 10537361547) (lf 1004423674189283364) (lf 10537361547) (lf 10537361547)) (node (lf 8634058123378647646346) (lf 9003002003250161090620) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16577781975) (lf 918820090991050768)) (node (node (lf 270365) (lf 891802890870751240) (lf 270365) (lf 270365)) (lf 51132995624981) (lf 2023647) (lf 138546787287056))) (node (node (node (lf 4765048839) (lf 112157702848556) (lf 4765048839) (lf 4765048839)) (node (lf 66524279136281) (lf 134149814779916) (lf 66524279136281) (lf 66524279136281)) (lf 68725718556749) (lf 3162439)) (node (node (lf 12013707411) (lf 1135024762163740756) (lf 12013707411) (lf 12013707411)) (node (lf 127008023060679) (lf 972870983906426922) (lf 127008023060679) (lf 127008023060679)) (lf 16846250155) (lf 112161125400592)) (node (node (lf 51131384569869) (lf 122609103093816) (lf 51131384569869) (lf 51131384569869)) (node (lf 990904631520952460) (lf 13154189380) (lf 990904631520952460) (lf 990904631520952460)) (lf 140754200477940) (lf 7516553232)) (node (node (lf 1315106069256880132) (lf 97863514603528) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 102762974726248130400518164) (lf 3285391) (lf 7516569624))) (node (node (node (lf 2885804043) (lf 117655261069358) (lf 2885804043) (lf 2885804043)) (node (lf 1126003273486450858) (lf 7748515297854340235284) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 761889) (lf 3424599)) (node (node (lf 10182981046451145187346) (lf 14965735432) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 48933166964745) (lf 108863597101106) (lf 48933166964745) (lf 48933166964745)) (lf 16846332147) (lf 102265520603182)) (node (node (lf 103914386137229) (lf 1099000917913403462) (lf 103914386137229) (lf 103914386137229)) (node (lf 647245) (lf 1098993765584797778) (lf 647245) (lf 647245)) (lf 16846250203) (lf 100061195714576)) (node (node (lf 128655344099490) (lf 1098989367538040840) (lf 128655344099490) (lf 128655344099490)) (lf 5973401685) (lf 3375385) (lf 136347495596056)))) (node (node (node (node (lf 1204363) (lf 9298059818845317169180) (lf 1204363) (lf 1204363)) (node (lf 8929061901273685835922) (lf 7453223273088327909388) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1794139) (lf 3162411)) (node (node (lf 81000834017446539126980612) (lf 927851481917931592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2105533) (lf 134150351650836) (lf 2105533) (lf 2105533)) (lf 7047258181) (lf 3482023)) (node (node (lf 31337759285257) (lf 1004411578487455764) (lf 31337759285257) (lf 31337759285257)) (node (lf 99739700883462732043010058) (lf 16375513144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16980549861) (lf 112155286503440)) (node (node (lf 1319055) (lf 972854491231649800) (lf 1319055) (lf 1319055)) (lf 133605092909203) (lf 1056887) (lf 112157702848528))) (node (node (node (lf 13221601413) (lf 119852807602220) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 9002893890470824935436) (lf 1499191) (lf 1499191)) (lf 6241869909) (lf 3309881)) (node (node (lf 9346855575561) (lf 1135019264605814860) (lf 9346855575561) (lf 9346855575561)) (node (lf 125907840344261) (lf 9002983975657512042532) (lf 125907840344261) (lf 125907840344261)) (lf 1108016365720617126) (lf 3539325)) (node (node (lf 14698111123) (lf 122606687027238) (lf 14698111123) (lf 14698111123)) (node (lf 5167996941) (lf 891820485338775620) (lf 5167996941) (lf 5167996941)) (lf 2039929) (lf 85769423388688)) (node (node (lf 303139) (lf 11006148616) (lf 303139) (lf 303139)) (lf 51133264076869) (lf 8658067569) (lf 138546787516432))) (node (node (node (lf 13355901063) (lf 119852807913516) (lf 13355901063) (lf 13355901063)) (node (lf 171531867463704) (lf 738671709728833556) (lf 171531867463704) (lf 171531867463704)) (lf 139103053766861) (lf 3342663)) (node (node (lf 12013756563) (lf 136347495825492) (lf 12013756563) (lf 12013756563)) (node (lf 8486466157489772093634) (lf 107763548586026) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7584210991) (lf 10939121688)) (node (node (lf 85837127663780156267462668) (lf 134155384815672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 120960037978252) (lf 118760544075846) (lf 120960037978252) (lf 120960037978252)) (lf 140754200461528) (lf 102258474074128)) (node (node (lf 1368103) (lf 972880879511109640) (lf 1368103) (lf 1368103)) (lf 12618104419557713788998) (lf 3350935) (lf 963880277192015896))) (node (node (node (lf 11476770955) (lf 837769593765707830) (lf 11476770955) (lf 11476770955)) (node (lf 33539064438813) (lf 107762072190996) (lf 33539064438813) (lf 33539064438813)) (lf 876647) (lf 3490139)) (node (node (lf 10537312389) (lf 122610042732552) (lf 10537312389) (lf 10537312389)) (node (lf 4899512329) (lf 134152364916786) (lf 4899512329) (lf 4899512329)) (lf 16577880243) (lf 10939662382)) (node (node (lf 6936696433977169445004) (lf 14966931530) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7583948817) (lf 14496366680) (lf 7583948817) (lf 7583948817)) (lf 68727329235005) (lf 900822184887795728)) (node (node (lf 33538124898341) (lf 118754235842568) (lf 33538124898341) (lf 33538124898341)) (lf 8120901719) (lf 3375389) (lf 1135024762163740696))))) (node (node (node (node (node (lf 90119) (lf 900805692213264412) (lf 90119) (lf 90119)) (node (lf 11142328850567594852366) (lf 851976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 5973385241) (lf 3408159)) (node (node (lf 7453250302387237781643) (lf 981884781841825846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685107357) (lf 8117513229723985657876) (lf 12685107357) (lf 12685107357)) (lf 1892581) (lf 3490145)) (node (node (lf 3691192343) (lf 1004400582834143244) (lf 3691192343) (lf 3691192343)) (node (lf 5973286921) (lf 103361072824376) (lf 5973286921) (lf 5973286921)) (lf 2007157) (lf 102265521045562)) (node (node (lf 8117414157133615890572) (lf 1099000918718709842) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 925769) (lf 16375513192) (lf 925769) (lf 925769)) (lf 14020102025498824769596) (lf 1116994970222805008))) (node (node (node (lf 1409359877) (lf 927827292662120476) (lf 1409359877) (lf 1409359877)) (node (lf 16443138213) (lf 97865930522636) (lf 16443138213) (lf 16443138213)) (lf 12765696388745191374874) (lf 3457327)) (node (node (lf 112160656171146) (lf 1135017065582329928) (lf 112160656171146) (lf 112160656171146)) (node (lf 614467) (lf 103365099356196) (lf 614467) (lf 614467)) (lf 16443547845) (lf 3252619)) (node (node (lf 84628054252200188107210772) (lf 14966489108) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 113813212455051) (lf 8117513251714218213436) (lf 113813212455051) (lf 113813212455051)) (lf 7986667575) (lf 7516389392)) (node (node (lf 1237135) (lf 882786895388639240) (lf 1237135) (lf 1237135)) (lf 8929206034056095482002) (lf 2105591) (lf 113257214492688))) (node (node (node (lf 1105927) (lf 102262098051116) (lf 1105927) (lf 1105927)) (node (lf 135801968418983) (lf 8117540246923703418892) (lf 135801968418983) (lf 135801968418983)) (lf 68725718605853) (lf 3350935)) (node (node (lf 1204243) (lf 981897975981359182) (lf 1204243) (lf 1204243)) (node (lf 1026932878448541828) (lf 11140530214) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1925227) (lf 3539327)) (node (node (lf 1286173) (lf 14966669354) (lf 1286173) (lf 1286173)) (node (lf 6241755149) (lf 945863680867319876) (lf 6241755149) (lf 6241755149)) (lf 66528305946681) (lf 102258474057744)) (node (node (lf 1368227) (lf 11408850952) (lf 1368227) (lf 1368227)) (lf 64327403610133) (lf 2105597) (lf 1134992876326060056))) (node (node (node (lf 9740205138888510980100) (lf 119854284357676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103916399583387) (lf 93468420816916) (lf 103916399583387) (lf 103916399583387)) (lf 121510666272924) (lf 3162451)) (node (node (lf 15944596496403) (lf 1135043453861691504) (lf 15944596496403) (lf 15944596496403)) (node (lf 4899528773) (lf 9003001993354556440618) (lf 4899528773) (lf 4899528773)) (lf 131407344877774) (lf 89620667564060)) (node (node (lf 103914386186381) (lf 13153894463) (lf 103914386186381) (lf 103914386186381)) (node (lf 131405532717255) (lf 134153707094086) (lf 131405532717255) (lf 131405532717255)) (lf 8255135803) (lf 119852807602192)) (node (node (lf 1035927981061849222) (lf 107759119400968) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 135804250415303) (lf 3326217) (lf 112157702848536)))) (node (node (node (node (lf 1106053) (lf 1134992876326207516) (lf 1106053) (lf 1106053)) (node (lf 11289920815357025861650) (lf 666609714423037964) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 8120901657) (lf 3195173)) (node (node (lf 24740957921293) (lf 918836586081779770) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548445) (lf 118757188632596) (lf 1548445) (lf 1548445)) (lf 1925351) (lf 3309923)) (node (node (lf 5838921751) (lf 1004421473555382284) (lf 5838921751) (lf 5838921751)) (node (lf 118760746303684) (lf 107759119401016) (lf 118760746303684) (lf 118760746303684)) (lf 13724936103172250681444) (lf 113260637323342)) (node (node (lf 221199) (lf 14967079004) (lf 221199) (lf 221199)) (lf 1728595) (lf 1153060609606975708) (lf 109956800512016))) (node (node (node (lf 2483134469) (lf 1134992876326518812) (lf 2483134469) (lf 2483134469)) (node (lf 16443220117) (lf 9395699724) (lf 16443220117) (lf 16443220117)) (lf 138003542139035) (lf 3326259)) (node (node (lf 3154255887) (lf 1135017065582559304) (lf 3154255887) (lf 3154255887)) (node (lf 1663171) (lf 107763145932836) (lf 1663171) (lf 1663171)) (lf 7047274535) (lf 3187075)) (node (node (lf 6107144219) (lf 1004410480049553444) (lf 6107144219) (lf 6107144219)) (node (lf 8634058124478226456770) (lf 9002983988851651575868) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16712130743) (lf 85764994203664)) (node (node (lf 1318945) (lf 9932275720) (lf 1318945) (lf 1318945)) (lf 48933972369429) (lf 2056431) (lf 119852807913488))) (node (node (node (lf 4764803079) (lf 1117002666804314156) (lf 4764803079) (lf 4764803079)) (node (lf 135252212596886) (lf 120955675049996) (lf 135252212596886) (lf 135252212596886)) (lf 8389369933) (lf 3260741)) (node (node (lf 5570453523) (lf 981902372551442516) (lf 5570453523) (lf 5570453523)) (node (lf 118211393167559) (lf 118758396592166) (lf 118211393167559) (lf 118211393167559)) (lf 16040943819) (lf 10939121680)) (node (node (lf 33537050976269) (lf 122608163455032) (lf 33537050976269) (lf 33537050976269)) (node (lf 121509793849485) (lf 9002983993249698086980) (lf 121509793849485) (lf 121509793849485)) (lf 136905775554777) (lf 5637505040)) (node (node (lf 1315075282931302404) (lf 945853783786012680) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 64327135043605) (lf 3195139) (lf 119852807585816))) (node (node (node (lf 1138699) (lf 100063074762798) (lf 1138699) (lf 1138699)) (node (lf 138001260109995) (lf 7231970434992514236436) (lf 138001260109995) (lf 138001260109995)) (lf 1827031) (lf 3424597)) (node (node (lf 46731190542357) (lf 122605478772744) (lf 46731190542357) (lf 46731190542357)) (node (lf 7047028807) (lf 8117414167024857743410) (lf 7047028807) (lf 7047028807)) (lf 8255332435) (lf 10939662380)) (node (node (lf 121506840682645) (lf 1004418178912763974) (lf 121506840682645) (lf 121506840682645)) (node (lf 1071978770998050958) (lf 120960372670546) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16980598971) (lf 837769590141796368)) (node (node (lf 32438747504683) (lf 108858631045128) (lf 32438747504683) (lf 32438747504683)) (lf 9076798002144061472918) (lf 3277077) (lf 1117005965339246616)))) (node (node (node (node (lf 1138823) (lf 900805693018800156) (lf 1138823) (lf 1138823)) (node (lf 12550824083) (lf 81373255860236) (lf 12550824083) (lf 12550824083)) (lf 16644776150) (lf 3326245)) (node (node (lf 42334217805837) (lf 1135009369001164858) (lf 42334217805837) (lf 42334217805837)) (node (lf 516151) (lf 9003001981259928535060) (lf 516151) (lf 516151)) (lf 1990819) (lf 3309929)) (node (node (lf 14429642887) (lf 1004393986301149204) (lf 14429642887) (lf 14429642887)) (node (lf 14497161412) (lf 14496235576) (lf 14497161412) (lf 14497161412)) (lf 16980549875) (lf 100059182202896)) (node (node (lf 10551816850932691550222) (lf 738667307118723080) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 102158438002440724053245970) (lf 1139548161054572732) (lf 1135017065582231568))) (node (node (node (lf 4630814725) (lf 1134992876326748188) (lf 4630814725) (lf 4630814725)) (node (lf 134153036513428) (lf 7748515293456293724172) (lf 134153036513428) (lf 134153036513428)) (lf 9224371956933029609626) (lf 3522871)) (node (node (lf 13892706443) (lf 112157702914124) (lf 13892706443) (lf 13892706443)) (node (lf 97926681079912863791333380) (lf 945846088681275428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781959) (lf 3416479)) (node (node (lf 12550643867) (lf 11006369828) (lf 12550643867) (lf 12550643867)) (node (lf 8634058124478159274122) (lf 12617318460) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577781943) (lf 927827290380009488)) (node (node (lf 270361) (lf 945846087204503560) (lf 270361) (lf 270361)) (lf 64327135158341) (lf 1958111) (lf 1117012562409111568))) (node (node (node (lf 11208351879) (lf 1117004865827602476) (lf 11208351879) (lf 11208351879)) (node (lf 171527639580696) (lf 7231862348601457147924) (lf 171527639580696) (lf 171527639580696)) (lf 51132995575837) (lf 3211591)) (node (node (lf 14161191059) (lf 119854284357716) (lf 14161191059) (lf 14161191059)) (node (lf 118210990497927) (lf 11408965674) (lf 118210990497927) (lf 118210990497927)) (lf 15772246187) (lf 113260637044752)) (node (node (lf 85837127537679366701088780) (lf 122609640030264) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 112713499443340) (lf 1098986069003403332) (lf 112713499443340) (lf 112713499443340)) (lf 1153058410315284696) (lf 136347495268368)) (node (node (lf 10773348923200854310916) (lf 103358120001544) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1761367) (lf 3293443) (lf 100063074762776))) (node (node (node (lf 5033517067) (lf 1135024762163740718) (lf 5033517067) (lf 5033517067)) (node (lf 1126003273486450842) (lf 7969876226739257507860) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1585337443753328672) (lf 3490135)) (node (node (lf 10182981044251920580612) (lf 122608700391432) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 57729259986953) (lf 945853785262669874) (lf 57729259986953) (lf 57729259986953)) (lf 16443662547) (lf 113260637044782)) (node (node (lf 121506572181645) (lf 1004418179181199434) (lf 121506572181645) (lf 121506572181645)) (node (lf 647241) (lf 990910672257384536) (lf 647241) (lf 647241)) (lf 16846250171) (lf 981884780365135888)) (node (node (lf 128654337392778) (lf 990907372917112840) (lf 128654337392778) (lf 128654337392778)) (lf 66526426882133) (lf 3424537) (lf 138546787287064)))) (node (node (node (node (lf 1335435) (lf 918820091528314908) (lf 1335435) (lf 1335435)) (node (lf 12685041829) (lf 90169349013516) (lf 12685041829) (lf 12685041829)) (lf 51133398278219) (lf 3391789)) (node (node (lf 112710479093899) (lf 963880277192114248) (lf 112710479093899) (lf 112710479093899)) (node (lf 2105505) (lf 93469494558756) (lf 2105505) (lf 2105505)) (lf 7047258149) (lf 3178869)) (node (node (lf 48929945329673) (lf 1004413777510744084) (lf 48929945329673) (lf 48929945329673)) (node (lf 99740291179273090748661770) (lf 107764756545596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1135043461982863588) (lf 113254932348944)) (node (node (lf 1826977) (lf 9395339272) (lf 1826977) (lf 1826977)) (lf 1089990970954113218) (lf 1007735) (lf 1117004865827602448))) (node (node (node (lf 11074183301) (lf 7516569644) (lf 11074183301) (lf 11074183301)) (node (lf 31339772796967) (lf 108861046964236) (lf 31339772796967) (lf 31339772796967)) (lf 6241869901) (lf 3326265)) (node (node (lf 1140973577) (lf 963883575726997582) (lf 1140973577) (lf 1140973577)) (node (lf 112713432342661) (lf 120957285662756) (lf 112713432342661) (lf 112713432342661)) (lf 13282160193960349040712) (lf 3359103)) (node (node (lf 12550627467) (lf 1004413778718703654) (lf 12550627467) (lf 12550627467)) (node (lf 42336231399437) (lf 108864805060676) (lf 42336231399437) (lf 42336231399437)) (lf 66528440393833) (lf 1116978477548142608)) (node (node (lf 319523) (lf 972868784883023880) (lf 319523) (lf 319523)) (lf 64327672078421) (lf 1056893) (lf 1135043453861691408))) (node (node (node (lf 13356032135) (lf 7516880940) (lf 13356032135) (lf 13356032135)) (node (lf 33539064487979) (lf 90169885884436) (lf 33539064487979) (lf 33539064487979)) (lf 121510733389981) (lf 3162443)) (node (node (lf 14161240211) (lf 138546787516500) (lf 14161240211) (lf 14161240211)) (node (lf 7896134315035445444742) (lf 108863060230186) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449960527) (lf 138549404860440)) (node (node (lf 85837127663781805736230924) (lf 1099000917242314812) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1695823) (lf 120959567364166) (lf 1695823) (lf 1695823)) (lf 8389615723) (lf 109955994992656)) (node (node (lf 10847144907794593103878) (lf 12616957960) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12618104419557713788950) (lf 3178761) (lf 109958679560216))) (node (node (node (lf 13624254603) (lf 900819988549009462) (lf 13624254603) (lf 13624254603)) (node (lf 68723570860077) (lf 9002893894868871446548) (lf 68723570860077) (lf 68723570860077)) (lf 942183) (lf 3318163)) (node (node (lf 85771907383428) (lf 122610311200776) (lf 85771907383428) (lf 85771907383428)) (node (lf 57730333745221) (lf 882808885621522488) (lf 57730333745221) (lf 57730333745221)) (lf 16846315731) (lf 136350381572142)) (node (node (lf 8117288054694580748428) (lf 1099000918181838922) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 630857) (lf 1098997064119681112) (lf 630857) (lf 630857)) (lf 14020102025499227619420) (lf 927843783054671888)) (node (node (lf 24741897609229) (lf 14496235528) (lf 24741897609229) (lf 24741897609229)) (lf 5973401625) (lf 3391773) (lf 119854284357656))))) (node (node (node (node (node (lf 155655) (lf 85769423519772) (lf 155655) (lf 155655)) (node (lf 11142328850567594819598) (lf 134148204068872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 66526426865689) (lf 3473695)) (node (node (lf 1155085) (lf 1135007169977909302) (lf 1155085) (lf 1155085)) (node (lf 16980091067) (lf 9002956945263654748180) (lf 16980091067) (lf 16980091067)) (lf 1925349) (lf 3514795)) (node (node (lf 5838675991) (lf 122604942196748) (lf 5838675991) (lf 5838675991)) (node (lf 7047028745) (lf 12616958008) (lf 7047028745) (lf 7047028745)) (lf 68727597867093) (lf 1135009371618508858)) (node (node (lf 270363) (lf 122610042863704) (lf 270363) (lf 270363)) (lf 598033) (lf 139105067245789) (lf 1135009369000722448))) (node (node (node (lf 2483101701) (lf 981870486714220572) (lf 2483101701) (lf 2483101701)) (node (lf 16443138197) (lf 846753699786588172) (lf 16443138197) (lf 16443138197)) (lf 12765696388745191309338) (lf 3506479)) (node (node (lf 918820095354028164) (lf 963880278936961096) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 680003) (lf 7305793448880598712356) (lf 680003) (lf 680003)) (lf 15369543845) (lf 3424633)) (node (node (lf 1269787) (lf 1099000914557960212) (lf 1269787) (lf 1269787)) (node (lf 129207314784459) (lf 8117540273311982485564) (lf 129207314784459) (lf 129207314784459)) (lf 16712130803) (lf 136347495104528)) (node (node (lf 1826967) (lf 945837291111350280) (lf 1826967) (lf 1826967)) (lf 51133264076883) (lf 2105583) (lf 1117005965339246608))) (node (node (node (lf 1006706695) (lf 918844280247222316) (lf 1006706695) (lf 1006706695)) (node (lf 135801968320663) (lf 972854492306014220) (lf 135801968320663) (lf 135801968320663)) (lf 6241820749) (lf 3547567)) (node (node (lf 3422724115) (lf 9298140911126400680014) (lf 3422724115) (lf 3422724115)) (node (lf 1630279) (lf 8117414160427787976742) (lf 1630279) (lf 1630279)) (lf 7449960523) (lf 2349006864)) (node (node (lf 51129237069845) (lf 1004413779524010034) (lf 51129237069845) (lf 51129237069845)) (node (lf 51132458639373) (lf 115461874925636) (lf 51132458639373) (lf 51132458639373)) (lf 70926621024313) (lf 109955994976272)) (node (node (lf 1400995) (lf 97860293378056) (lf 1400995) (lf 1400995)) (lf 64327672045637) (lf 2105593) (lf 109955994976280))) (node (node (node (lf 9740205143286557491204) (lf 1135026961187029036) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 138001394393259) (lf 846758097833099284) (lf 138001394393259) (lf 138001394393259)) (lf 138553297944732) (lf 3277139)) (node (node (lf 46730922074131) (lf 122605479125012) (lf 46730922074131) (lf 46730922074131)) (node (lf 48933166964805) (lf 11409358890) (lf 48933166964805) (lf 48933166964805)) (lf 8255348851) (lf 1134996726765027356)) (node (node (lf 121508719730843) (lf 14966882372) (lf 121508719730843) (lf 121508719730843)) (node (lf 113813078204559) (lf 9003002010946742485066) (lf 113813078204559) (lf 113813078204559)) (lf 16980599027) (lf 7516569616)) (node (node (lf 1368229) (lf 13153894408) (lf 1368229) (lf 1368229)) (lf 119311441649815) (lf 3244301) (lf 1117004865827602456)))) (node (node (node (node (lf 1138821) (lf 819740901605031964) (lf 1138821) (lf 1138821)) (node (lf 12550856883) (lf 7231790286609372577804) (lf 12550856883) (lf 12550856883)) (lf 136903762043081) (lf 3227941)) (node (node (lf 42333143965709) (lf 927843785336537146) (lf 42333143965709) (lf 42333143965709)) (node (lf 2072765) (lf 9002983966861419020308) (lf 2072765) (lf 2072765)) (lf 1990887) (lf 3178857)) (node (node (lf 12282159251) (lf 1004423672578670604) (lf 12282159251) (lf 12282159251)) (node (lf 13490503876) (lf 13153894456) (lf 13490503876) (lf 13490503876)) (lf 13724918087124272316500) (lf 85763786211344)) (node (node (lf 516123) (lf 1826920) (lf 516123) (lf 516123)) (lf 50033618231379) (lf 1153060609606975676) (lf 981894675969933328))) (node (node (node (lf 4630618117) (lf 981870488190664732) (lf 4630618117) (lf 4630618117)) (node (lf 16443023509) (lf 1098955282677432332) (lf 16443023509) (lf 16443023509)) (lf 9224371956933029675210) (lf 3359031)) (node (node (lf 5301739535) (lf 8043708269816829296716) (lf 5301739535) (lf 5301739535)) (node (lf 1728707) (lf 891802893152731172) (lf 1728707) (lf 1728707)) (lf 6912794663) (lf 3219847)) (node (node (lf 6107389979) (lf 1004413778584485924) (lf 6107389979) (lf 6107389979)) (node (lf 8043708269824413548682) (lf 990895279094595644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577880279) (lf 819740897712504848)) (node (node (lf 2214830105) (lf 1098959680723648520) (lf 2214830105) (lf 2214830105)) (lf 51132995625029) (lf 2056415) (lf 7516880912))) (node (node (node (lf 2617368583) (lf 1135017065582231596) (lf 2617368583) (lf 2617368583)) (node (lf 135252212498582) (lf 9396092940) (lf 135252212498582) (lf 135252212498582)) (lf 6241755165) (lf 3293509)) (node (node (lf 10134659219) (lf 117655261069396) (lf 10134659219) (lf 10134659219)) (node (lf 127007486189767) (lf 134151559610406) (lf 127007486189767) (lf 127007486189767)) (lf 16040943787) (lf 102265520603152)) (node (node (lf 51129237020685) (lf 122608700391480) (lf 51129237020685) (lf 51129237020685)) (node (lf 121509793800333) (lf 120959433146436) (lf 121509793800333) (lf 121509793800333)) (lf 141303956283609) (lf 117653515894800)) (node (node (lf 1315106069726666786) (lf 972875381952888840) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 102762974726248130400632900) (lf 3219847) (lf 7516553240))) (node (node (node (lf 2885787659) (lf 102262098051118) (lf 2885787659) (lf 2885787659)) (node (lf 138001260044443) (lf 7969840197942238478356) (lf 138001260044443) (lf 138001260044443)) (lf 1827023) (lf 3359063)) (node (node (lf 10182728842672787832836) (lf 122606552645640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4899528713) (lf 107764085456946) (lf 4899528713) (lf 4899528713)) (lf 7718199347) (lf 138549404860460)) (node (node (lf 103914654638221) (lf 1004421477447696454) (lf 103914654638221) (lf 103914654638221)) (node (lf 1071978770998018190) (lf 9003002015344788996178) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846315739) (lf 918834384642424848)) (node (node (lf 90068884532266470469812234) (lf 13288128520) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 9076798001593970114710) (lf 3293461) (lf 117653516222488)))) (node (node (node (node (lf 1204359) (lf 8043681221830785957916) (lf 1204359) (lf 1204359)) (node (lf 16308986035) (lf 9002677717688710758412) (lf 16308986035) (lf 16308986035)) (lf 136354006221000) (lf 3162407)) (node (node (lf 80999653353768227677749252) (lf 918844282663174216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 516143) (lf 9932963860) (lf 516143) (lf 516143)) (lf 8929278100447367282850) (lf 3342697)) (node (node (lf 14429905047) (lf 1004400583371014164) (lf 14429905047) (lf 14429905047)) (node (lf 1663051) (lf 14764703800) (lf 1663051) (lf 1663051)) (lf 16980582645) (lf 102258473893904)) (node (node (lf 1319067) (lf 76969572139016) (lf 1319067) (lf 1319067)) (lf 102158438020455122562727954) (lf 1153060609204125884) (lf 927853678659469328))) (node (node (node (lf 10000375941) (lf 109955994992684) (lf 10000375941) (lf 10000375941)) (node (lf 134152365310100) (lf 882782499758440460) (lf 134152365310100) (lf 134152365310100)) (lf 9224371956382669815962) (lf 3178809)) (node (node (lf 13892706439) (lf 1135019264605585484) (lf 13892706439) (lf 13892706439)) (node (lf 97926681115941660810297348) (lf 115459727441956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781927) (lf 3441021)) (node (node (lf 14698127515) (lf 14966620196) (lf 14698127515) (lf 14698127515)) (node (lf 1679437) (lf 1098981670956892220) (lf 1679437) (lf 1679437)) (lf 16577650871) (lf 85767544340496)) (node (node (lf 270353) (lf 972867685371379720) (lf 270353) (lf 270353)) (lf 46734814781461) (lf 1153058960071049438) (lf 1135026961187029008))) (node (node (node (lf 13355835527) (lf 113257214492716) (lf 13355835527) (lf 13355835527)) (node (lf 171531867463734) (lf 7969732111551181389844) (lf 171531867463734) (lf 171531867463734)) (lf 68725718556701) (lf 3227975)) (node (node (lf 12013723795) (lf 1117012562409111636) (lf 12013723795) (lf 12013723795)) (node (lf 127008023109831) (lf 8117414162626811232298) (lf 127008023109831) (lf 127008023109831)) (lf 1126030764498567338) (lf 10939662352)) (node (node (lf 85837127663781805736280084) (lf 122610042732600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 120960038027404) (lf 134153572876356) (lf 120960038027404) (lf 120960038027404)) (lf 136905708437720) (lf 138546786959376)) (node (node (lf 1351813) (lf 458760) (lf 1351813) (lf 1351813)) (lf 48934106587207) (lf 3318163) (lf 102262098051096))) (node (node (node (lf 9597722763) (lf 136347495825454) (lf 9597722763) (lf 9597722763)) (node (lf 1126003273486385306) (lf 8117450179329202356244) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 843877) (lf 3359067)) (node (node (lf 10182981046451145187332) (lf 122609103093768) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 5973286981) (lf 972875383026942002) (lf 5973286981) (lf 5973286981)) (lf 16443662515) (lf 10939433006)) (node (node (lf 121508719730837) (lf 1004421477716131914) (lf 121508719730837) (lf 121508719730837)) (node (lf 925775) (lf 120960775323736) (lf 925775) (lf 925775)) (lf 16846119099) (lf 100063074762768)) (node (node (lf 1053944578863022218) (lf 1098993765584617480) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 48934106603545) (lf 3490073) (lf 117655261069336)))) (node (node (node (node (lf 1335443) (lf 918820093407363100) (lf 1335443) (lf 1335443)) (node (lf 12685041813) (lf 6936723446222775697420) (lf 12685041813) (lf 12685041813)) (lf 51133398278171) (lf 3506477)) (node (node (lf 112710479093893) (lf 981894675970031688) (lf 112710479093893) (lf 112710479093893)) (node (lf 17181409440) (lf 97867541135396) (lf 17181409440) (lf 17181409440)) (lf 7852564549) (lf 3277173)) (node (node (lf 48932092846101) (lf 1004418175557320724) (lf 48932092846101) (lf 48932092846101)) (node (lf 99740291233316286277107722) (lf 8117459208518689669180) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 2023543) (lf 5637341200)) (node (node (lf 1269911) (lf 738671705165299720) (lf 1269911) (lf 1269911)) (lf 981902380672499858) (lf 1007727) (lf 113255335444496))) (node (node (node (lf 13221666949) (lf 138546786975788) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407855638) (lf 111060070252556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8389369947) (lf 3359035)) (node (node (lf 18143082815497) (lf 981897974504915022) (lf 18143082815497) (lf 18143082815497)) (node (lf 1026932878649893058) (lf 11006705700) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 13282196222757368004680) (lf 3383707)) (node (node (lf 14698111115) (lf 1004418176765280294) (lf 14698111115) (lf 14698111115)) (node (lf 51132458688525) (lf 9002902928456405270596) (lf 51132458688525) (lf 51132458688525)) (lf 70926621122665) (lf 1134992876326060048)) (node (node (lf 352291) (lf 93462246801416) (lf 352291) (lf 352291)) (lf 51133264076821) (lf 1056889) (lf 963856087935844376))) (node (node (node (lf 891803995751956615) (lf 136347495596076) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 94905178124558541550665754) (lf 765693304271880212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 139103053766813) (lf 3195211)) (node (node (lf 14161436819) (lf 1135024762163953750) (lf 14161436819) (lf 14161436819)) (node (lf 8486466154191170060422) (lf 115460130095146) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449731119) (lf 89620667023388)) (node (node (lf 86322065875085) (lf 1004413780731969604) (lf 86322065875085) (lf 86322065875085)) (node (lf 5302214727) (lf 9003002008747719229510) (lf 5302214727) (lf 5302214727)) (lf 8389615707) (lf 112155286683664)) (node (node (lf 10847144912192639614982) (lf 891820483057057800) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 12618104419557713690646) (lf 3211529) (lf 1117002666804314136))) (node (node (node (lf 11476787339) (lf 918834387058524214) (lf 11476787339) (lf 11476787339)) (node (lf 68723570860061) (lf 8117459186528457113620) (lf 68723570860061) (lf 68723570860061)) (lf 942187) (lf 3375457)) (node (node (lf 1237015) (lf 1826824) (lf 1237015) (lf 1237015)) (node (lf 48933166948361) (lf 945859281344233528) (lf 48933166948361) (lf 48933166948361)) (lf 16846315699) (lf 138549404860462)) (node (node (lf 8117414157133615939732) (lf 1004421478253002834) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 925773) (lf 134154915053656) (lf 925773) (lf 925773)) (lf 14020102025499227619388) (lf 102260219002896)) (node (node (lf 33538124898317) (lf 1098997064119549960) (lf 33538124898317) (lf 33538124898317)) (lf 66526426882073) (lf 3490077) (lf 1135026961187029016))))))
set_option maxRecDepth 524288 in
private def p17941 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137e26f8204979306e45e44c09897e301e2e7860c980b15d413b4c03825615841304c01894a0b0a5ffc1ed04c12ff62b58bfb826e2e9a5fcc03b05812f465d28bcd8c2a19425e0c577086d1aee292810d07bd180630086ba884f04bc2134bb3826e10d235cc4b905bd191632286b8974f0c8421a41938ac2160c0c986b10c42081252fc321028215dc21a46c5975e0562361c12b02b11b06096855f17d1174e2e9864c8d7f157c21246bd88ea160c35ac69f0d01181e1ad83550642119a2eac5d50c0d1ace0ca868a8d43127c35046ad859a0fb2354c5bd0d4b114423a41898a42062234dc2f517a11a460138ba68d0f16fc5e042c58052297a156c2ad058919f614b8bcc83ab06ec0ea467b85422eca323c2a30d21074e0dd81d2839b06ec0e64205852e08120f7c1bf03dd0b2e15182ca84830a5412041df837a077a0eec1bd03b9081e14b8206863b0a9418e41cf8376073a106c1c104190ad615082b485730a8415c4395854e0e52164c2a305910e4e15383928c6b191c31a45f98c8e17e20cac687032917fe34385fe8cc71a1c33146458d0e19ea005c6450015185632286148bd719142f545e58c8a1792316c6450c59175633e85d48bd319f42f446258d361892336c6a90cd919ce35486728d3f1ad435946798d6a19e2335c6b50cd5190635a86408c3b1ad430e46098d7e18222ecc6bf0bb119de35f86768cdf1afc337463f8d7e18fa317c6bf0c5d1a6634c869e8c731a6431c46618d4a19822f3c6a50bcd120e35684828b931ab42e446658d5a19922d0c6c50b411a3636085a08d171b0c2d046098d7a1682241c68b0905181e3468482832b18240ca46038c0e06522ecc6030329002e2ec800a8bab175400545d18ba2002a2e6c5cd001517262e4800a84bf0a4c12f42618526098218dc2a506350c7e152831e872f0a9c1cb4b9f85522e7a5f1c2a917c52f861578be097630ab45d84bb78a022eda5d4c2ad17510dc6237837083e3071c0f841f5838e07d20f9c1c703e5282e1568a0a885f11ac21742bf85520afa19ac2ad06690cbe156832e865b0ab4196436b88de0daa1b4c46f06d10dbe237836e873b0abc1ce41e5838a07925c9c07f17250e9615783a4873f0abc1cf42df85560b7a1f7c46d07dd0fb623683ec87d711b41f5421b8392086a0fcc1c703f10b6e15582da85bb0aac16e4331855a0cc2199c2ad06650e8e15783a2886f11ac21b443388d610ca218c46b086110d6235843485c30aac1704bdd855e2f720fbc1c703ed2e762368b9c97ef00fc3334bf5824a1a0c2fac6a90be91816302819497e700cc15b4bc397860ada33ac6870ce918c6354863097e301540d546a18a1e0adc32786a097df17bc35044b7896e154a170c05d09720b822b3c1c90ada159c10d42b785420ada3cbc37f0f2d0e8615783a097d704ac0ab4b4387722d0a0c4c5bf17d60e3c33b86790d7e1ad433f8671178206241ee4bed8b7e100c2258b6f03661a240ab86018c8e18025f5c12f0aca2fa61c7842497cf1a0c353c6a90d4d2dbe0d9844b08e92d4654a8b51076e2dba1d0c50101be0e825f2c0370d392e7e01d8b9e858b0d241624be380820b125f0c0d507452f7e236841497bb11ac236839c97b712dc25985b6841707041054bd9855e03541d04bd78ada09d25eac5c5053d2f4e15783a097a312ac02684bf00ce2f3e34a85e38cfa178a5e6c0ad040d2f2e2b68276979304d40c041f789aa020c0fb4ad3893612fa159c2a1056528365698121023a2832569ca290236284a52fc30109360ada4dfc9bf14be04745694bc78b56168c2ac464f8cfa193a0eac0c900620ee40ea8bc58bda03d22f7c67d0bdd2f0e32885f18c8a17c24fac9f507960ecc4fb49f593ea0ee45014bc1880611d25dfc5c50b252ef626d8297015a08125ddc2ab08de11b41704a698242047453446298d5a18a25dcc4a116ad2ede06f83a4847f0a5411f4bb58ab6192a5d9c02905691fd61f983fd0fe908660108b95043209325d8c07d065d1e5e1c583770f2d188635f8620975f1a042fec6b50bf92eb62b48567092d02a626684e4814b029400780a888bf15ac22f8592975704b42134ba980fa0cca342c6870d09061623585770b6d060e0c181970309074e24e81d2974f0744357c0650bbf18342adc6af0bbd155e2ad85a50aad2e960dd81d28baf193c2eb8ba38c2607425d0c537022e093232ec65d0d5a19225cfc34f0589075625081d4973b14dc08b83ea8d5706cc0ca84750c061afc33f45ed8c221a642f645f78bee1a1c355469d80f6028230cc34b1429033e06880cf0355165e31486ad0d390b0615482c08b2b16542d1859686db11bc1b645db8bb6186232cc67d0cb12e6e356865c8ca70aa416245cb8b96194a5ccc6530d5a1a3a333c2a91731186e356861a8cbf195432f463d8bb618f22e9c5d30ccd1a4625582c88b9f173c348462b8ba618aa32ac5cf0ca90b0e15482c29733129416246178d5a185a5cbc4ad097d0446088811500412e56089810f0041064e0c9818d0ac209842c1863f0d7e1ac25c9c1c503e12e46202840307e61fe25c7c199033e06020e8c1bb03a11f9e2a481210fcd2e362d1813504e92e2e1c5878897130e043c84b8780aa01640d54a0b80762e1a4cac02b132a008c0138a0a932b00ac4cf802d132500ae012802b006226525c3c34b0589) (ReplayFast.packedGroup 6 0x11ac2f987e28a23263c4af89690a22150c4a745e1829602fc2f080988a2325a465c8961076210742d485b30aa6108a06ac98d085e263c2d485b30aa203544af896912c615041de8423083a32e44b0442388d6235a204c42308421aca06ac5b3085e16a42a8898d131e126c0178cd9198219242e580d50a2215044a088fb009610240608c7a9283263c4a08977190a23ea4a0c46d08de2504170896e81ab263c4c582fd005e126c66c8cc112fa19442f285b30b5215442888cdf01aa123c651840d18e22402651c46d08de328c4b94cdf931611b4235898519bb10741fd88cc99b30f1c1dd898a8a2314444be898b077632e423589850b5f107446b40d588da11ac06a4511805e126c23583c71982193434c88d7087e1442217ccd919ba26344bd8cbb0b5e337c4b38983075e10ba66fc08706a533765fb808706ad336e20e846b08de22fc1bc87ac99b332ec043819d034611ac491891d02fa247c20e8cd911da030439c4cd9923a248c65d891f010e16bc2258357085d335e24e802d03a1335620e8c9a914f11b41bb88a68bc3178403248bd87ae0d7c236846f080a22f25e6cbcd03a1334e02984af05913346236846b073e2f7400b848f17751e86236846b08de1e841c787a2997b16a42d98cbc999f16bc2d4846b069e118c23281790b1d3336060835f0f45332e235846f0106135419a4cc98692194a663c0c10e6d33162c5846699870054050465388d611bc197832d001e121c32947e186e60ddc3f242dd8fc20dfc3f542db88da11ac23782db05ba123400a83348baf00d42eb4cc1868e0ae23ffc24d049e084c3f4c1e3092d1f063e0844108a21ffa26fc0b309bd179e236846f0fd20ddc3fb45e18bce1782204c409130f261c18388fa997f0ea465c890a81ab03541d24cb988da11ac65c4cbd8aa62f7a65dc4f517b932e606a839e996f14ec20a482d8a762f7a2c2c5bd0b09209e416843f104d2f9e2bb814104ed1ae602e86b88f8b1124283868717ce152a3e0c7c50f8132d617e849b1911322e038833f191532ce0fe89c489db13b4277825e974717a45d1426384c607da1cac395000e0b2a217c38d087210bc20e833f116532c624e81d0995f118c09b8468995b10642958412995712ac17a804d0591321625582f5190932a62b6858e994f12b46124ca589560bd425f47db8a6e1f6a651c31505b5266601680271331327e066820d193e0742650c4a3006a2e9264fc6290c15326e0668c9a993b128c01a81d08baf175c15c4c9b89de0e5a039c11d00cd013e1808066801706f4039804f0015326606a80fc992f121c248851c992b00540514c93856e174e2e9839499230f7c163836e991f012c0334c8d8a86143a645c41d063d191e1838646990b01346424c538c26178c6294c898a9212fa643c313058532161af82c89907047c07a4c81895612f232fc65f0639191e02684ab0c8d31fe27a8bd298fb2e945e6cbcd056931ee01482b7176a019263cc0290ca2192c2f285cf00ce094c5694c5b83e6316c0f84c7786022b4a63ac0cd0b9117de2fb812498e710a41ce4c6f806a31bc5d24c71809a019a61cc031023630e2637c60d0b9e3102636c103174931ae026811b00cd01be037809a98d3194430a81d28c8f191c032837b0979319e33a868a98cb009c0e94c6389960c72630c49d1812074a62fc6550b99317625c805d03c9311e018811b188d316e246801503c9316601a84a317a20ae262bc615039d315629d841898a703040324c5180ea132c18f4c4f894a2e7a286c6110d321432626c4f50a39312e01d86528c1f183c04d4bef81ea2fbc287460f8bce183a624c07b03e1311e07a85ed03a5311617a84ab009a0b2a621c03101ea17b45d24c4185d212ac5694bd987c22f6261fc4ef019a0e525f0c4eb0a1d226e27a8be08d130ffc344478b8526158430444ff89fe0e2c1bb878a89ff1e441bc889a89f713fc27d4c3d8ac2160a61dc031039930e60338c378bbe2e92337c04b0052019c5da82b28be7148408381b5024a17cc33783df058e0c3a61ac1410aee10ca2c0c5bd0b0130ce095856104bd300e14081ed180530c622881588d13041c29083dc8c6b18d43444c27972a0084108824c9427047453548a9836604b422086c58d8a11d23fcc1b3184d090612981050a4609023efc7df163215145c247df8a82152458d43f998621fcc20087de81bb03741fc415382a2054c50940dd881603723edc11707dd1f1621f87c487f30fe4454840d0fb50fe61fd83fd0fbd037620483f90ff1036606e80d90355228e2058405114530c620484030fb130be226844f088e20b2616c135035530ae09a8276919304dc19384348f4f1e9c3dc837911911e9e1c583770f4d30a60dc829117a9109e2b2842697fb116c5fe4c2782561594220826118420562319c10d0a4a0654319823e984b012c0ef4c1f8abe160a35ac449036a1ad21f6c11707d91ad6202858188ea1ad42c0419383da064a5dec1ed177a307c1304c238c020562610c5ff0c85307e3208622983b00dc0504c1b834210d260cc09b0bd6194260bc4bf0b9e192a60ac6b508e92e9e2b58ba698270b441b54c118bfa0562315c0ed02a9174633c868082072f3415b410182060404105862b0ba104ce09881330041303e09b8180981b13d45ec4c0b8b4a16ac2c9452f8a5e16da27dc4fb0b6d)) (q (ReplayFast.packedGroup 6 0x6ee1e683c3197a262a0a5c1bb01ce02ec65d8961093600cc1e1897f12aa052c47c41bb81ce02ec1db83ad12c60b1c236830f0825052e5ef811b0a761a6a073c0e709122f74252898307722642073c0e30176052c19a8b9f1992265447f8937009a0bd4151849d01ce30dc63840e7893a06ec16d811d01ce2e94305860d0b92173c25f853b17be25dc038890c866b0cd420e898c866b11b4235846f19760e7c5ee801b09220cd421183cb1272240420f897c884724cc47e8979083f0d7c6328cab0cb2184a0a5c0bb0296107a210c02518d5107e02082c301760b1c65e8312829732ec20f898d189e332448988ff1306052c4bd441f997610761d98982817711bc23680ba882f0c2c1a34409893a311c0038c3887b700c45d243d981920eb464143bd806e1294643439582ea11921c9c46d08de2544170893a86c700d4636436180f607d21a9c22712490cfe45f8449118d0cb601d82c2863f11ac237834b17610c6e236846f114e226218cc2f105d2258a157c92503bb08a40ce85a9053d06fe4bd841d130505260ee883480a3006c00780fc801305244c78925126e002424c831a8013263c0048925029224dc65c89831996251415782db08d611bc028832d098a194c4b3802f037e19241a182b4837f0a9c0df848309de088c4a4405180a20cdc4c78009124a052449b82af067e0ad44b3831b055e0d2418f86930d32263465c898309d20ec418c850e867f249449b82af0c96173c18fc2db097e25642a1831b845e264218cc54312b105260048149131d0b6e236846f095a12ac05d4149855e332c0a4802d11fe032c6298cb0855f0b8c16d82ed12e1077622088e2829307f44a2410986be334a06ac3010cf5032e236846f009a012c05dc97105c2250a004c009124a16a40ce829f1972260c4c7805108d609e40bb80cb132213a42338579017624dc24c895903a6150c28640cb82ee11ac66240bf860231e205dc98f0b5216cc237822f0aa608a44ae894d0a861e9a028c02311fd0026043898f08da06740d1846f085e0024491891d11ce05f449382a500e20cfc24c80bb123200bc1e38cc10c9219443258617173617942f585cf01960fc406a8051063e120426384c90292246c170891511da012c18080bf0b922b4c03381df021214f42a1853f0b4204920a4c927124624641e38499005e33043248b9b067e01c4043819d034605f41f8805106be0c6a028c0d5078e12640178cc10c9a1a6432485cb054a239c236846b083a108448f82af176e245c0e084eb17c214f429f8483098e0c64345867502920f6c1ee82e900a20b220a4c46d08de110441140d588da11bc25684ab122a0b8448d40cb924e248c48c83c7131e16a42d9846b124215442a080cb11ad02ee493898f0b5216cc05d89210aa215041de84230197110441540bb8176247c20e846b01aa23b418380ca81ab11ac237830b1236333447640bb855201c4152846d08d62edc48b8bdd073e070424780c5002e2eec476891b00460d7c02685cd0caa32aa004c42f08d611bc4c68009197225ec05d80d5068e0c2c0a4896d11f20d7c060879f08761e8a0a4c42f131a00244bd80bb01aa0d1c0a483b103b90d1e236841283bb0c2c4b9890102970d7c06087a08293263466d897a81ab32e42d485b30aa211c4235898b12fe0ec42d740bb931a10bc4bd8cb9105a02ea065c0c10f1d02ee236846b0176262c4c283a719b902ee4c7854112fe0ec466d40b18162150c2a089568163262c2a4895a81330d7c45f4009931a10bc4c78cb90a220a8424d802f068e002404c897512fa0ebc27482b90c9202c424181bb038224bc1118946816311b423784ad095624f4170896a81330d1c017898f09360a8465c846d08de01c406588eb130a02641e38301058a02c432486510c96172c30b8b9b0bca17ac2e7831f063a02fc21080bb12da0b8449f84ad0096329c0ee866f097e12f429184db020a14fc20440bb895601341b080ba81970d1c01783af1916197415c4099997223e2004c98d085e14444c78cb908f600244ba898500e2131c26488f91972030404c40bb859612fc033853d0a7e319c3444099868e0f1c058802f09360ae432885eb017e0c0432585cf11d602640a48c7718f614f429f80490d6502c6180849b008e02ea004c47f08f626342178511068e00bc4c7849b010e11b423783af0572192433280d511d225f447b83010162326c1c983970012001c0658363072a24f41708352817702ec63d40bf868e00bc0a580bf01310d4e04380c106a60c3c3c443958602192430b8347005e329c0ee85e118f202cc319436388d611bc2f940b1860223a41a3802f09360ebc15c864b0b9e192430b85cb08f611b42378563083e02c4655896b05c224f40258ca703ba19bc25f8c7b097a148c26d81050a7e02ec05f86b281630c0447484dd083e158c1a3802f09360ebc15c864d0d3219442f586490cca172c23f843f0a1614f429f868b0cc602c41b1847307b20e52058c0b1082d11ce23981948b4317e42d0439588fe11ec1ca4417868e00bc22084168be70d4c457441786f2026206ac98d085e14441a3802f131e126c1d782b90c92199466a80d51296088c49c86510c2a00bc0e940d588fe10bc4c680d50a220ebc1a3802f131e126c15c86490cca10741c9864d0d32021c28785430a760fc4236841706a6) (ReplayFast.packedGroup 6 0x1ffe48287fe8fd3241408b87c511e21fa2037c1fd00dd160e2b0812b02af055c2c148e9824e23a249ec507080611242c046a58b721034352492d8be21a5a2dac5b5125a2fc40f240df81be0e8a489c20f122609d216cc2d900bd24ee168805e9273066412748d788a2235a499c419162924c61f0830e867b0cf453d492f809a1a42496c059122924a6494830705da27aa494c9fb05de2d62493c3bb184d227e220844b113d248e1f680dc922b16b42da85a71229247e03c80770355247601d80a09237003400780b89233133c0fa4917810206aa48acbdb03c91fbe1db82a087f70fec3f74913833e0932487c54313f5029e053801b01f9242e129890a8b1b158413e858c918b110409686aa8b43114446285a0921b133c0f9490b8b7206bc20380ed0a0e17da34ec0390d3923de0768bec8803101420087c68fb3123c24884e48bef041429185f68ba709cc2e982748fa323dc3ec87d0921306d423f4905838a07241254903899e0d82346c53d0abe19e434643a789c60e9a10bc21704e924062d385b10a26154a47ec04700c923de20187d90f9123c6109824c91df10140da80ed17ea2dba476caaf05d62aaa475c0b9035523a61c6843691cf01fc0fa4601825617f40df41578c02055a46bcc1518790f3e1e7838d0fb52336076815a8bef17dc2a548c98036005c05c4251822e09422c2cc150b09231e08683dc8e970e2c1bb874a918b2ebc23a48bf8b4e16c42a948bd8b7a112423a48af871e0f72453c095089e228a11fc105047d1736032855b0b99228e0d986c384f61b0a44ec52107bd2266082812490bf0b84187482b86020bd45534823895631823f1c3fd119d1f66202840d10bd1f1608b824e8f4b009c016899c85cf00d45e6406f805a2e8c0374187825a308c60f415d82ba27f44f782e713cd05760ae8b3d05e62d2a0aec2eb05fe2d6a0adc15b030e05723d1cabf13760c0455647a19632275c1808b0e8f1f0d3c160465d80f219720bcc17906a11e263c4830505ee26c23c4c9b705f62aa2359c6b31002101446d46c1976a01aa35ac7a506e61e6a359c40d08061fc233ac9f1140e0ba44f4453f8816103445543f98a7e0fe2337c5dd00c9108e20684228cc70034661465d82ca028232cc5a70b6214642a94655804a26c2329c179014918ce2a18b7e8bf3006c05045eb805217aa2f9c37910ad17ae03285e7976a19ea2f0c07b0145175e5ab8b69067a294a05dc0c70175174e04081f48b931cac3a2827f0ead124e2778c9e8433124c10c45af8932323223fc5b908fd16860d98c308b1b16f435a418987f6062225ec3c109790ea60d983a88ac7128c2eb414b8882052a2a8c4ad196914fe20688a28a7b110c36044c78946131a1ddc113077514460138cb08a1700d44cc44ff84fe30ca26ec45d1191132622d8ba6858b11745fd42a185420b12263c0350569035624d80d4897b127c17f82b6890710a41994481864a02d41b543ed8a6e0fb223fc4030f8908fe291823e88e70dd427f4471826e10ca1fac56f07e910be0cf819902f90fd609b839908ba10ca1bac387070a0dd43d2405780ae06aa1ebc387070a0df43cd43bb83c2093a172c3bb07ae0b9417689e487af0f5c1ddc2fb07750f5e17289de87770c1c1778b3a85cb0be417289ec8753110423a43a789c2125a1a9c4f70a390cd603d81f8863f169c2d6858c863306e414f414b825a052a0dfc1b302ad052e0d9815881cf129c5f140bb89d6082a04cc099131232ec4c18471017606fc0a583d701ce038c004890f1992242445e85e681cf02ec04c82f107ae0b1c236892501ce0c4c44e41bf829632ec18c80bb189e06fa18dc4a5189506fe18f898d037e260c236846b07ae0e9c4664319813226220a5c09913120d4c19a892519720abc004814b0936026405d8319063624144858903197e13bc06683d7006a324a18dc353066a249465c80990176052c1638311055e11cc05d831905460c6c4948931085e0f5c27780cd0752174a18dc925093600d41dd86490ca2192c33285e50b9e310418d8c7111f223c41eb8c3e86370fd418d43bb88d60ad415b8337072a0eea239c49b01760c64151840d18821a54327842f006a101415b442f91de24c41d482c487770ea41dd898086a70d4c19ac14b01ce026405d8319093600cc15b864b0b9e19442f28649058e11b41888335085e0ff444e442f8b9600cc24d80990176191c47d4335813202ec163831101ce0c643ec414b829632ec4b0430d8192310a0a5c14b017602644b183d701ce0c64236889d01760b1c186414b8132258c05d82af124a24b465c896107ae12744b180bb06320b1c23688f50622009c44e840508061a6a04cc14b12ce11cc47f84a5085e32ec07380e301760bd40ce81a3013211fc1af8481199205f4489833513191206497840912a511fe17a82db08de32ac3cf85cb01820e2c3478903093a12f204cc46b08de2e7c18f898d12f606fc04c4473817623fc02682f5094a10bc65d846b08de002449b8913004e2e7c18f898d12f606fc1af8cab118a196c1c585e500c910be0f38942883b0024489414b883a02ec24d846d029624da20ec0bb05d20abc019849b01ce0adc32585cf05b61072211c5bf1151107e46083790f5d107641684be866b053c66341bb989e333a0a5ccb718dd039e073814b037625a41e28cbd12c5))) (q (q (ReplayFast.packedGroup 6 0x69414f83ff051e1bfa1ffc6fd1936323464586f30ac216e437d857f0db6322c37982930d6e1ac4339860907fe1364163836f0de915fe2dd857e993709e464586f30392070c119823119261bfc13f86df14ce122a649cc29003d323664686df0a0a07240e1828d046532360a285050392070c00f8236991707240e3828304e51bde48586f687bb16ac2d2828307ba09d2643c3e10d7109c613a82711907134c1b04c798a9a153c2db45d587160dfc3a444af895e1752155c52505551b464d884130aad0aa61548c790da131f62de847498f70a1418c45e78052179a5ccc0ed13552426291825312110aae1c788c685530aa4155830e8e132e6465246d18e121b425f5c27f17d509ce1388273032e168c14f4c7985520aac1724c77834616da62bc52d04951a8e62b86a298df16f446245a18b7a1682335c20f049609242d5866a98db0ce44ef4c6b83ca07a2634c0bf01a91c261c587088bcf179c0334c678aa6318e2d5858e8ba309f40c9453d88a206cc2de83f30a7a174423a4c53882632b41f743dd832e0a7a1c8c20f0465042e085839107b9311e0cf819902fd31065988abd03f62b8a098c13101f205fa2fbc507080e17da61ec1b9051a05fa31ac1b50d4a18d411f41678022003c0b381428d8b14642ab444f8256113c13d80950d8930ee22586c491d7247c4754c378b46140a619c519095117ce2f9875298630f0c1b14c2b89ea0e8a4bbc5b10b4e15624bac97512ee2ab2319c63316f52f8e2e38be2984f10343e74c258b8a32a25bfcb7f151a0f0454d4b7f87860f345bf4c2383ea07c460dc4d304e900be1a1802f05692f5e5eb8a4e95770d4c1184aa380660ad2547c4eb0419295e52b8aa3151e08a45964aa3845e08ac5374a5795762a8c1168a5686c7128c1b147eb86f21faa105c4eb04152f0e5e1800284a314dc1284c198852037a60ac12118e1301e25c8ba103c92f3e5e784be89ab020c26a81f497df13d421483a283ef07c405a81f68fc305fc627817a8a5f11b429744fb89f6086a274c4e901922fba16ec7e105b919ae0cf827487a711d41e9866b0d01085e2b8821697f715b45df4bf58e3e0e2c3f8491783e201fc48b4bf18a2e155a5f1c52d0ab12f8606f87da868b0d1451c4a99819a2a625eec49d039d2f5e1a18b52979b293c2a18a52978b28740fd8a229137037c44d823292f7126c4bd4bc18a5a09325ddc21104912ede099817a976b2b6c55681fd14710d061a183411499207640e8451116d082e256823d097e1a3c30b862903be001c10549ed808227b22eac1bd0ba901be060806e8cf3306433d45858b7a1612288c49d0a22301c652458188a206cc2c04671850e2f5a2cdc59b0b320e3c1ee84250cf219c2362c1b30d8904fe1108ba0827704fc09d4bb18456089413a4ba7987600c40638bc4974713cc27a8470970f05045a083a1170d2e7e2b58592972305045c3c57704e91ab6295840f0d592dce18784188917122c24a851c857f129415f4b6382c603f209dc13b00412d6e1b4836b0b6206941f74b5986d20dac2d68c1a968305045e0458384fe160a585c28f053d15be2b78573092d2b6601f82c2803f004c00f80fc89070f84214848309220e72560c03901412abe00b80fc955701f40514aa981820192553c07700fa0db254cc4ef041526e62a48309098501960118064817f12b40258649017e185c61241f7921a07dc1b649b38a5a16da4d8c52b0aa523b6009801d014520ae5c381e489fb13f441588ec89fb26e44d882e9136513e627e84f90b6d13c627984f10b6d255e4ab81aa950b14a4293849694eb32b42a94a678b8e250244ec52b059a1ab40d2836e87ff041c1ff889c92830a3418c406b8b8a2502034c06b000201a251fc289185528d607d809f0305284e25a85b693db129c16145ed80622e942f680ee93d713d41ce430d89ee086a0c3c1b1050202340c342c1807e0b0207bc099131d03ce25183b70619000e07b800301e5062621d818889cb133c2724977894625da145c56d051523c629888f0847f094c11f44bd805212f23e2c5370f8913762b984dc8203041408048d1961e0d0c51648498b7e11d21fdcb9111a210341fd47c98f92102c42448598f920ff442c47cb87e610143e5485190a20ddc429496d957e25b452749e193c20cec1a18b4093c328e419c8a3e87db0b341f649df894600d463e49af877228d24cccb73076e2a623f1c7e30fe20fcc3fb47e3880a1f8a272c4b309c90d9624e82f5009a0d924c8caa1145a07f456a498595c229240fe8ab893070c041758b62930301d463146a1878e1a824bec28f17a9175602985d4820732742518035020525ee24f8ac0928b08e44a2823292f312745c2497789362afa4bac49d09462d4a4b9c973134a269c1da89ae92e725cc1e683b713ed25ce4f483b913c125c60908a1292db07f4573496b943a127452746af933a32cc4dd4365804e1abc5d240a986ca02a24b4ca7502362c2a4b0caad15b607ec58e46c18cf600a4360450183f62caa06fc50101bd257e01889a492bb08c42c5823692b7277459a8aa5163a00a463480d485170a2c13b495394662b640fe8aa4929b03641cf44df83da137a4a5ca85076a29da4a3c12d088206fa173c4a305cd251606980fc8c5706bc3154943823a299a4a0c5170aa5234646883fd0fe524fe206840307f5) (ReplayFast.packedGroup 6 0xa960d0819b02fd09862d585a30aa5097e15780a28483034c010414b956228f40fe8adc827b09bc0fc413984022922080c451087e205a075c13d02720082072c20f0506190a005c56503661034424867f0cee2eac152812d084a1a042fe863f0d0618c414985bf029606fc130825f09da01c407580e5020230fc3558669001618b41208a988adf307c32286be8ab70c2c643455580b2015407b455186020d8a27cc04d05ea13e227dc499172d13e608d802500cd13c613580f6878f127c5f943af89e20ebc54383c714e50ebe1d783b114f913c64a58a9488db15b4143859088d7020407b44338a5a154a20ec56104fe160220bc1b9026a0a140bd432f86620cbc268843280af14ac20785588013002402b4395801215ba1c9c00918f10d1e00488ea867f002448b42db801213ea161c00912990abe004891e83bb002427c41bb801213c20d5c009105506a600489b2834f002461640d9801203620d1c00917b5033e00480ce833b00242db40f7801206aa05fc47b063902663078cd6801323fc04c8009197902664c485b30b521554004c1a301c6002407b841c80130cdc04c8009017e068c0ce86d712cd0676013803f094a0b0c1718989131e0b6c0ce41a3817e068c4c4809917be263c492853b05b61b4a0d1c46d05c6104c4c340bf860a02640048121017d06764168c6081ef0cfc4c6846b0729026604c8936817713bc1064073804e3182004c1a9034e16a4236819d034616cc00482e3068e255c2ac80dc801306740d3800911e6026449581a9034602ec36c895701ee253c071898f00e632f207bc33f131a105c0dd898f12a2241c065c0c106c902ee05d855b0c1a1b3a05dc0270e0231c41c94009813224ac47981a9034e11b40ce81a30176255c0048414817f263c07b870518c9002629d8027067e26344c7800905b6241c63081bb0602253a05dc5a908da16cc1f8855907f502c6275823d0176165c2d74099813211b405f81dd082a0fec49086dd131623ec012898f093202c434d87f312de0ee4668897e817f02642d985a90aa502664c7895903ba0abc03980bf11fe0264157811b0196009403385dd0c2e329c11e8225129102fe23682e313da104c376407381320b6c65d846d0066126c03988f90aa20edc209841505c61c0a039c49b00660b6c23680cb060201cc05f84150a762b4c34a85e30c9e019c150811b076e255205fc1a9034e06740d1895712fe02fc3f74551806623cc47c88fb0aa224b41ec4217842e125a382c5df0e011c0e29d8c17056d01ce4c7830901960b6c236892500e624fc5e74701804e323a370c01b03f115562aa86e08ddf031c07a46dd8352069c0ce81a30db91bb64b1830911e91bae0198bc28dcf1cfc21f87388dcb126c01982b8867f0cfc2d4819d16151b8623683fa8dbb255c47d811b12411b6608e811f11e51b5e4c78c6901ed1b4e0188c608d9f31944c746cd90c210fc42d446f889210ec433433f88de0cfc21d843f11860de43d9433f88d611bc3658379067d1b2e3d684490f6d1b263648449087622e2364c8b7087e22ca35bc00d19291ac62018b6e8ca71494463464387ba244c12685a30d6113a62e386b11781136652981fd15d1111628c8513092d09463848c448493046c27441c5843608845f34193869a194a00ec01f003a064c14786d88327007c147801d003e064c0d8828d0dcd064e00e801f03260a0c3834193803a1bbc0c9812b0dce0a3400f419384a202b42228251052e07240e2819501fe064c1248700888b09440f6801f04f2189c32181c7840a167c5ff4193820a1b7200ec1c7088a1b4c36b86cb0b76094426d801f04f20a0c14686cf003a064a222c6d70d9616ec12884db003e09e4141828d0d9e1b2422c8192838f007c14681c7003e007414182510d9a0e2c3728705011a300c61088a2803b007400980a1088a10e435b832106ad071e1c0801f04f209443758283051a071c38186e10ac204ac5de41c7803e1bb44768283038d111622284d906f21c32222c4d90dad071e12881c70e161c1404881ed1445016e3e5885880af016c02b4187888a061a3f4c1410aee30d41d082748dff02dc01046a3836e24f2304c4a10d4616ba000c001000e03d21cbc0c9072d130e2b5858e8983157c21f86090cfe31f223bc4c308ee1302039c02500e515be2588a1285530aa42b7413b855204ea37ec2a9176d04ce15481328df70aa454246f985521ffa37bc2a90fd11bd61548926874f0aa41d346f385522eb2378c2a917290446154811080430aa401044978552125a374c41506251a960d986a48b4306cc2d046e380ba301a24ac40f1139086624a82188dbf128c4bd46db893a0f6a36ac5c71615043e0878bba8d4b16f446b41018382040210cc531043116d60d786a4896712cc2da41c3816e24ea00fc01f0392070c64982308d9b0e2c37646b788a210fc37146618cc2260200fc1c3039208cc00f848a8497092c12485a50d63066414f457f8372303a00fca670392070c00f823089b30e2c1bb86d487ff15ac2c842518dd213641ff82510de21b6c26c86fd04a6326c58344d98d9a071412886f10392007400984d914ce1b7c050808d144208f451244d9838600740e3801314ce02844c843ff8dfa094437886db051e0a3437f86f70dbd09460e481c504a21be462b824b0492147c2d285b10332)) (q (ReplayFast.packedGroup 6 0x2de05b8c1289c70a145e4430389c60c0a413c28718491fbe0d087ee8483133c47341c983920902322c5c70c89147628e88268e0b2464483441f883e0e2c3824963902e226e168894c8be71d2c2f9482591360fba3b6c87b07161db2042c19f034a0212299c825071614cc4124959826606024abcba10829255644e824c921f0e2c395490784da06722eac5d507020dfc3a946f9836a241a27dc54309f5070e2d2890e8227078408981c28a6314c437c4953861e31740f44951963e2c8c56b8075158d253e16784e306d10b7e1b6836b09c60b7a496c6ff074e0db244bc36906d6015448a43d787ae225a36fc92d0dbe2ab24a6c6ff06dd205e01086ff102d252e275850d8a1a073a174c2e91391250e4a182f905f6281a0b1c0fb0222058a447c38b06f2223a37ec1b90df9225e44b894986fe2e22014c0290066267a35ac6b50f2d1f2e0d0819b02f50bde17b87ca928727a41838b548d17136c345493f8b7e16f42e088e48dff02d437f493b874e0c0a44bc3d71716225a49bc0d705b51cd62d384ba8a670ddc39a430385ae14ca17bc30505ee0c0c4f2416382da058c07b4085810a0442496c6df1771238e1c588e29257286c6288a18921f16ac2d8852e91170e2c1f984050e411b8613d8281111519d633a8983167e0bd45aa426d89a609b437082da886f0aa421b46ed813a243a36cc6d90dda26bc51d44dd8a8a152452843f589ba0fd424b49278de6163a235c07f08d517e600885f8924b13545a040258a861264012492386da22d405b82de900b08940f4427f900a09fc42142d9822a0b62490c1b718f9247e4d483cd13fd0b6605b82d890b3216419a49178b4e2a9a44ec1a51139243e0048020920f06dc0d9870e91ff07741ce48fb921e27fa0a1c017028523e62528c4c91eb0a6c133819c91e70b5402f410982122ae2145cbd5032e0a2a0a1c01502861552476c00d155d20b64168a2c91d7014460e486790ce2a82417cb07105e2a82469c29b0532099c62d890d1726067412382649197035c10d45418a8228ba45cc5c7063122d61d383688a3b112c224851c9163080452747a984fa1af21a2c341068a2d3a386c70d06ee0e2c3d447fb87e610143fd481d89422e123fac7f511a51fae0cf88b88fcb1c741c587ea8f3705bc0b280f684d316c4134473997c21052386c7bb06f2232a1b9c37310ad035e06b881c875f1c341d783cb0e710cf619e8a1489a3127460481d08667133419941bb8fb206ea266c4cd09a110a61a48666873f10a41cf47978f2e1e6c1bc88b08e3b1c941bb871c8e3722d43a6426b8e360e2c3f2414d948a053454441f984d607e23edcba118321f6a46bc44b0892206a2eac5d510a522d61c5885c8a0716c42d68503074d1e663cc838b1169209641283790e75231e1d3836e9187309c43448b9833205ea45bc2f3182900961dc80248bef16e42fb46fd803e1bf20e2c4f703891bde29b86f68f1f00ec3c746a983661aa2236c5c508d91ac62df86b08cf300a433c45f784a617da0d3cc4909aa069c0b8835090432d2c1a18a488de3093448286f08e730ecc39c8b48903b036c07b470d96a21c345a183ae8f9330bc40e844908962082005c441001514be297819c8d4b09fc352440188021f222c9c5ad0b2522ce07c80fb0041228e15d830e813300b404c442b8856118a44fc9d915fa046c536413b827610c244ec19f010a1bc240ac45110291af62de86bc81fb033c07e48318c5a1052384c4510b0914ce29984ba8cbf14cc38444cb899626ea080c101113e206a28ec43b1061132e26589c48a03254c5e281ff04022a72176c485091e1472124c24916c20c1c4f7424985da0bbc5024025804a0922265c1fb13b904262808ae080eb132c03a835f0cbe0422433cad503f62c1a42dc4d303e512be15184ae90b3134c0ce4139965604e455c482f840228b2416cb0703fe2b52278c11709e22e8208cc52b02311c0e08f812113411b5e38186d6885b2ebc0ad40f3823603ca0a4c14908a210fc41742698b5620b2132c265067d059e134842d02cd12de25b85530a5a0792133c4d304cd20b626b85309057171c02b45a9802a16a2133c26703e5205e192836c87cb0f9420a47ff948e150c52544338b8e10ca3f9c11d13ad1fbe0cd88e7091a06aa3e5c9fd16960c045bd47c187e2248a39cc3c9075d1c361d783cd16a114be2978533092d1c2e53a84188e130b4c25d45e180721782383c39b08291b2e365843b087e1eca128c4990a8609422bac575092d1c161bb879e8b5f16bc4d6811f13f918ce3ef86328e0728344c9811f13351c0654b8a7b060226b2376c3b7079a290a36ec0d917a51b665078a17076a284236bca0d132d1506514854114550cf619e8a828a6b10343d845318a6a14c424b46d3855204ec21a41f983f2124410d46b58f2e1ad2268c4d103391ad61c086b48d9f111411b46bf96fe2d2a2d4c01b0231099613280f68b2f16a409085968cd301fc05c46438c8619a459b8545165119a62a185491659191637d85528c872c2458285411601082e2a18499041518b618783e70629183e2d78b148b6f298408d8ad0884b10942d5806a8b6701ec13881f0814301e405045af8242046c54645a99346047c4ed4597823629ba2c0c9d512862c022b2c9c30236298a276c11b0f81109628b85c30b1d085e00f81d9042d) (ReplayFast.packedGroup 6 0x1a9c0d281708d4f195c5fc87350d691a2e330865716b21ad2197c8c7065d097e0b7825e8cc30c2c1eb446f88de1b32203c41f080e1e9a32bc03b106111c62d1847082ff06e40bf435f990a0d7c33086568d0b041c45746318b0e16240ce41c7825607b40e34605982218120d4c7330716207a05cc1a9034607a202ac055017104963aa81250e850d1e013895e85df1b9c22884410f6d01c6177807083df04cc1a34129825604a40f74247848e03da008c667002231fa200c40100ae016a2a5cabd07922972296c5150a360e9a291c1c90de111fe29683870e8d04962df8711081a06d40828253024a1a0c424847f0eae148c13788ef0e99148e2e2829108be1d4421d874c88ff148c23f41258a46094c08285bf081a06d42fa86310d4e049411f854b01c608242828235051e0a34141875704de1d143a987410d521584342868a88ff11fc3a6410d821a0a54341867f0ce617644748652902b235c40a88a491c7046c06483b318851bae1858c0082a30c0424d811b079205443754871851e2efa24fc17311d50ade24f82b682ff04d4142817e8ec721c41c5876289a7134c1c948d989aa140240ec1d310390ec64fa8a9b076226aa35bc5010be514660af88b302d200220d3c07b11b2238c0f4836103e21234489851903ca248c0d386b692470d842468904834f2364471807b03e22464641839306c2123424381e91226146462e832d03ca01643f781a6865b0c4c196491386c2123403d81f11906246414489050b8e06a2482c66303c9238e46c8a670d39236603d8c9703e9226e18583508a3b1474220844b08a223623ecc0e3046907763ec81dc913306bc44c48618a2a146c24b43c187820f0c54d484782661f82120c4d5048120c61a58aaa8aeb0bac497452d8e8e0e143a94519803e14b433583911226078c28c85130ae920265298b3904022b0a0ffcae903fe294a345c2970d15201e2a18a9a818f031c07746ed89ea2f62364c3e118fd19362a18ca48c9729740fd8a6489071bfc1b5439f87c20e7a15bc2b70c96173c32686990a1e11f4569439f873e006c24144bf85f619ea21ec43d0d91081e26d820680e3013403842f189560bc425f42a789aa25b2075c01f01d5054e153815284cb068413244478886201a00cc0190dd910f6223843c84db168c136465f8892197a334c28717f507e602a866881b7036c0fc471d874e248a38cc90512a913062de84c08ddb003444d4691803e256233cc4a1129509b62d6826c8cdf007c493465f836a101463e45eb88d607d21d8c3b1134d174632f84148b7307b413d87f88b5316ec2e8457b84de2024228886088f31c641c587dc887f107c224870c817f2f1c4bb84d680e301c401180c1017e19ba1fac5eb000a19e21f7c0c1060a1a421f4c04d18be31121e8c749070e211a164c55f087e1af20bec1a1033605f205fcb9b0b9601341af80bf0591070608881c282a7070463a407591d6088c114822f003a00dc0af816901f201d40ec85b303ce0f4418c824b0b46169c1f7807700fa0abc2d484d707ea0fa40a984970cbe24ec23943f586220dc423943ef803a00840048311003a253423943d193da039c376831280eb0fc407c816902be05d41118229045e007401b80e30b6611e40518021066e00242aa8a67063230a44188419082a16942d385b90562129c50582e312c604541fa83ef071a1c3403a897b0d96238c20f407587a215ec03a43d1883e0f443368683124231f40da871c906300245338b7288f305a404e82af01ce299c418841886130c2423e8479191109061b4824106d505e60bc835487732d1c5ab83b914f509960cf826481d703ac5e545d189b617422f6c45112dd018600380610bd92636252832c913b2274134824e878f0f341e3498b8dc61ae22efc6db0236177c034498999020dec655498785de30e2017c2fb005d260e060806885fb260c50389e905fa27fa4c1c98305fe0c045be498396aa0c245a649818b4a318a498c3f91265243e1fd8415162917362e680f68b6f16dc4e04183848a07920a6c183029a09ba403c12d17d104660d4811884df243c4034081867e09bc04084cf0ba51436250850c8b27169c2c9474790960e2c3a340e1834203820aac1b1011e05520a9c5a5186d053e2df8930829b053c0a9814c829f29bc518814f164d24c62e0886880eb2d945748b6900ea2b3a258c34f0b2902a625880a891cf25b418486ae85e70c241798b608dbb105449884188b9b0f8c36e44ad854601342e641df895a077a09ec8e718360cfa040c08118ee134c09e497f97c22e82404c44b089220224bdcb0315da2b1c599820b165d240657f8b09076a2bf2427cbe7104e119a32cc9010cb20e9a40dc4a515b120463578bb5060225b20e1c1c307dd1b865a9830713cd09fe13f86e1103609f4408427f84fe213a485c96d0d5e0bd40a54851893a1264561481d903a2e921b9c85106fe0dca070c1a501c21bfa0b8c0a502e2097a218c2cd11690cbe1978430817301dc05c472b8e9a1cac3a187570eaa242c38847a98ac21ea24b7c2810d79259e1738a7691e31c34283841e8b070694478445988b2160a0d1c1a303c91cd6185836a8b73169439a457d8b7215f24a2c2ed189a10da483cabb0471238e21d844911c5113601f8944887b10f422688d885170a1c14540d181a22d8a0fcc08103f1)))) (q (q (q (ReplayFast.packedGroup 6 0x226c5ac4127871603fe09380ff11ba020e28b828f010503fe09380ff10521ebc031808d0b7a0a0420f8387114220ac3f8812f119e16844548107031a063c09588d5052622441418b86824f03fc41487af00c6023446d81c70af20a043f886b30b6a11441c0838708461a942d08681083e1e6445088d5112206340c58127031e17f4149828302b60ba42448b4101c6023c15d86dc838f23743f888db0d6616fc07f88290f5e0a3c0e38bd51106065c3b18295020a02b41c088c50f322354264841e825f1acc41587e281ff1ebc07f8387114103fe3d783810f32107c1468c290fe2077445c87f111ba16f43d781b70ec602b414b88db05d610e422e847511aa19fc07f83190bb204bc44880e5171a220c104862f047d0bae00e81b9026228d418c85a712c50ba63f888db0d661a942da88910d06039414185f5110618d4129889904121f62149c7af070231bc3cc832111a903fe3f880ff020a041c44188cf17420fb416686ad0e72117414942cb8ad621c2149c2cd06422d620ffc1d7057a03ec2dd41dd8d661f8c20588a1003a107c32c8494838f1d8c61480e517aa20a444881970f5e018c0f680ad04f602340e383790ff217ec46088d5114e13243cc40838b86319a03fc07f01060dc2062c5c703b9013e14e819c806707fc59c40038c2a328401985f101de001c00183c3079a031c2f282b1009e031417e806713fd03160628067052626da062c2b10f1203141808293844a273a062c22515ed013e30a8ca1006617c407780c5000e000c1db8293018e17941588339009e0b2c27e86c9136a0c0455a42cb8066019c4dd404f8bca17c40018033018e0a4c0778007067203141db8225009e31fc36483d505d2019c4e989d11392126c5f784ab0596272a174c2eb05d2274a175c2eb06022bc2027c9cd009e2bd219cc3b7079a00cc0718afb0672266402789f6867300cc15883a107aa0f8433a8067140e280c4f8849b183212ac4f982cb8596172c324833915450a4e1e4800283130d2c1b4415588ae0234466414f91721062038c33b00e1048e1c383850e4902be2e389b0811f165c2c040638baa1f3c031886307fa023c29080af10d6217432f850712121a0c420867301ca1a241f48845071a219420e826f1282117423840af90ba02bc2e2828f173e1f3c047806310c614ec20a80af07fa21940c4838f087621145b589eb08d902be0318863011e14843e783fd036a10e422d884910ba2194341867307d1023e03188630f9e0ff408388690b8e299c137812310d6023c4228287015e10e422d885d10ca04b42cd8b6f0d0619fc3398677088d02be2b685170b21023e091886b10d2299c13785c700c6218c3e783fd020e04ac047828f0a2e053c42e859b10ca116c1ff408f90d2299c137812b0526048c43585c700c6218c3e783fd036a041c36a828f0a2e1d4c0cb814f08ea1aac341867f015e19cc33b88570992023c432414f887211042c8856b10c9048e4348a6704de018c43187cf07fa1a9403188630f9e0ff435486830ce616f4422828301ca21043a982950ca60e3403188630f9e0ff4083883d015a2314432892517cd023e223885c80c71f3c09185d50be60b3442e8063029e023c187414f889210ec4358bfd10c9023e1588063011e30a4435408f811e21a40da81230be60b3442e86870d0619b446189090a0e0f3c420412390960e1c3a9408f905611fa031c85d04de023c4358451035e197c20280ed0d061a042fa85fd17d6211413780ed011e21ac0d780e5108204142fb812310d2171c3a9806300ae212a047c14f00d621a4137840d10ba112c07686b10d0619fc34085f50cee17f41478317108203944228753025605543158853011e21942b5845b177d0c5e1298898811f021c20d826f01ca25fc5d088450ea6037c213808f173a0c5c1aa830b0831053e29b88410a5609bc4348253020a053c477885c811f023c046885283bb1bec2ac40d981b207722f6c7250e521c4438b85a90e2514660958604888f111c2ce83e883df00740f744998b8e10620b9c173003e1462245c71915790fde3ef863316290fa61fb8684822b045447943478932193201ac035068d09960cb82648033005c00c41bb8376125a040c19701010a8e15183e8823304640ce413d827a03da244c48b12890bbe0d985ec829312243c9410185de04041c48148812b023c3aa80950e79144653f85111521207e3578991023605c221bc48d099a10da3dbc07b12391cd64ce89bb040227720b7c16f0e6a047458a4735823605ba399c3850eed1c6652681fd15c515d62518574849b16ac10f824c8ce3209c11386708d7f1afc5bf8a7b078a2d5a241c01d0905071e310863f038d07760ee83a281b3232406c45bb813e010a2d9c06b195a2fc222cc5bb08b107265f2807b02be07242d946e784d21c62366c8b506d613d427b80e08d4f14cc07687e48d170c8c45a4655966a22c455f42b78a86208a07ec543056d02460cc81a5171e03f2047c08f012209ba244c38b115505ae0bb846882c305840b580f6805300d40144031806600c432a425f8f9e0e2c3884171942a29740fe8a6482df271c08f89ce81af035c00f803b1896121c0b88ba90cc2039c33380a5047203e424186b481af039c052803b02e605bc12f81a51896199c2448289046e035c10d8237048607a20b8c68b0076) (ReplayFast.packedGroup 6 0xd2c19b834f00f602742408951031a14cc2f982810e19017e06b82bb03ce0c2c152805f00f602742408119031b0d2c1a784b11816164c28a84bb03190a9606b82bb06160d2c01d822b043a04ec0c48483066a11c4383843682770a3c146811985aa107a02fc03b158201d406b81e706160d3c02f40d980762b0403a80d703ce0d3c06c805f854a311c02f8133187903661468ac08037109c03a80d70576079c1718337069e195c01d8015003601ec03c8077013a1204299841f0e1a0a0422b895104560a6414d82af027603641d8835f11e21e9c45f826102310d7e5728b8316be0d7c5b3442781ae0aec32b803b096a035c20f834f084e027447582d50d4e2a4a213c1e9123a06e406b834f09a615540af8165084e10fc62044d3923a035c1a7803b0a62140a25ac94f09020cd405b821918d5118623086a7083d125623884e48927246426981f488bf23c43d344118f2a0f961c5815481bb0e1c06e439580c60cce1c5874085ab14cc22b870c81bb0e143dd401d8b0e16242c5851705aa0cdc1a4834d0a360f9400e845f064611b424a8333072a104406e82e50272119655c82e71695117e1f28472803b0f94239822f044a145428d82d50b0e1624191846d092a0ccc1ca8c7303ae00721f2c5890b0e0b541a483e5072a0c3a1f2c495099a145c18783e506290ca65568aef09262d1a16ac5890b16119422f80a508ca0b5407383d70d6a11b41948631092a12d418742d58b16135416a446588ca16242c5831885ab14042ea418d831a135c0be41ef859a0b540f7453f828a17e4364453592fe1ba221ec7c9176610f2123c8111216239c330898483f307e42aa824703450b86428899108461abc0a585430d3507ce17289de82d31ad404e847302e60c4a084c109031e047c43340d1845e07a435a80d111d605a40af85550a610346117822d0be611cc11382e1061e00fc35a86b711b20d5c0688c2300a2299c61480cb192e07ca298c8eb013a111a170c2e103d114be4ee8b3516062ccc5388025164914b627084d685ff0bfc41043cd879a2ed21f9c3f3080a1efa040c19f010108fe11f89be88f3121c23c42f585ea2622040c2650101147e026898688f3124423c43cd82e20f3421145138f1e26342ca44a1870a1282287c80304fa1f5a281c28d0372311c0f744fd80c6204c046878289e70e2c2e444df87161e1a26ec38b0efd136624d8a79150231b452d44cf87161d72264c54109ba1ffa04ac09503522154046879c89430e1c39d449b900e29aa09dc3310276123c2e644978f36198a070c5350e3d00d64f38343133900c61d6871e805300a401a8030803b007407041c3803a070a062c01d018906ee00e81ba892b00744304489803a1b9a23ec01d0d9911e600e868a88e3007432c446d803a14b2226c01d0d9d111e00e88b28863007421841c1803a0702222c01d113910de00e8502810b00740424435803a258a217c01d0a6104ee00e813a82c700740b1442b803a205a1d3c01d12590e4e00e86fe86a7007438e4335803a22d2199c01d0a5d09a600e826886630074369432f803a191217dc01d08890aa600e82a88267007409942dd803a1bd215fc01d074d063600e86f2822300740884021803a00820bec01d092d04de19a84cf10b1032e1428b8d18f5004e17d86e080231e945d2400f831a032c15f86670026003c07380d7094a19845fb8463195e04dc2a6854f081e004421b851302fa22d40fa881f06e5063609b854d0a9e129415f840f0022032c65786670026118c21b800f0cc2144c0be88b505b905f619883a7072504de25282ed06a6199c00680e712ae31aa065c1370f92039c06b8661157a2e045ae8a4d0196280209bc4a517ee035c217817d0cce004c0078661057e06342a6854f081e004409b833306d61ad209bc13717460cba0c6c4a5189a325c0c641df8182177a029c23d00a6077a213c17f18910fbe01380c101360fba211c4d91585064605581911921055621185c702aa22b428b86d082ab1f7407f84271032197c34085fd0f22212c1408154884f299c211c423084e206445580ff0fba03b4129887d01ca22240958bed04f6018a213c8ab01fe1f7461488ad0a0e108c129887d01ca212c2c6888888471f7429f89328817080451c43ff889a08e21f6c29b0e150bee17d82f9140902660028098872710ac1c941c9806e0722059c2970166137c312860285130a2433543e988061d8a016cc9d039a2f740168a36879f048c23c43c5870e1cca170c6e305c10f0e2508978876f0edc4f489a5078a278a1e0c943079a1c021dbc3c1123d0e8628f878a871f1fec3fa40bb819a02ea1c6c17719310cee17681e4867330641a242fd84760952175c08701821aba174c82f0a921952162c49d00e611f428740a9833a02a421a4293892213cc27b85d2847f1c0c2b241dd8d5e26140908990838f04246248138838712441918430803f007c01d88468137001404d418f8c9629c20c6c1c30829062e03e8ac082b7277c1db8ab6806300c452a40e181c2231a097c0ed14d5049e093874d025e1cdc04187b308a22fd437c80ff05020dfc20f83850f321e340ad82830efe16a43b1415b8b8e0a7c0cc86ad0f560ff435282c90efe1eb41908b86825f049c07f85c70e9a31ec61487630efe1ecc2d4837f08721b2c20f83850f320b14190878d178e)) (q (ReplayFast.packedGroup 6 0x18459e8b47169614fc5ab40f1802201f41a58975069a016419b80f102620f245c082f91546194430a83db0a9504c6008807d069625d402c8029066e1c0409882b481e3004403e834b12ea01640148337057203c4098c059002201f43288615069625d40148ba514b903c6008807d069625d419b805900520ae432885f1019e0d340438c590f462afc4dd8abd126a046c0a886c10bce080c06180bd000e012430f80f1028e0652067caa100b2004403e834b00521e84535834d162e2c3c1e48337056625d45e8407d89aa01644c8881f003200741c482eb00fa1abc0b88011066e25ac50e813713be2ed41a4855b0916238c520407d89aa01644c8881f0d5e05c4008898500320c14175896d143a102461883bf176a0d24245405989aa01f4008832501d6140409880cf02c2016422340cf802201f419284d501d6140414c8131019e0c84141828f0286008401f86068263135403e80eb12da14044c8835d06ce052c3578cab0b961a3c1a3822d084501f603e80d1002203ac1ad84d501d614040bb842300220a3c23388f1064e1e9c619832e80fb004426a83490696122c09d85008023079c26a817f014a0044098807c82ff0a3403e413182be08b440f40fd903e057a03ec1e709aa132c280886700fa028c01b818f012b046c0af401183ce004403e80a3006e08e4039c28d0149019603986950bc62874175806480231354211899112da150c4288501051a03f411d843304ae025431c8a1d0c22004207ec4d50a020a343578247084626444b6854318ba052c255807301fa025450e40fd89aa03f4280829b026103f626a896d13221abc4ca881f01fa0b8433089850aae00c43f340fd932a13541538423048e2ed41e680fc82eb064c187833508e505a62e388bf0319057e018826a81d723ac074c03700ea02ac0dc828d11720c6407c8bd50b46169c074839300aa07a2074cc4902be00dc07b80e9022205cc20a836f02d103a60ba8075013a01f421e8c410ba902ae14180088143055c20a407b87161ef2004c0a1026a06e463d80cb0b4609dc26a836100f6121c24880ab0bc201d401c817f042a0d3c01083a700120c3c23940ab81ca028409a8c7b0b4609dc1b0848d037206ac0f440a191d6198c2fc80ab0d3a00e45f38273014203ac1128277180a16ac2d185ad0ae2098414f81e70332085c25d80e9034e0e9416b82d308e5069e1f5851d08ce0fec4878b6b16ea2a245bc802513f103a62e8870a815702ac2e3829f0332109411c866301ca049c0f481a7034631745e38be7003608e414980a5066e17e428e8467074603a4137825f18a603b4171896714b106de031818787160492055c1e9015608e407282ed1209060e1c5801882830e2c41a410d871620ca074c18f1882219c27684ca81570a1c2b68bbf18520a1c413866317aa065c1388bcb12061a741b0863103d212340c1401d803a200c031810d0f860a0400c808d036203a407f803104d616f43f283cf02821ff419081570fee1f8c4908c3b015604ac3ea80e50fad055e19082cd16b60da41cc88a3057d0506031801d100604343e180190b7a061a086ca67037200744018019036e03a407f8063006209ac40086870a0e19fc34086210d3e0a34086850f053e168c3e98a3f015a07ac102859f0af9043607f8801051a141c00c81b7127a157c2b087fd0fae117410c817f044e2cca074c01d1006112407f401d81fe00c4135801d089610ec08687c2803b018c04183cf0fca00640db80ff10021a1c34085fd18521f0c04686c30fae171407288270ada19a428a801d08da146c0ce894f086214e2018c38100331c4400c870f03660f3c018872902461f940a087230e4a1704363871f02ae0ea4341867301d209ec38b8669104e039428a851b003a1c5421882ab0e4103a61d486810bfa110409688a90116024c0df80e9051e10945958415059a27742568b2082af0f3c392888b080620ac393403180321c3c0a0872308821c942e0812d0abe0a042b786bd0062055a0a0c725050a0504148c45b0595050600c870f0e3e112c392837f0fca0f3c13583210bda05042bb828304ee2e1c0ffc2cd048100661488c290e5225042d3871f089217b43f283cf0196006410a81ff08550a461428724821b1f945fe810c850b0dfc135410d8e460e2c3fe40ab8d0619cc35d82c706d60da405585ad021909fe11781e884330a145c8418d88660b6a0c4c2950a4a1a3209bca3d145a28744ce851f142904c6533822d023323b425b40df81be2e841618583073904562b4851b04621bdc2b341018db20d0c1dc40dd81be30ac11b40d9906602343dc40d794d62a6c24d8545151502a6103867d11f9017e08a84148037006c01d8c0107da017c00d814e80bf035c1a5801b069e11cc23f805f007630042fc8663123a1edc47580a109060e4c21582df0b62169c2d683e107ce02a41578101053209dc297827f09420a0406e405f8076300406b834f0a260c7c1488aa71239006e02f801b0616035c1a780d90be6107c21384b1181619a42e28c2901a204dc353818e81b30d2c1a7803b0902120c1b5891d033604c202fc01b0616035c15d834b0076017c0c48481066a02dc0f482191229017e2f9828f00360c2c213401b81b2017c147830b01ae120400d85f280bf036402f80d70576079c18582e30231036618580d88233) (ReplayFast.packedGroup 6 0xac146801114ce06e461481a1034a1f2c1178223007a03e409e839308be00ca008c01b037230a401c809d013e00ac53389410b4a0b74008805502461e8412983c4802300441878415013e027408881ee807300ac01c80a31282245c35a404f98aa004e027801313da00aa03bc40b155901c6001827e80ab0e1402a40658156105a02ac3870f71013e0a4802b0b660042015c00303d1005611785dd0bca185c34b8ca709f608f41118afa802311cc00a881500220f5c19b802a802b00441eb8337005610440aa84cf0b52013c0558014809f0f5c4f68606805722e400189ed08320fe44988b4b159a27f46348b7a80230044115814908320fda00ac38b0ef5004614d83d703b208ac2a980af065e149c294832306a5000e0f38077005614ec00a80031322013c147829b00aa00444b68543084602040018015132200ac4b68543084601c4032817100aa0cdc5da881102b601e2040c4a508320bb464b830b057a12d40dd4077805600540018991130a15244b64071805614ec00a80031322013c147807111f2108c2a1896c80e3000c02a801106a900ae0158003002a01940b88991009e0a6402a833700221abc40f899504b618dc31d8639173617bc2f1861100e2108403380690296001c02284b901de079404680df083624ac0e9896c80e30b8c00a80031216239c35c83e1130900ae03b8003002a01940b8899100e2096c31d85ef005603d40648ab715be07f45204079802a000c4b6804f044201940b8828d00aa0cdc0088359176a1b9462c8649153e2adc33284ef072e106c6624077800600544b6806502e22644027828d051e015419b801100e2096c31b863b0c722e6c2f186110db62adc1d9848b08ce106c357892b060e0bac034407180ca0054001881e80cb019411d8003009e08a400a822d0846264410f8055066e00444b686af0a86095c31d86390c9e1a4c06a8347176a052c01f898b05761222032c003009e08a400a822d084626444b686af18ba150c428814b12163294255804d00c9013e03c8015809e316c03e81e7002a08c45c880cb07ba01c42e280810ce101c6001801100aa119c1ab4015809e31740f3800300fa19544178015044e202403b807105c6126438540718006079c03e882f0caa013c62e873500e228cc5908aa500460ada038c0030022079c03e882f0caa150c0278c5d0e6a02d41008ab100e22aca05aca1d147a1e9441140779012150c42887350272048412d86390c221a4c63282f1156100560278c5b04da079c001807d002208e420b80770b4a068c00a81f5090e02d421284930a5604e40938b87071e119c1f9844b05022cc205ac07d009e1fbc0088c5d0b620dc400181e70e6a20bc05a813905d204843f68379003102d603e85a5053e06b402787ef002231742d8837103ce08e428280030caa1cd44178055066e0fc420c890705c6302c21c80b50562118420f87a70a8e0f4a05ac0b50236025205aca7b13be297203bc04f00fa079c11c80db00ee0a742e385c505da06aa03bc26d03460054382404f80fa079c03b823104860914072890d067e216c027407780fa01dc219822709d101de0f3800300fa1cd441780770272048404ac183003901de0f0807d03ce015420c8415174201dc0dc805103e2089c1c840778a6e045c235833f0bd6148c27884870386246a02ac07700aa01f614188d280ab004403b86b503ce015400180fd053631741eb82cd00ba057c0ee807d082a08b445f407d86da069412680b9082901de00180770d6a015462e80e503ed015602a82410d69015602a8079800601de0f3850080ab000c00880550d6a0f5c44b836b06d202dc0f380b50b6203f4187803f0a450156120826704ca0a64272829b03f223d2001c00300e6000c02a8077002205e411083510cc601e409f86e303ca1214247817480f301540018cc500ee01e4242848f097205d203cc00300aa02ac11088d300f2127c03b81e700221054209844d10be15cc296407980f201dc18a407980f202ac6244079802201e405f86c5018901e60018055044201dc0f3828f051a262c052866305ca0cdc03c87c11696277c55c407986760152001c0ab1892015407581e7046213dc03b897501562584433818f00fa0cdc2658079023619ec328863d000605142fc82fd043501f60f380eb031e219c04a84ca80f3132c4b08301166a2b9c0fd87a280ef01dc075801b00aa313c0f380ab1892071c0848c41031e0efc5fa407780aa0c6c01d865d00aa129400d8c4f002202ac14c88d30aaa01dc0f18be304d20cc41108ba10de20fec04e8b77051e147203bc4a500363174196405583ce0154075823880b3027c04e802080ab079c075829b053208dc02c81a1034a015403b807900fa1384146891d095210ba03ec28d03ce03ac11b829b053201640d08079048a06740f180770022029448e897d09520aa403e4025968e279c5a98a7b004a2d5a03ec46706a101e605584b3051a17e416d405983ce03ac11b8299053602ac02c80f7048612cc49b405983ce03ac11b829b0022067c03c8165092e247425b807d00b2068c2548245085e0674270841f0d4e1e9c1ba84d880fb05940528079123a00441a8405982ce1972008c1e7002201f41a5805901e229ec008807d069603c40678975069a1b845a989e7169e2ab42048c390bbe147c47183bf0796))) (q (q (ReplayFast.packedGroup 6 0x2b44f380b3039600ac17b87c6816729a44b4406f947201bc56d40af92e600bc36c40ad839600ac05680af13be040c1a089e118320402057c0ad039600ac01686130bc61b7c0578b5513ca2c3453c8c390236108402581d516762b246438b44815f02b45878a7b1472077c4f340ad8dc20be41e08bd718b1027e15881f281272d2c2a48b52811b10140934075850605a2038c02300830e2c0314023800607a401180550016051418a8313094e010403a82cf05a201c405285f903160d3c21a833108e214740518b7680eb01540a28071001601d434e8011012a02ac11f81ed111d01c602a800b011a025436b80710aae1324114802300aa002c046809305020e2c4724093946227740908a2680470a3c04985c50b1e26042618425104e0154005808d0006051414f8199049e027c264838b0045024e02a800b011a0514015822f012a1b5c34e822b0b5e024a051c31307f60b3420387e4813f03ac2fc8567046901561c383e4807b014c07f40338fe62c52008c0550506015401980110af222e401e8451013e20ac3b1803908ce028c14080950016101459340a3907214f441d409f802214ec0098837070e1d0201ec80b07161cb2019c055006602bc01e838b0ed5015602a809f0031024e58a8867105a275c03a897080ab02b40518033015e015413c88b90126203413d883e815f14ec43c851700c6004c005855680ab00cc0568055010600cc29d8013107d0156041882b015a21d41fe8a670ec6015440640ad814602b4008853b0026002c2ab85050b1a1d8a056c0a30666018c008853b002620ac005855710e614141fe841d14ce202a051c75b071621ba049c4250067024c1c5887700660044049838b10f100ce0498033013f0e2c3e94033851e2f540cc8093081a027c1298395000600cc1c5886c813f024c1c38395081a2c5400583e481271da4008876b18521cb41f4828f00322f543a0819900061d8c35880ed0d0617d418b8759006703943e2824f049610544c08225038d004604f87690e82028c0198011051a2cac13e875b00ca02ac0658223027100ce3b385790e5a06cc140837f0d4a0b243848093070a1d7c3ad87650a0a1d741418a5f02ae00ca051c40d0031027e051809f07161f4c206828d00c6000c0088b1504a621b4144824b10de071c13e82250c85027e04f838b1015027e04f80a307161f4c437840d0d49027e14180e50156027c051c38b10ed027e1ca8003071602341408a1f0fa621b4513823d0c69024e1bb838b0ec1022e15e8349088902160a7816d01f603e461488b9053e10542d3808b059a0e4c21a808506e1022e0a7800b0be5021623484630656058a040cadb05ce2a7203fc00b0ba901ee11c830d046101e64ef89e680db193c25f401d812a007412980e5101e0e2c397401d821a1cf2005c00b082a0074141801d007a002c008806d0066007400587e900da049c2e380ab00060a7c13088bf032e09dc13a88ff09aa07a41ab822301ce0eba036c01d007a171c0058011053e065c0cd803908ce01b413982750b5a0074055800309aa07a41ab80e7068a0db43cb406d80062012011c83301b2224c43b85b911c10076011801c80a7204c419873b0ac209f4351401d801600441f88415024e1be400181e90396014c02f844b00da21e43dd88df003a225414b80ad011a041c13d851880db015413d84de80bf050439f40558b82112c5b7838b012a1a043c380ed0c01014e37c88bd08921a0c33f86810ce6188430e87a900a60ddc02a828107160bbc04a858504061e043be875b0b3a139c2ae85090116024c08384710322081c1ef810b095d01561c5873080a713f44098281040500f614384248067119c019884e8047020c011403997ce00ce26a8b8680471054005c011001614cc011873b000600841c081a880470044005853300060dfc0d48021859a120423c82d906060c3c15d82bd02fa07041cd8020801702540d9840f0022000c1f887c5001600cc01c803d01da014c2e08b6f0d0217f4011807b081e0a041c5837f128e1e743d380a10f69014e01e844b01b2008c49f88e516de0a0421640238506000c011403987e2103c0d980030f8a002c019803901da112c34386830d0217d42fe831700a61ddc046838106f218ac43f8881025a028444240538716000c3e2837f0ede014c1bb877080a7000c3e2840f01420b343ba8241128e0a041458778807302ac00187c501fe0e2c3b98253050620b40ff841e801706cc20783d507e209ec09580390b7e23dc22780ff0ec6002c3cc838b0ee61eb408280b301421e7a01cc03d01da112c01c403d81fe0e2c3d84039825609ec0df85fb0bfa18fc34084750b3217045ff8876806700e4076803311260e2c3c2403989ba03fa019c44b0d0e1a0c2fa83170ed9008e2b6882717aa07a40cb8bb08023299c20c802b1282169c146801114ce06e46148003006600e401e818102f603dc20a822f04460f540b183e707c601b403f805313ae28b40118ac516322bac5898b11037a0152029c2e300a6117c504405380a6117c5c240538006017c03c8c4504a2196c2ed8053159d01e603c820b16c901e60018aca80bf2bec1288af280ab0334151403d8372067c09a833e807300cc0158a670006075c01c805f026500e6015803303ae0764146801114ce06e40c080f7082a0214156862c8067) (ReplayFast.packedGroup 6 0x178c0248029008d012600481cb004e07a400181cd0c1a173c5298a4f145a0d1c4c58a3c808f030404d8aa8808b293c51e896b0c8d00c65e680b4803f05cc60e4001803e0114018801f00020bdc02389df16a5011e00f80450062009c0e581e900060734309801f008a000417b849d003218342e7864f01aa1194587838b1371000600f8045004e072c004823703d2000c0e686110c72184c2f185ef094a000458c8af9152e2dec1ec86ef116e2dc41df8b6109ea2e0425c817d12ba325c29d825a8003007c0228031003e0004022c9710c1d000600c826b00da030401381cb001208dc0f48003039a184c2f1801f060e019c2f780010032127403081b1028a01240238045000e129430685cf0c1618a4118827900ea0af418984b900f60efc1d6807f189e0d2c2fc833101ba2db203fca25122228b430283090256083203dc4a51492313c1a58b770662110c3e64075839607a400187c680db009c0e581e90006073430985e3003e0c1c033800504d6006424e860d0b9e17a43058b9b14d62a342a489b907de13441bd861908f60c74541406b817e0bea012c4a305ea15d200fc1cb03d2009c00181cd0c26193c00f8025066e010e0e581e900061752012c2b1098e035417187a105ca1c0464380f316e1007e0e58009004e07a400181cd0c2617bc00f8337001e29ec5878aef02362e9c0638455028a2d3c4ae8468803f009c0e58009046e07a400181cd0c2617bc00f8aef14f62c3c08d80c7028a178c5a984f9167a2e9c4b289750c1618a411882790dc200942ef8c39147202f406180490bf21b245a380bb0766146200fc0430036072c01381e90006073430985e300d6007c58c8a4f0236260a00fc1cb03d201ac00d8003093a009409b830b003d01ae00482e313160922021c1cb003607a40018a15152e009601381cd0c26178c00680c10131003e0e58009046e08c4147800e803f072c0f480030e8d005e0e5806a801b0c1c55440098396009400b800d008600240758319037208e42d287e1003e13dc0d083bb1195010e0068025007617e432b80170396002407581e900f608e40018213094a0e9c2f9400d802e00940e58075044e12940068c291172241a006c075044e01b40e5802503d2000c00b807f036e072c0f48c5d0006171c4bb8bc7053e10040d1819b029a00342148313008501fe11381cb03d2000c03f406d839600940f4800304de01d41138995039a184431c801704be01b462e808500e20492042c1cb03d2000c1378227084a049c2bd80ed014a01bc538406d800609bc25284f7044e08ec121842f00da325c2b48419082a2efc185897f0fb610c4148837280eb01d403bc557039607a400187d107862c540e781b70c2208ec31c808680eb005c03a8025039608e401f80850122034c0a783190afe138c0b48415061616944124075802e072c1ff802480870db42394017839607a40018221043e0f0c0e786110c72005c02189d714d62c5408e80948087155c021823b039607a400181b68087095412b80d70236047c47d4017839607a40018043053606dc110801700e901ae0f4800308fd010e11084330086009418581cb03d2000c20a87390baa072c0f4800302ae17ca021c4330831005e00b84b680530e140314025805200940e58043044e22e407586df0a162e94309864f015201ac03b81b680d722e403540a980860094075850b044e072c36f8ba50c2218e4309864f00520c642d281b9117203ec11d83bb0d22021403b87d1162a021e1fb8256808700a401281cb010e07a445c80630baa061c012821103c201640e580430df901de0e5813910121cd425e8077163901ae20c800b036d00a60e581e90006018c0358187039600a41138261117e171c47680b880e72f544c0893880d700a4113802500d6072c0f481e3095201cc001839100de155c3e88b2a80d7072c36f81e903c6000c11d80250722073c30986110c9e18e421984a900e601bc36e806a80e71714337406b966a01ac12b8543167101ae4ee8b3512020a8457e40298396021c03581e918ba01cc0ae83110f8e2524173802880e700940e58239010e018c03581e918ba01cc28b818680e700941378063039608e40f4825f00e601bc2bd80a507161caa052c53b0a9a153c09380a501da119c28889aa814b08540e284950309021e0e5802a80d708441078025039607a4001824500d601fe5f187d1162a16bc12f406b839608e40f4800304de018c12f807300de01ac20a85c5022a0674236874a80e727745388b35113e03b42a8406f89e6018a036c53b024e095c0974025843e088401240298166275c4f1811f134900960378029004a072c0f4800300da0b9a014c1cb0dbe00a45d286130bc6182c30d802500de021c13c8209095207a40ed800300c6279c14d80ab051a0a3c4698011014a09bc26d80a90c4e188c2ff864100e6254c04a8245048610bc2db81af098a13341a8843902520562039c84309fe1042037c0250dc2072c01583c10ac601b619b8072804b009403682e30192128c17181cb0052002c0e8810305ce184c327806f067202ba037c33d078e175a012c06d062a01b40378337061e0d144f088d1073e0092037c06d00fe279c0e586df06aa098c037406d815a072c36f80b7018a01b417f80c98d7e0d8a036c1cb00522e940368612818b0edc01a8c58816f)) (q (ReplayFast.packedGroup 6 0x20cc0058253002e203a00dc023012a0e2c58a8003003e008400e80251656009c1298381005209f445d801b110d00a6012887b00362232013c8e504fa224a012c0650446032a00ecb150006017c419801d04a6204c407827d0496088c0474021962a000c146828304560874114805f1066014c06b811b02de27ec4de80b113fd007e1c5802300160a34141803d00bd006e4a085a5021e092c12783bb044601643f5401187ee08bc2d7400b838e02ac09c4009800e008c000853b0aae2f1c04189770b8e299c00981270a0a02540ce805707e605041c5858d10260a0c05583dd044a04e2003c001002211fc04a8041000e1d54092840d01ca00240f381d903ae1f143a7852100161d5c147801780e60894125400b812a06d403184db052e13041bf87510e9217cc190831503ee044c4a78331069e022a004c40d0009001e03185c1012a136c2ab808314ce2f8c4158127011a14143ab826f0e861d3c076818900361d4413c80390b910006000800b009d000600081e70022001c20c80070be617540108414800f299c13781b30106018c26d83f108fe103c04a81270af603b400487570e9e17045b7853d0cfe1a043a880070bfa00e45f587448013299c038826e800f171c11582830aa60e843a2400180560024003841905c603ac0318041024a0dfc2f985d5000202841858534800f097c01280070236005a004c53b0012002c009400994ce020c03181e904be0024013822d044e0144249827309e6007a013ca670b8e0462004ca6704de049c0768016800325d40048001004a03041fa400180022ab2012c0011375007e0008aa48037000452b401780022972007c5af006629aa004c0011439001e0008aa0800b2ae4000c04300020cdc00b80050012072c0078007003e08c2003c025000a0d3c1a581cb03d2003c25c805d007600244c582bb0662006c003806b039607a400180010fa20a3c23789f8804b072c00280090466127c11b400f839607a400180050036003a002c02505c6072c0f48003000a00b4309864f000200d426389e6804b009400281cb03d2000c000803507a100960028001066e005e00b82e300f100160028025039607a4001800100121b8c02d89fc804b0c2c00b4005800a072c0f48003001f0c4c23f4007839601f40f44005800a000401a80050002027c4f34005800e00145fb800e800b00040038025045a27740e581e900060024068824104e600142128a6700dd009600381cb03d2000c00080090462005c15e84a50be61c6c23e8349051a0a3c04a826f0af62e62003c1cb03d2000c2ea81cb03d2002400b82bb000617cc23c832f000b255c0db4001800a072c0f48001004a0c54004898a8003000401483370062009c00281cb12ea2e94309864f0c1618a40f480250002001c3768037005e00240368066806f072c4ba8ba50c1618a40f4800915de2d1c0368a98800f009c00281cb12ea2e94309864f004a001c0008029001200dc1b188d1005e0cdc5128a53179a13ac35083b5149a29041cf89e0806f072c004823303d2000c19b8b0f15de2d4c5ab84eb0a861824286857908a605ac5a74025800200a419b8025006300dc07480a6804b00a40008005004e072c4ba8ba50c160094018803f0c26193c017403f800a009c0e58975174a182c30685cf0c26178c2e58a4f0c8e28f2018c5cb004e00245a98a39167a01341b28c4501120f546068074804b009c00281cb12ea2e9430685cf0c26193c0038025007e00bc0e58031149d00fe5a98b57068e2cf2012c027000a072c4ba8ba50c1a173c30585cb03d2000c58c8b0f004a2c42003c37d0051001601483370002009c0e58bf703d2207400180470c2618342f185cf000a0fdc2ab8007007e01140608754808b293c524847702420e0c034403f800e00a419b800117ee00141fb8027103a184434c81cb03d2000c0048233007e2c645758b15163619e4162845307562c5c1c68b12800f00a419b800105c60b02002c02700520cdc0008bf7103a18342e786130bd2178c30586290b96072c02381e9000600240718661049201140608aa9000a001c026809716222bcc5b28b610366150c33c8a8f08b211da014c029008e000401381cb03d225d40018ba50c2218e4024806105ee277c2328b0f0126048412c806d84763172030c1cb03d2017400189750012127c119895b0dda07244c582e313be0204577825d065101260138029008e072c4ba8ba50c1a173c30985e30c16172c17289df16a6191c59e40478002011c024806117ee007e00f809d00a101860e58009093e08ca024c01b077a072c0f4800300360fdc2ab83131099011e0e581e900360024171898b009100a60308029004e072c0f4897500062e9430985e30bd2193c0368047039607a400482e3131501d65778153168d01b651c80d5149d01860148027039607a44ba82e500062e944ef86131472178c2f480468053000401381cb03d2000c0e686130bc617a4014806110360b8c02381cb03d2000c0318027039a184c2f18a49145a04841c5806880cf289454c8a4080c300a403b404985e624a2014c027039607a400181cd0c1a173c30985e90bc6182c2e58001007e00a440d86eb05c60122014c027039607a400181cd0c1a173c30985e90bc6182c2e5802905c60c2c024c047008900a60e5802703d2000c0e686130bd2) (ReplayFast.packedGroup 2 0x1000e00240018095080a00ac007822f0aae0382001c00900320004003800b162a000c00982e3012a00145bd8acd0b5e27f4075801500960034524400b962a00440024009800e00040048055014602540118003162a0e2c00d8c29051e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17941 : (runProg 6 (evenMask 217) (s17941,get4 s17941 0) p17941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h54 h68 h76 h84 h86 h88 h90 h96 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u96 (R u90 (R u84 Z1431 84) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s17941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5054 u76 76) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1093,(R (R (R Z6879 u54 54) u68 68) u118 118),Z1093,Z1093⟩,(R u48 Z2253 48),Z3458⟩,⟨⟨(R u65 Z237 65),(R Z5629 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1520,(R Z7149 u116 116),Z1520,Z1520⟩,(R u49 Z2520 49),Z3759⟩,⟨⟨(R u15 Z513 15),(R Z6028 u68 68),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1834,(R Z7638 u92 92),Z1834,Z1834⟩,(R u113 Z2958 113),Z4466⟩,⟨⟨Z721,Z6660,Z721,Z721⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R (R Z7849 u54 54) u116 116) u118 118),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,Z3200,(R Z4843 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5164,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1321 90),(R (R Z6930 u54 54) u118 118),(R u90 Z1321 90),(R u90 Z1321 90)⟩,Z2303,Z3536⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5771 u106 106) u120 120),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7236 u54 54) u92 92) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2550 49),Z3848⟩,⟨⟨Z585,Z6152,Z585,Z585⟩,⟨Z1899,(R (R Z7703 u54 54) u118 118),Z1899,Z1899⟩,(R u63 Z3024 63),(R (R Z4745 u72 72) u76 76)⟩,⟨⟨(R u79 Z748 79),(R Z6733 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2133 u106 106),(R u63 (R Z3247 u47 47) 63),(R Z4877 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5349 u86 86) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1366,(R (R Z7025 u54 54) u118 118),Z1366,Z1366⟩,(R u48 Z2352 48),Z3591⟩,⟨⟨(R u40 Z366 40),(R (R Z5820 u106 106) u120 120),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1760 u106 106),(R Z7291 u116 116),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2672 u20 20),Z3882⟩,⟨⟨(R u79 Z660 79),Z6276,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1935 40),(R (R Z7746 u54 54) u118 118),(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3085,(R (R (R Z4784 u72 72) u86 86) u87 87)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6783 u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2150,(R u63 (R u48 Z3272 48) 63),(R Z4916 u76 76)⟩⟩,⟨⟨⟨Z146,(R (R Z5402 u86 86) u106 106),Z146,Z146⟩,⟨Z1471,Z7072,Z1471,Z1471⟩,Z2394,Z3665⟩,⟨⟨Z455,(R Z5866 u120 120),Z455,Z455⟩,⟨Z1817,(R (R Z7481 u54 54) u118 118),Z1817,Z1817⟩,(R u127 Z2846 127),Z4154⟩,⟨⟨Z703,Z6548,Z703,Z703⟩,⟨Z1989,(R (R (R Z7794 u54 54) u116 116) u118 118),Z1989,Z1989⟩,(R u63 Z3128 63),(R (R Z4805 u72 72) u87 87)⟩,⟨⟨(R u84 Z951 84),(R Z6842 u68 68),(R u84 Z951 84),(R u84 Z951 84)⟩,Z2217,Z3353,(R Z5021 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5087 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1235,(R (R (R Z6883 u54 54) u68 68) u118 118),Z1235,Z1235⟩,(R u48 Z2259 48),Z3465⟩,⟨⟨Z251,(R Z5669 u120 120),Z251,Z251⟩,⟨(R u90 Z1532 90),Z7163,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u113 Z2527 113),Z3764⟩,⟨⟨(R u15 Z524 15),Z6072,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1838,(R Z7642 u92 92),Z1838,Z1838⟩,Z2982,(R Z4580 u120 120)⟩,⟨⟨(R u15 Z727 15),(R (R Z6684 u54 54) u118 118),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u40 Z2049 40),Z3215,(R Z4859 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5175 u106 106) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1331 90),(R Z6977 u92 92),(R u90 Z1331 90),(R u90 Z1331 90)⟩,Z2326,Z3553⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z5777,(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7252,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2593 u116 116) u118 118),Z3861⟩,⟨⟨(R u15 Z620 15),Z6184,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1911,(R Z7724 u116 116),Z1911,Z1911⟩,(R u127 Z3049 127),(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R u79 Z755 79),(R Z6743 u68 68),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2138,(R u127 Z3251 127),(R Z4882 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5375 u86 86) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z7029 u54 54) u118 118),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,(R u48 Z2360 48),Z3632⟩,⟨⟨(R u1 Z415 1),(R Z5835 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1788,(R Z7359 u116 116),Z1788,Z1788⟩,(R u49 Z2717 49),(R Z3978 u72 72)⟩,⟨⟨Z680,(R (R Z6444 u54 54) u118 118),Z680,Z680⟩,⟨Z1955,Z7758,Z1955,Z1955⟩,Z3091,(R (R Z4790 u72 72) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6809 u68 68),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2154,Z3317,(R (R (R Z4945 u76 76) u86 86) u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5415 u86 86) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1483,(R Z7108 u92 92),Z1483,Z1483⟩,(R (R Z2400 u106 106) u112 112),Z3706⟩,⟨⟨Z466,Z5922,Z466,Z466⟩,⟨Z1821,(R (R Z7488 u54 54) u118 118),Z1821,Z1821⟩,(R u49 Z2920 49),(R (R Z4254 u86 86) u87 87)⟩,⟨⟨Z708,Z6568,Z708,Z708⟩,⟨(R Z2024 u104 104),(R (R Z7817 u54 54) u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3152 127),(R (R Z4811 u72 72) u87 87)⟩,⟨⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R Z6847 u68 68),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,Z2230,Z3378,(R Z5030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5128,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1264 90),Z6895,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R (R Z2289 u106 106) u112 112),Z3493⟩,⟨⟨Z263,(R (R Z5690 u106 106) u120 120),Z263,Z263⟩,⟨(R u96 Z1542 96),(R Z7167 u116 116),(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u113 Z2534 113),Z3794⟩,⟨⟨(R u79 Z551 79),(R (R Z6093 u54 54) u118 118),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R (R Z7658 u54 54) u92 92) u118 118),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,(R Z2991 u26 26),(R (R (R Z4735 u72 72) u76 76) u86 86)⟩,⟨⟨(R u15 Z735 15),(R (R Z6712 u54 54) u118 118),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2087,Z3226,(R (R Z4865 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5186,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u90 Z1335 90) u92 92),Z6987,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,Z2343,Z3575⟩,⟨⟨(R u15 Z315 15),(R Z5793 u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1712,(R (R Z7263 u54 54) u118 118),Z1712,Z1712⟩,(R u113 Z2632 113),Z3873⟩,⟨⟨(R u79 Z645 79),Z6212,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1920,(R (R Z7728 u54 54) u118 118),Z1920,Z1920⟩,(R u127 Z3057 127),(R Z4756 u72 72)⟩,⟨⟨(R u15 Z760 15),(R Z6754 u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2142,(R u127 Z3257 127),(R (R Z4887 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5382 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1393 u95 95),(R Z7035 u116 116),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u48 Z2364 48),Z3641⟩,⟨⟨(R u65 Z437 65),(R Z5841 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1798,(R Z7424 u92 92),Z1798,Z1798⟩,(R u113 Z2743 113),(R Z4012 u72 72)⟩,⟨⟨Z690,(R Z6460 u92 92),Z690,Z690⟩,⟨(R (R Z1971 u104 104) u118 118),Z7765,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R Z3118 u116 116),(R (R Z4794 u72 72) u86 86)⟩,⟨⟨(R Z887 u20 20),(R Z6814 u68 68),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2158,Z3323,(R (R Z4950 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5491 u87 87) u106 106) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1494 u95 95),(R (R Z7126 u54 54) u118 118),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u48 (R u40 Z2465 40) 48),Z3718⟩,⟨⟨Z481,(R Z5980 u68 68),Z481,Z481⟩,⟨Z1826,(R Z7602 u116 116),Z1826,Z1826⟩,(R u113 Z2940 113),(R Z4318 u87 87)⟩,⟨⟨Z712,(R (R Z6596 u54 54) u118 118),Z712,Z712⟩,⟨Z2029,(R (R (R Z7840 u54 54) u116 116) u118 118),Z2029,Z2029⟩,(R u127 Z3163 127),(R Z4830 u72 72)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R Z6855 u68 68),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,Z2242,Z3420,(R (R (R Z5039 u76 76) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5154 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1277,Z6902,Z1277,Z1277⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3506⟩,⟨⟨Z269,Z5762,Z269,Z269⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z7171 u116 116),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,(R u49 Z2543 49),Z3823⟩,⟨⟨(R Z562 u76 76),Z6132,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1885,(R (R (R (R Z7685 u54 54) u92 92) u116 116) u118 118),Z1885,Z1885⟩,(R u90 Z3006 90),(R (R Z4741 u72 72) u76 76)⟩,⟨⟨(R u79 Z743 79),(R Z6721 u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2121,(R u63 Z3232 63),(R (R Z4869 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5321 u86 86) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u90 Z1340 90) u92 92),(R (R Z6999 u54 54) u118 118),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,Z2348,Z3585⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5810,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1737,(R (R Z7285 u54 54) u118 118),Z1737,Z1737⟩,(R u113 Z2636 113),Z3878⟩,⟨⟨(R u79 Z656 79),Z6232,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1925 40),(R (R Z7732 u54 54) u118 118),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3068,(R Z4763 u72 72)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z6761 u68 68) u116 116),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,Z2146,(R u63 Z3265 63),(R (R Z4901 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5397 u86 86) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z7049,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,Z2368,Z3649⟩,⟨⟨(R u65 Z447 65),(R Z5846 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1809,(R (R Z7442 u54 54) u118 118),Z1809,Z1809⟩,(R u63 Z2814 63),(R Z4046 u72 72)⟩,⟨⟨Z695,(R (R (R Z6488 u54 54) u92 92) u118 118),Z695,Z695⟩,⟨(R Z1975 u118 118),(R Z7788 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z3122 u92 92) u116 116),(R (R Z4800 u72 72) u87 87)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R Z6829 u68 68),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,Z2204,Z3327,(R (R Z5014 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5507 u87 87) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1500,(R Z7134 u116 116),Z1500,Z1500⟩,(R u49 Z2511 49),Z3735⟩,⟨⟨(R u90 Z491 90),(R Z6008 u68 68),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u40 Z1830 40),(R (R (R Z7630 u54 54) u116 116) u118 118),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u113 Z2952 113),(R Z4346 u87 87)⟩,⟨⟨Z717,Z6616,Z717,Z717⟩,⟨(R u48 (R u40 Z2039 40) 48),Z7845,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,Z3177,(R Z4837 u72 72)⟩,⟨⟨(R Z1075 u87 87),(R Z6874 u68 68),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u48 Z2247 48),Z3439,(R Z5045 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5055 u76 76) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z6880 u68 68),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,(R u48 Z2254 48),Z3460⟩,⟨⟨(R u65 Z239 65),(R (R Z5635 u106 106) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z7150 u54 54) u118 118),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,(R u49 Z2524 49),Z3760⟩,⟨⟨(R u15 Z517 15),Z6036,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u40 Z1835 40),(R Z7639 u92 92),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2961,Z4478⟩,⟨⟨Z722,(R (R Z6668 u54 54) u118 118),Z722,Z722⟩,⟨(R u40 Z2046 40),(R Z7850 u116 116),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R Z3201 u54 54),(R (R Z4846 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5166,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1322 90),(R (R Z6944 u54 54) u118 118),(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2304,Z3538⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5772 u106 106),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7243,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2551 49),Z3849⟩,⟨⟨Z587,Z6156,Z587,Z587⟩,⟨Z1900,Z7708,Z1900,Z1900⟩,(R u63 Z3025 63),(R (R Z4746 u72 72) u76 76)⟩,⟨⟨(R u79 Z750 79),(R Z6737 u68 68),(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2134 u106 106),(R u127 Z3248 127),(R Z4878 u72 72)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z5353 u86 86),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1381,Z7026,Z1381,Z1381⟩,Z2355,Z3595⟩,⟨⟨(R u40 Z371 40),(R Z5822 u106 106),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R Z1762 u106 106),(R (R Z7292 u54 54) u118 118),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2673 u20 20),Z3885⟩,⟨⟨Z669,(R (R Z6288 u54 54) u118 118),Z669,Z669⟩,⟨(R u40 Z1937 40),Z7755,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3086,(R (R Z4786 u72 72) u86 86)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6788 u68 68),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2151,(R u127 Z3291 127),(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨Z159,(R (R Z5405 u86 86) u120 120),Z159,Z159⟩,⟨Z1478,Z7077,Z1478,Z1478⟩,(R (R Z2395 u106 106) u112 112),Z3686⟩,⟨⟨Z459,(R Z5867 u120 120),Z459,Z459⟩,⟨Z1818,(R (R Z7484 u54 54) u118 118),Z1818,Z1818⟩,(R u127 Z2849 127),Z4170⟩,⟨⟨Z704,Z6552,Z704,Z704⟩,⟨(R Z2003 u47 47),(R Z7795 u116 116),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u63 Z3138 63),(R (R (R Z4806 u72 72) u87 87) u106 106)⟩,⟨⟨(R u84 Z952 84),(R Z6843 u68 68),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2219,Z3357,(R Z5024 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5099 u87 87) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1259 u26 26),Z6884,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u48 Z2260 48),Z3488⟩,⟨⟨Z255,Z5671,Z255,Z255⟩,⟨(R u90 Z1533 90),(R Z7164 u116 116),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u113 Z2529 113),Z3765⟩,⟨⟨(R u15 Z525 15),Z6080,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1846,(R Z7647 u92 92),Z1846,Z1846⟩,Z2986,(R Z4610 u120 120)⟩,⟨⟨(R u15 Z731 15),Z6688,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u48 (R u40 Z2050 40) 48),Z3222,(R Z4860 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5176 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1332 90),(R (R Z6979 u92 92) u116 116),(R u90 Z1332 90),(R u90 Z1332 90)⟩,Z2329,Z3559⟩,⟨⟨Z300,(R Z5786 u120 120),Z300,Z300⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7254 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2597 49),Z3863⟩,⟨⟨(R u15 Z621 15),(R Z6188 u92 92),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1912,(R (R Z7725 u54 54) u118 118),Z1912,Z1912⟩,(R u127 Z3050 127),(R (R Z4752 u72 72) u86 86)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z6744 u68 68),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,Z2139,(R u127 Z3253 127),(R (R Z4883 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5379 u86 86) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1389 u92 92) u95 95),Z7030,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R u48 Z2361 48),Z3633⟩,⟨⟨(R u1 Z424 1),(R Z5836 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1789,(R (R Z7368 u54 54) u118 118),Z1789,Z1789⟩,(R u49 Z2719 49),(R (R Z3986 u72 72) u86 86)⟩,⟨⟨Z686,Z6448,Z686,Z686⟩,⟨Z1957,(R (R Z7761 u54 54) u118 118),Z1957,Z1957⟩,Z3094,(R (R Z4791 u72 72) u86 86)⟩,⟨⟨Z864,(R Z6810 u68 68),Z864,Z864⟩,Z2155,Z3318,(R (R Z4946 u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5416 u86 86) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1490,(R (R (R Z7116 u54 54) u92 92) u118 118),Z1490,Z1490⟩,(R u127 (R u79 Z2443 79) 127),Z3708⟩,⟨⟨Z470,Z5930,Z470,Z470⟩,⟨Z1822,(R (R (R Z7576 u54 54) u92 92) u118 118),Z1822,Z1822⟩,(R u49 Z2921 49),(R Z4278 u86 86)⟩,⟨⟨Z709,Z6572,Z709,Z709⟩,⟨(R Z2025 u104 104),Z7833,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3153 127),(R (R Z4812 u72 72) u87 87)⟩,⟨⟨Z1023,(R Z6851 u68 68),Z1023,Z1023⟩,Z2238,Z3380,(R (R Z5033 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5135 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1265 90),Z6896,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3495⟩,⟨⟨Z264,(R Z5705 u120 120),Z264,Z264⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7168 u54 54) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2537 113),Z3797⟩,⟨⟨(R u79 Z555 79),(R (R Z6096 u54 54) u118 118),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z7676 u54 54) u92 92) u118 118),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,(R u90 Z2995 90),(R (R (R Z4736 u72 72) u76 76) u87 87)⟩,⟨⟨(R u15 Z738 15),(R Z6713 u68 68),(R u15 Z738 15),(R u15 Z738 15)⟩,Z2104,(R Z3227 u118 118),(R Z4866 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5190 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z6990 u54 54) u118 118),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,Z2344,Z3578⟩,⟨⟨(R u15 Z320 15),(R Z5797 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1734,(R (R Z7270 u54 54) u118 118),Z1734,Z1734⟩,(R u113 Z2633 113),Z3874⟩,⟨⟨(R u79 Z646 79),Z6220,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1922,Z7729,Z1922,Z1922⟩,(R u127 Z3061 127),(R Z4759 u72 72)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z6755 u68 68),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,Z2143,(R u127 Z3258 127),(R (R Z4888 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5387 u86 86) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1404,(R (R Z7036 u54 54) u118 118),Z1404,Z1404⟩,Z2365,Z3642⟩,⟨⟨(R u65 Z440 65),(R Z5842 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1799,(R Z7429 u92 92),Z1799,Z1799⟩,(R u113 Z2744 113),(R Z4014 u72 72)⟩,⟨⟨Z691,(R Z6464 u92 92),Z691,Z691⟩,⟨(R Z1972 u104 104),(R (R (R Z7766 u54 54) u116 116) u118 118),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z3119 u92 92) u116 116),(R (R (R Z4796 u72 72) u86 86) u120 120)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z6815 u68 68) u116 116),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,Z2162,Z3324,(R (R (R Z4963 u76 76) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5496 u87 87) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1495 u95 95),Z7131,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u48 (R u40 Z2469 40) 48),Z3719⟩,⟨⟨(R Z482 u26 26),(R (R Z5984 u68 68) u92 92),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1827,(R (R Z7603 u54 54) u118 118),Z1827,Z1827⟩,(R u113 Z2943 113),(R Z4322 u87 87)⟩,⟨⟨Z714,Z6600,Z714,Z714⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z7841 u116 116),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,(R u127 Z3164 127),(R (R Z4831 u72 72) u106 106)⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R Z6862 u68 68),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,(R u48 Z2243 48),Z3432,(R (R Z5040 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5156,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1287,Z6909,Z1287,Z1287⟩,Z2295,Z3517⟩,⟨⟨Z270,(R Z5765 u120 120),Z270,Z270⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z7172 u54 54) u118 118),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R u49 Z2544 49),Z3830⟩,⟨⟨Z579,Z6136,Z579,Z579⟩,⟨Z1893,(R (R (R Z7687 u54 54) u92 92) u118 118),Z1893,Z1893⟩,(R u90 Z3009 90),(R (R Z4742 u72 72) u76 76)⟩,⟨⟨(R u79 Z744 79),(R Z6726 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2125,(R u63 Z3233 63),(R (R Z4873 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5322 u86 86) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,Z7000,Z1341,Z1341⟩,(R u48 Z2349 48),Z3586⟩,⟨⟨Z354,(R Z5815 u120 120),Z354,Z354⟩,⟨Z1750,Z7286,Z1750,Z1750⟩,(R Z2645 u116 116),Z3879⟩,⟨⟨(R u79 Z657 79),(R Z6248 u92 92),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1928 40),(R Z7738 u116 116),(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3071,(R (R Z4765 u72 72) u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z6762 u54 54) u68 68) u118 118),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2147,(R u63 Z3266 63),(R (R Z4902 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5398 u86 86) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1420 u20 20) u26 26) u32 32),(R Z7050 u116 116),(R (R (R Z1420 u20 20) u26 26) u32 32),(R (R (R Z1420 u20 20) u26 26) u32 32)⟩,Z2382,Z3651⟩,⟨⟨(R u65 Z449 65),(R (R Z5850 u106 106) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1812,(R (R Z7451 u54 54) u118 118),Z1812,Z1812⟩,(R u63 Z2815 63),(R (R Z4062 u76 76) u87 87)⟩,⟨⟨Z696,(R Z6492 u92 92),Z696,Z696⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z7789 u54 54) u118 118),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R (R Z3123 u92 92) u116 116),(R (R Z4801 u72 72) u87 87)⟩,⟨⟨Z917,(R Z6834 u68 68),Z917,Z917⟩,(R Z2210 u47 47),Z3328,(R Z5015 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5595 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1508,(R (R Z7135 u54 54) u118 118),Z1508,Z1508⟩,(R u49 Z2514 49),Z3739⟩,⟨⟨(R u90 Z502 90),(R Z6012 u68 68),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u40 Z1831 40),(R (R Z7632 u54 54) u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u113 Z2953 113),(R (R Z4358 u87 87) u120 120)⟩,⟨⟨Z718,(R (R Z6624 u54 54) u118 118),Z718,Z718⟩,⟨(R u40 Z2040 40),(R (R (R Z7846 u54 54) u116 116) u118 118),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3196,(R Z4839 u72 72)⟩,⟨⟨Z1081,(R (R Z6875 u68 68) u116 116),Z1081,Z1081⟩,(R u48 Z2248 48),Z3451,(R Z5046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5078 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1153 u24 24),(R (R (R (R Z6881 u54 54) u68 68) u116 116) u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u48 Z2255 48),Z3462⟩,⟨⟨Z244,(R Z5644 u120 120),Z244,Z244⟩,⟨(R u96 Z1529 96),Z7159,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u113 Z2525 113),Z3762⟩,⟨⟨(R u15 Z518 15),Z6052,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u40 Z1836 40),(R (R Z7640 u92 92) u116 116),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2965,(R Z4502 u120 120)⟩,⟨⟨Z723,Z6672,Z723,Z723⟩,⟨(R u48 (R u40 Z2047 40) 48),(R (R (R Z7852 u54 54) u116 116) u118 118),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,(R Z3203 u54 54),(R Z4847 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5169 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1323 90),(R (R Z6969 u54 54) u118 118),(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R Z2318 u47 47),Z3540⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z5773 u106 106),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7246 u54 54) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2575 113),Z3854⟩,⟨⟨Z588,(R (R Z6164 u54 54) u118 118),Z588,Z588⟩,⟨Z1901,Z7719,Z1901,Z1901⟩,(R u63 Z3037 63),(R (R (R Z4748 u72 72) u76 76) u120 120)⟩,⟨⟨(R u79 Z751 79),(R Z6738 u68 68),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2135,(R u127 Z3249 127),(R (R Z4880 u72 72) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5360 u86 86) u120 120),Z88,Z88⟩,⟨Z1382,Z7027,Z1382,Z1382⟩,Z2358,Z3613⟩,⟨⟨Z406,(R Z5829 u120 120),Z406,Z406⟩,⟨(R Z1763 u106 106),(R (R (R Z7341 u54 54) u92 92) u118 118),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2700,Z3886⟩,⟨⟨Z671,(R (R Z6344 u54 54) u118 118),Z671,Z671⟩,⟨(R u40 Z1939 40),(R Z7756 u116 116),(R u40 Z1939 40),(R u40 Z1939 40)⟩,Z3087,(R (R Z4787 u72 72) u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z6791 u54 54) u68 68) u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2152,(R u127 (R u96 Z3294 96) 127),(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5409 u86 86) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1481,(R (R Z7080 u54 54) u118 118),Z1481,Z1481⟩,(R (R Z2396 u106 106) u112 112),Z3697⟩,⟨⟨Z460,(R Z5872 u120 120),Z460,Z460⟩,⟨(R u40 Z1819 40),Z7485,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R (R Z2855 u87 87) u120 120),(R Z4178 u120 120)⟩,⟨⟨Z705,(R (R Z6561 u54 54) u118 118),Z705,Z705⟩,⟨Z2015,(R (R Z7796 u54 54) u118 118),Z2015,Z2015⟩,(R u63 Z3140 63),(R (R Z4808 u72 72) u87 87)⟩,⟨⟨(R Z969 u87 87),(R (R Z6845 u68 68) u116 116),(R Z969 u87 87),(R Z969 u87 87)⟩,Z2223,Z3359,(R (R Z5026 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5101 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1260 u26 26),(R Z6889 u92 92),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u48 Z2261 48),Z3489⟩,⟨⟨Z261,(R Z5677 u120 120),Z261,Z261⟩,⟨(R u96 (R u90 Z1538 90) 96),(R (R Z7165 u54 54) u118 118),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,(R u113 Z2530 113),Z3773⟩,⟨⟨(R u15 Z531 15),Z6084,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z7649 u92 92) u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R Z2987 u26 26),(R Z4638 u120 120)⟩,⟨⟨(R u15 Z732 15),(R (R Z6696 u54 54) u118 118),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2083,(R Z3224 u118 118),(R (R Z4861 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5177 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1333 90),(R (R (R Z6980 u54 54) u92 92) u118 118),(R u90 Z1333 90),(R u90 Z1333 90)⟩,Z2331,Z3561⟩,⟨⟨(R u15 Z308 15),(R Z5787 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7255 u54 54) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2598 49),Z3866⟩,⟨⟨(R u15 Z622 15),Z6196,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1918,Z7726,Z1918,Z1918⟩,(R u127 Z3051 127),(R (R Z4753 u72 72) u87 87)⟩,⟨⟨Z758,(R (R (R Z6746 u54 54) u68 68) u118 118),Z758,Z758⟩,Z2140,(R u127 Z3254 127),(R (R Z4884 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5380 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z7032 u54 54) u118 118),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R u48 Z2362 48),Z3637⟩,⟨⟨(R u1 Z426 1),(R Z5838 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1796,(R (R Z7390 u54 54) u118 118),Z1796,Z1796⟩,(R u113 Z2738 113),(R (R Z3990 u72 72) u87 87)⟩,⟨⟨Z688,(R Z6452 u92 92),Z688,Z688⟩,⟨Z1959,Z7762,Z1959,Z1959⟩,Z3100,(R (R (R Z4792 u72 72) u86 86) u106 106)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z6812 u68 68),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z2156,Z3319,(R (R Z4947 u76 76) u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z5440 u87 87) u120 120),Z194,Z194⟩,⟨Z1491,Z7118,Z1491,Z1491⟩,(R u127 (R u79 Z2446 79) 127),Z3710⟩,⟨⟨Z472,(R Z5960 u68 68),Z472,Z472⟩,⟨(R u40 Z1824 40),Z7584,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u49 Z2929 49),(R (R Z4302 u86 86) u120 120)⟩,⟨⟨Z710,Z6580,Z710,Z710⟩,⟨(R Z2027 u104 104),(R (R Z7838 u54 54) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3154 127),(R Z4826 u72 72)⟩,⟨⟨Z1025,(R (R Z6853 u68 68) u116 116),Z1025,Z1025⟩,Z2240,Z3417,(R Z5034 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5150 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1267 90),(R (R Z6899 u54 54) u118 118),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3496⟩,⟨⟨Z267,(R Z5706 u120 120),Z267,Z267⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7169,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2538 113),Z3799⟩,⟨⟨(R u79 Z556 79),Z6108,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z7680 u54 54) u92 92) u118 118),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,(R u90 Z2998 90),(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z6714 u68 68),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,Z2107,(R Z3228 u118 118),(R Z4867 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5191 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u90 Z1337 90) u92 92),Z6995,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,Z2345,Z3579⟩,⟨⟨(R u79 Z341 79),(R (R Z5799 u106 106) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1735,(R Z7280 u116 116),Z1735,Z1735⟩,(R u113 Z2634 113),Z3875⟩,⟨⟨(R u79 Z647 79),(R (R Z6225 u54 54) u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1923,(R (R (R Z7730 u54 54) u116 116) u118 118),Z1923,Z1923⟩,(R u127 Z3062 127),(R Z4760 u72 72)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z6758 u68 68),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,Z2144,(R u127 Z3260 127),(R Z4896 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5388 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),Z7043,(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,Z2366,Z3644⟩,⟨⟨(R u65 Z441 65),(R (R Z5844 u106 106) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1800,(R (R (R Z7432 u54 54) u92 92) u118 118),Z1800,Z1800⟩,(R u113 Z2745 113),(R Z4018 u72 72)⟩,⟨⟨Z693,(R Z6472 u92 92),Z693,Z693⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7767 u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R Z3120 u92 92),(R (R Z4797 u72 72) u86 86)⟩,⟨⟨(R Z889 u26 26),(R (R Z6818 u68 68) u92 92),(R Z889 u26 26),(R Z889 u26 26)⟩,Z2189,Z3325,(R (R Z4988 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5498 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1496 u95 95),Z7132,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u48 (R Z2477 u47 47) 48),Z3722⟩,⟨⟨(R Z483 u26 26),(R Z5992 u68 68),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1828,(R Z7620 u116 116),Z1828,Z1828⟩,(R u113 Z2946 113),(R Z4338 u87 87)⟩,⟨⟨Z715,Z6608,Z715,Z715⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z7843 u116 116),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,(R u127 Z3165 127),(R Z4833 u72 72)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R Z6870 u68 68),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,Z2245,Z3434,(R (R Z5041 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5158 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1319 90),(R (R Z6915 u54 54) u118 118),(R u90 Z1319 90),(R u90 Z1319 90)⟩,Z2300,Z3528⟩,⟨⟨Z282,(R Z5768 u106 106),Z282,Z282⟩,⟨(R u96 (R u88 Z1652 88) 96),(R (R Z7200 u54 54) u118 118),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,(R u49 Z2545 49),Z3842⟩,⟨⟨Z580,Z6140,Z580,Z580⟩,⟨Z1894,(R (R Z7695 u54 54) u118 118),Z1894,Z1894⟩,(R Z3012 u106 106),(R (R Z4743 u72 72) u76 76)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z6729 u54 54) u68 68) u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,(R Z2130 u106 106),(R u63 Z3237 63),(R Z4874 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5324 u86 86) u87 87) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1343,(R (R Z7007 u54 54) u118 118),Z1343,Z1343⟩,(R u48 Z2350 48),Z3587⟩,⟨⟨(R u40 Z360 40),(R Z5817 u106 106),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1751,(R (R Z7288 u54 54) u118 118),Z1751,Z1751⟩,(R Z2670 u20 20),Z3880⟩,⟨⟨(R u79 Z658 79),Z6264,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1931,(R (R Z7739 u54 54) u118 118),Z1931,Z1931⟩,Z3073,(R Z4766 u72 72)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6774 u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2148,(R u63 (R u48 Z3267 48) 63),(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5400 u86 86) u106 106) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1452,(R (R Z7051 u54 54) u118 118),Z1452,Z1452⟩,Z2383,Z3661⟩,⟨⟨(R u65 Z450 65),(R (R Z5851 u106 106) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1813,(R (R Z7459 u54 54) u118 118),Z1813,Z1813⟩,(R u63 Z2820 63),(R Z4118 u76 76)⟩,⟨⟨Z697,Z6532,Z697,Z697⟩,⟨Z1977,(R (R Z7792 u54 54) u118 118),Z1977,Z1977⟩,(R u63 Z3126 63),(R (R Z4803 u72 72) u87 87)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z6837 u54 54) u68 68) u118 118),(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2212 u47 47),Z3351,(R (R Z5018 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5614 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1509,Z7136,Z1509,Z1509⟩,(R u49 Z2515 49),Z3756⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6016 u68 68),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1832,(R Z7633 u92 92),Z1832,Z1832⟩,(R u113 Z2955 113),(R Z4362 u87 87)⟩,⟨⟨Z719,Z6628,Z719,Z719⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z7847 u116 116),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,(R Z3198 u54 54),(R Z4841 u72 72)⟩,⟨⟨Z1082,(R (R (R Z6876 u54 54) u68 68) u118 118),Z1082,Z1082⟩,(R u48 Z2249 48),Z3452,(R (R Z5048 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5085 u86 86) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1154 u24 24),(R (R Z6882 u68 68) u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2258,Z3464⟩,⟨⟨Z247,(R Z5651 u120 120),Z247,Z247⟩,⟨(R u96 Z1530 96),Z7162,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u113 Z2526 113),Z3763⟩,⟨⟨(R u15 Z519 15),(R Z6056 u92 92),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u40 Z1837 40),(R (R (R Z7641 u54 54) u92 92) u118 118),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2977,Z4510⟩,⟨⟨(R u15 Z726 15),(R Z6680 u116 116),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u48 (R u40 Z2048 40) 48),Z3209,(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5173 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1324 90),(R Z6971 u92 92),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R Z2319 u47 47),Z3542⟩,⟨⟨(R Z298 u86 86),(R Z5776 u120 120),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7248,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2577 113),Z3860⟩,⟨⟨Z618,Z6168,Z618,Z618⟩,⟨Z1905,Z7723,Z1905,Z1905⟩,(R u127 Z3045 127),(R (R Z4749 u72 72) u76 76)⟩,⟨⟨(R u79 Z753 79),(R Z6742 u68 68),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2137,(R u127 Z3250 127),(R Z4881 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5373 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1387,(R Z7028 u116 116),Z1387,Z1387⟩,(R u48 Z2359 48),Z3620⟩,⟨⟨(R u1 Z414 1),Z5831,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1765,Z7349,Z1765,Z1765⟩,(R u49 Z2712 49),(R (R Z3973 u72 72) u76 76)⟩,⟨⟨Z678,Z6420,Z678,Z678⟩,⟨Z1942,(R (R Z7757 u54 54) u118 118),Z1942,Z1942⟩,Z3089,(R (R Z4789 u72 72) u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6806 u68 68) u92 92),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2153,(R u127 (R u96 Z3297 96) 127),(R (R Z4942 u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5411 u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1482,(R Z7107 u92 92),Z1482,Z1482⟩,(R (R Z2397 u106 106) u112 112),Z3703⟩,⟨⟨Z463,Z5882,Z463,Z463⟩,⟨Z1820,(R (R (R Z7486 u54 54) u116 116) u118 118),Z1820,Z1820⟩,(R u49 Z2917 49),Z4186⟩,⟨⟨Z707,(R (R Z6564 u54 54) u118 118),Z707,Z707⟩,⟨Z2016,Z7814,Z2016,Z2016⟩,(R u127 Z3151 127),(R (R (R Z4810 u72 72) u87 87) u120 120)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z6846 u54 54) u68 68) u118 118),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,Z2224,Z3375,(R Z5027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5124 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1262 90),Z6891,(R u90 Z1262 90),(R u90 Z1262 90)⟩,Z2276,Z3491⟩,⟨⟨Z262,(R Z5684 u120 120),Z262,Z262⟩,⟨(R u96 (R u90 Z1539 90) 96),Z7166,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,(R u113 Z2531 113),Z3793⟩,⟨⟨(R u79 Z550 79),Z6088,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z7650 u54 54) u92 92) u118 118),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R Z2989 u26 26),(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R u15 Z733 15),(R (R (R Z6704 u54 54) u116 116) u118 118),(R u15 Z733 15),(R u15 Z733 15)⟩,Z2084,(R Z3225 u118 118),(R Z4863 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5184 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1334 90),(R Z6981 u92 92),(R u90 Z1334 90),(R u90 Z1334 90)⟩,Z2342,Z3572⟩,⟨⟨(R u15 Z309 15),Z5791,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7262 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2610 49),Z3868⟩,⟨⟨(R u15 Z634 15),Z6204,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1919,(R Z7727 u116 116),Z1919,Z1919⟩,(R u127 Z3056 127),(R Z4755 u72 72)⟩,⟨⟨(R u15 Z759 15),(R Z6747 u68 68),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2141,(R u127 Z3255 127),(R (R (R Z4886 u72 72) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5381 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R (R Z7034 u54 54) u116 116) u118 118),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R u48 Z2363 48),Z3639⟩,⟨⟨(R u65 Z434 65),(R (R Z5840 u106 106) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1797,(R (R Z7397 u54 54) u118 118),Z1797,Z1797⟩,(R u113 Z2739 113),(R Z4002 u72 72)⟩,⟨⟨Z689,(R Z6456 u92 92),Z689,Z689⟩,⟨Z1968,(R (R Z7764 u54 54) u118 118),Z1968,Z1968⟩,Z3109,(R (R Z4793 u72 72) u86 86)⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z6813 u68 68),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,Z2157,Z3320,(R (R (R Z4949 u76 76) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5451 u87 87) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1493,Z7123,Z1493,Z1493⟩,(R u127 (R u79 Z2447 79) 127),Z3716⟩,⟨⟨(R Z480 u26 26),(R Z5964 u68 68),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u40 Z1825 40),(R (R Z7595 u54 54) u118 118),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u49 Z2932 49),(R Z4310 u86 86)⟩,⟨⟨Z711,Z6584,Z711,Z711⟩,⟨(R Z2028 u104 104),Z7839,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3162 127),(R Z4829 u72 72)⟩,⟨⟨Z1048,(R (R (R Z6854 u54 54) u68 68) u118 118),Z1048,Z1048⟩,Z2241,Z3418,(R (R Z5036 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5152,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1268 90),Z6900,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R (R Z2293 u76 76) u112 112),Z3498⟩,⟨⟨Z268,(R Z5758 u120 120),Z268,Z268⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7170 u54 54) u116 116) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2540 113),Z3800⟩,⟨⟨(R u79 Z557 79),Z6120,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1871,(R (R (R Z7683 u54 54) u92 92) u118 118),Z1871,Z1871⟩,(R u90 Z3004 90),(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R u79 Z742 79),(R (R Z6719 u68 68) u92 92),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2108,(R Z3229 u118 118),(R Z4868 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5317 u86 86) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z6998 u116 116),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,Z2347,Z3581⟩,⟨⟨(R u79 Z344 79),(R Z5801 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1736,(R (R Z7281 u54 54) u118 118),Z1736,Z1736⟩,(R u113 Z2635 113),Z3876⟩,⟨⟨(R u79 Z648 79),(R (R Z6228 u54 54) u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1924,(R Z7731 u116 116),Z1924,Z1924⟩,(R u127 Z3063 127),(R (R Z4761 u72 72) u106 106)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z6759 u68 68),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,Z2145,(R u127 (R Z3263 u95 95) 127),(R Z4897 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5394 u86 86) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1416 u20 20) u26 26) u32 32),Z7048,(R (R (R Z1416 u20 20) u26 26) u32 32),(R (R (R Z1416 u20 20) u26 26) u32 32)⟩,Z2367,Z3645⟩,⟨⟨(R u65 Z446 65),(R Z5845 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1808,Z7440,Z1808,Z1808⟩,(R Z2750 u118 118),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z694,(R Z6476 u92 92),Z694,Z694⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z7768 u54 54) u118 118),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R (R Z3121 u92 92) u116 116),(R (R Z4798 u72 72) u86 86)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),(R (R (R (R Z6827 u54 54) u68 68) u92 92) u118 118),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,Z2191,Z3326,(R (R Z4999 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5506 u87 87) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1497 u95 95),Z7133,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2509 49),Z3733⟩,⟨⟨(R Z485 u26 26),(R Z6000 u68 68),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u40 Z1829 40),(R Z7624 u116 116),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u113 Z2947 113),(R (R Z4342 u87 87) u106 106)⟩,⟨⟨Z716,Z6612,Z716,Z716⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z7844 u54 54) u118 118),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,(R u127 Z3166 127),(R (R Z4835 u72 72) u120 120)⟩,⟨⟨(R Z1074 u86 86),(R Z6873 u68 68),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2246,Z3437,(R (R Z5044 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5162 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1320 90),Z6921,(R u90 Z1320 90),(R u90 Z1320 90)⟩,Z2302,Z3533⟩,⟨⟨Z291,(R Z5769 u106 106),Z291,Z291⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R (R Z7225 u54 54) u118 118),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,(R u49 Z2549 49),Z3847⟩,⟨⟨Z581,Z6148,Z581,Z581⟩,⟨Z1896,Z7701,Z1896,Z1896⟩,Z3018,(R (R (R Z4744 u72 72) u76 76) u106 106)⟩,⟨⟨(R u79 Z747 79),(R Z6731 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,(R Z2131 u106 106),(R u63 Z3238 63),(R (R Z4876 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5326 u86 86) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1364,(R (R Z7014 u54 54) u118 118),Z1364,Z1364⟩,(R u48 Z2351 48),Z3589⟩,⟨⟨Z364,(R Z5818 u106 106),Z364,Z364⟩,⟨(R Z1759 u106 106),(R (R (R Z7290 u54 54) u116 116) u118 118),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R Z2671 u20 20),Z3881⟩,⟨⟨(R u79 Z659 79),Z6272,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1933,Z7740,Z1933,Z1933⟩,Z3082,(R Z4767 u72 72)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6781 u68 68) u92 92),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2149,(R u63 (R u48 Z3270 48) 63),(R Z4915 u76 76)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z5401 u86 86) u106 106),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1470,(R Z7070 u92 92),Z1470,Z1470⟩,Z2384,Z3663⟩,⟨⟨(R u65 Z452 65),(R Z5861 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1815,(R (R Z7477 u54 54) u118 118),Z1815,Z1815⟩,(R u63 Z2826 63),(R Z4130 u87 87)⟩,⟨⟨Z702,Z6540,Z702,Z702⟩,⟨(R u40 Z1978 40),Z7793,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u63 Z3127 63),(R (R Z4804 u72 72) u87 87)⟩,⟨⟨(R Z941 u20 20),(R Z6839 u68 68),(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z2214 u47 47),Z3352,(R Z5019 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5622 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1510,Z7141,Z1510,Z1510⟩,(R u49 Z2518 49),Z3758⟩,⟨⟨Z512,(R (R (R Z6024 u54 54) u68 68) u118 118),Z512,Z512⟩,⟨Z1833,(R Z7637 u92 92),Z1833,Z1833⟩,(R u113 Z2956 113),(R Z4366 u87 87)⟩,⟨⟨Z720,Z6656,Z720,Z720⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z7848 u54 54) u118 118),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,(R Z3199 u54 54),(R (R Z4842 u72 72) u106 106)⟩,⟨⟨Z1084,(R Z6877 u68 68),Z1084,Z1084⟩,Z2252,Z3456,(R Z5050 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17941 ok17941)
