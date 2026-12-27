import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s30829 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1062930883168108564) (lf 57349)) (node (lf 2214797329) (lf 136350381572192) (lf 7748542346939895201862) (lf 2214797329)) (node (lf 7046995977) (lf 1116992771199860790) (lf 7046995977) (lf 7046995977)) (node (lf 15772246187) (lf 945870277333106768) (lf 15772246187) (lf 15772246187))) (node (node (lf 2751668233) (lf 3539313) (lf 882795693897973796) (lf 2751668233)) (node (lf 89464347826477860678582280) (lf 119852807847952) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 102158438020456222141603906) (lf 666607518017028104) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867109) (lf 7231871349203642138632) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570224147) (lf 89620398833688) (lf 801734195918815274) (lf 5570224147)) (node (lf 62125695639569) (lf 6715371533333206204444) (lf 62125695639569) (lf 62125695639569)) (node (lf 16644751512) (lf 945837291984273428) (lf 16644751512) (lf 16644751512)) (node (lf 14020102025499227553884) (lf 7231790286609372577804) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959644179) (lf 878304194132918326) (lf 1098999263142838320) (lf 3959644179)) (node (lf 16980123835) (lf 981877083783921704) (lf 16980123835) (lf 16980123835)) (node (lf 942187) (lf 115461539381296) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3424585) (lf 7748569341049868779540) (lf 1204363)) (node (lf 1368227) (lf 1080947480969019408) (lf 9002956974950468698186) (lf 1368227)) (node (lf 59928820162635) (lf 9298122889031309770816) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554573168868) (lf 134153237332072) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476770955) (lf 3441021) (lf 9002947946860493013028) (lf 11476770955)) (node (lf 1053937981793255562) (lf 6198808653873847435288) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929188018558074372242) (lf 105012488110088) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549845) (lf 882780298319101960) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981046450943836164) (lf 878301993364799516) (lf 8117504234619358806058) (lf 10182981046450943836164)) (node (lf 16443138213) (lf 819740899189112860) (lf 16443138213) (lf 16443138213)) (node (lf 1126020867820175514) (lf 891817740586237988) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16980484317) (lf 7674584201973245181964) (lf 16980484317) (lf 16980484317))) (node (node (lf 51129237020685) (lf 963877535123947578) (lf 990899676335603768) (lf 51129237020685)) (node (lf 1564855) (lf 9298275998224501112872) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 990896933328093234) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 8707773006888699510796) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 747687705076613156) (lf 9463472261)) (node (lf 96218610196615) (lf 954855485616750608) (lf 990907373722501202) (lf 96218610196615)) (node (lf 59928551661581) (lf 131948912312396) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454063665) (lf 630578721601978376) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000833945388945089052676) (lf 92369915805712) (lf 765703203097755686) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 7822203197156533583896) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 860285394758287372) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 74773770469384) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 783718705078321192) (lf 115454224302128) (lf 3691192343)) (node (lf 135801968320663) (lf 1116978477548699676) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555702301) (lf 860280998456541222) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056431) (lf 6567806579146423091212) (lf 2056431) (lf 2056431))) (node (node (lf 10537312397) (lf 1135012670153392192) (lf 115455700910136) (lf 10537312397)) (node (lf 1614019) (lf 9298023799943902789678) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 909834883244310596) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 9003074034455920082956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 936838887815643172) (lf 10134560903)) (node (lf 31339370061863) (lf 864791188308672528) (lf 31339370061863) (lf 31339370061863)) (node (lf 1712209) (lf 1135026961187078234) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 6272631650169745866760) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171591) (lf 10939531280) (lf 8117450189224807006246) (lf 1171591)) (node (lf 3288719377) (lf 9150449835259330035736) (lf 3288719377) (lf 3288719377)) (node (lf 12618104422856248573974) (lf 1062926485121916940) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 9002920909869565952008) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759285257) (lf 107213658783784) (lf 1098987168514752560) (lf 31337759285257)) (node (lf 11511056563710617518104) (lf 9150404808059149271080) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1135028616763703452) (lf 891817740988891178) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657838145) (lf 1062926485121531916) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 1080980471888609364) (lf 909834883848290372) (lf 1319067)) (node (lf 1026937276495052932) (lf 7822257256844736544822) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274537) (lf 990900782491205702) (lf 7047274537) (lf 7047274537)) (node (lf 3162419) (lf 81367618945044) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3473729) (lf 7748515297854340235284) (lf 155655)) (node (lf 6509830161) (lf 1117024662070427760) (lf 8117513257211776352326) (lf 6509830161)) (node (lf 58829979623499) (lf 102261024456762) (lf 58829979623499) (lf 58829979623499)) (node (lf 68727060930637) (lf 990907373118521426) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 83572078723204) (lf 3342709) (lf 891802893152731172) (lf 83572078723204)) (node (lf 11342758052) (lf 116554675683344) (lf 11342758052) (lf 11342758052)) (node (lf 102158438020456222074355730) (lf 105012487651336) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250681428) (lf 9002758780282980319240) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12013707411) (lf 963859940656201752) (lf 882798990016839722) (lf 12013707411)) (node (lf 11289668611578869858322) (lf 7822176177757792567324) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104576584825608357357961242) (lf 1062954525352886292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 7748299120674179547148) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361555) (lf 963877534855512118) (lf 7453367409167124955186) (lf 10537361555)) (node (lf 1581213) (lf 1134999473396219944) (lf 1581213) (lf 1581213)) (node (lf 1990885) (lf 12818645040) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 882782499758440460) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 8117513229723985657876) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 783712100156669968) (lf 1062960569982451786) (lf 10773348921001831055364)) (node (lf 42336231399437) (lf 1135012667535917120) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 5460866824533992112136) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3383707) (lf 9002956954059747770404) (lf 11476885643)) (node (lf 3288686605) (lf 7822122132363240767512) (lf 3288686605) (lf 3288686605)) (node (lf 51132995625029) (lf 1098983321566609416) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147507) (lf 990866690986606600) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312403) (lf 878307490923020316) (lf 9003001993354556440618) (lf 10537312403)) (node (lf 2007189) (lf 9150449837458353291292) (lf 2007189) (lf 2007189)) (node (lf 53332555817037) (lf 936853736860024868) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056863) (lf 8707601870102859120652) (lf 1056863) (lf 1056863))) (node (node (lf 10478164982626875817996) (lf 1080971125435793466) (lf 936857579513495608) (lf 10478164982626875817996)) (node (lf 70922862534705) (lf 819750796135940142) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047258149) (lf 107764957872184) (lf 7047258149) (lf 7047258149)) (node (lf 3473689) (lf 936825695286984716) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3178845) (lf 7231889378995314442276) (lf 10000375941)) (node (lf 100617059360903) (lf 1116985074618007568) (lf 9003074072938827055186) (lf 100617059360903)) (node (lf 14027415695) (lf 963886874932985940) (lf 14027415695) (lf 14027415695)) (node (lf 111225898279995991730552880) (lf 6124985639985762959368) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10470137994) (lf 100066497314832) (lf 882796790993518630) (lf 10470137994)) (node (lf 91277957943850287122169870) (lf 7084369463003828371480) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785941) (lf 891817738975625228) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926621024313) (lf 7674728314962298044424) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10268893331) (lf 837761900606865448) (lf 134148203675696) (lf 10268893331)) (node (lf 1107989974220062870) (lf 783718699239850024) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718556701) (lf 882796792805621798) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 7674611223571009454092) (lf 1958079) (lf 1958079))) (node (node (lf 8117288054694580748428) (lf 119852807847971) (lf 1062970465587003448) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1116988373153185838) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 990899682979577924) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 7453223277486374420500) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 1062939679261065252) (lf 13355835527)) (node (lf 57728185999399) (lf 1116992771199516688) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192781) (lf 105013293342740) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577896691) (lf 7305649318299359805448) (lf 16577896691) (lf 16577896691))) (node (node (lf 82208726765350394861289480) (lf 136352529055760) (lf 8707809049979369701414) (lf 82208726765350394861289480)) (node (lf 62125695688745) (lf 83569326784536) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577650887) (lf 860280997248581652) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 8117513223126915891208) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893333) (lf 1135014319756378152) (lf 1062960569982206000) (lf 10268893333)) (node (lf 11585104751532957909034) (lf 837761896110571560) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 794719) (lf 105014769811498) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 7748434228663000907788) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269911) (lf 117660831187030) (lf 8117504248913009967172) (lf 1269911)) (node (lf 12027736550504384708614) (lf 8043645207327418089526) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807751488355205487820840) (lf 1062958376529264710) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359031) (lf 936830091722620948) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 9002893894868871446548) (lf 1138821)) (node (lf 12953329817) (lf 756688302966505488) (lf 8707854103567829532742) (lf 12953329817)) (node (lf 99740291233316286277107722) (lf 1080969471202000960) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630630988) (lf 1098993770618060882) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 92369178402948) (lf 3449251) (lf 8117477209723059650596) (lf 92369178402948)) (node (lf 1400875) (lf 1135024762163740688) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 882780300131205128) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028083) (lf 7231889363602151653384) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 1080971123154092056) (lf 7305793452179133595690) (lf 14161240211)) (node (lf 12282388627) (lf 8855193845887406506012) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439131) (lf 747687704472633380) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 9002677717688710758412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 1116999922186387510) (lf 936846586007912498) (lf 12550627475)) (node (lf 138551351525532) (lf 963862685677174824) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990887) (lf 134153237332016) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 8117459182130410602508) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 8707854076080038838292) (lf 2483101701)) (node (lf 1368103) (lf 85768349646864) (lf 8707809073069113884752) (lf 1368103)) (node (lf 51132727140421) (lf 981901273039798348) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958123) (lf 630578717843881992) (lf 1958123) (lf 1958123))) (node (node (lf 1155085) (lf 107212852977692) (lf 1062939679261524004) (lf 1155085)) (node (lf 7315218445) (lf 756688305382555672) (lf 7315218445) (lf 7315218445)) (node (lf 46734814781461) (lf 860277698176778252) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 8117369107938839773192) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108525703317) (lf 963877533110681628) (lf 882803388063301680) (lf 117108525703317)) (node (lf 31339772796967) (lf 1080949679992700956) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 990896932388569124) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 747674507715854348) (lf 974959) (lf 974959))) (node (node (lf 10537361549) (lf 105564055633984) (lf 990902974870536248) (lf 10537361549)) (node (lf 96718788228421268019740704) (lf 7822257252446690033710) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564549) (lf 115461539381304) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 945832894541742092) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 765702103586127908) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 864786790262095888) (lf 1099008059235991656) (lf 8486285992611741450374)) (node (lf 13624729743) (lf 1117009263874277460) (lf 13624729743) (lf 13624729743)) (node (lf 1153054011731837136) (lf 7231790284410349322248) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1140973579) (lf 105564055535632) (lf 1098969576328527910) (lf 1140973579)) (node (lf 131403384971407) (lf 8855256894083166552088) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832803989) (lf 936853735249412108) (lf 14832803989) (lf 14832803989)) (node (lf 16712130805) (lf 8707745983091911983112) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159251) (lf 864783491928686632) (lf 945863679390810160) (lf 12282159251)) (node (lf 66524816023607) (lf 9150368779262130241576) (lf 66524816023607) (lf 66524816023607)) (node (lf 105181121531399715726983196) (lf 1098983323579875366) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658067569) (lf 801717702841729036) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 131952334995532) (lf 7748524331441874059332) (lf 221207)) (node (lf 55531042086981) (lf 9298113871936450363438) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 1062957277017636932) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 738671709728833556) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3178861) (lf 909817289648832548) (lf 1122313)) (node (lf 57727649128485) (lf 105558217064464) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510223377) (lf 107764958093380) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 8117306057544056471560) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072136) (lf 756694357796782104) (lf 1062940778773151782) (lf 82209907429036952849072136)) (node (lf 4362477609) (lf 8855392002071987912728) (lf 4362477609) (lf 4362477609)) (node (lf 16711868629) (lf 105013293023252) (lf 16711868629) (lf 16711868629)) (node (lf 2072701) (lf 990866691792273416) (lf 2072701) (lf 2072701))) (node (node (lf 10268876937) (lf 107214061273134) (lf 114356189265968) (lf 10268876937)) (node (lf 12550824091) (lf 864783492532666408) (lf 12550824091) (lf 12550824091)) (node (lf 12986944728738600452128) (lf 4228317232) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162371) (lf 891789696731381772) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 119857706958938) (lf 8707809066472044118084) (lf 1564823)) (node (lf 5436399685) (lf 9298023804341949300790) (lf 5436399685) (lf 5436399685)) (node (lf 7315742763) (lf 945866978798223434) (lf 7315742763) (lf 7315742763)) (node (lf 3211577) (lf 1062930883168043028) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 891794097059708948) (lf 1138823)) (node (lf 319523) (lf 864774695634010128) (lf 8117504252211544850506) (lf 319523)) (node (lf 15772246155) (lf 8855392024062220468288) (lf 15772246155) (lf 15772246155)) (node (lf 1135039063399416036) (lf 1062970465587028060) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033287691) (lf 3219847) (lf 7748569349845961801764) (lf 5033287691)) (node (lf 129205167055019) (lf 138546787385360) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953375891) (lf 936823495659749384) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028053) (lf 8707628889501600137224) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15944596496403) (lf 878294296783290396) (lf 9002893906963499352106) (lf 15944596496403)) (node (lf 1466533) (lf 783712102170083356) (lf 1466533) (lf 1466533)) (node (lf 120410684874907) (lf 860285396368900132) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050845) (lf 738667308461096972) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698373275) (lf 878307492936286266) (lf 891820483057057848) (lf 14698373275)) (node (lf 516151) (lf 1116985074618466344) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 882803389875388466) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 7674755338759085572108) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 6272640672762163413028) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 819747494782369808) (lf 9003002014245277368400) (lf 88859811120685952419553314)) (node (lf 51132727140365) (lf 1135023662652096588) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958063) (lf 7305541231908302716936) (lf 1958063) (lf 1958063))) (node (node (lf 42333143965709) (lf 89620398407696) (lf 6567806593440074252326) (lf 42333143965709)) (node (lf 7315169293) (lf 9150341748868272947224) (lf 7315169293) (lf 7315169293)) (node (lf 64327672045589) (lf 860280996711710732) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 909801896486043656) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295474325) (lf 1080971123422527516) (lf 107756703383600) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 9298113862040845713436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767885) (lf 1062954526426628132) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105591) (lf 747674510937079820) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 105564055797824) (lf 990906273405468728) (lf 121506840682645)) (node (lf 565315) (lf 8043645202929371578414) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 6980100152) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 8707854071681992327180) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 90163711967268) (lf 2617319431)) (node (lf 26940786663461) (lf 95663954444304) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362766901390) (lf 1117010363385905238) (lf 114362766901390) (lf 114362766901390)) (node (lf 140753663541456) (lf 666607518621007880) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3154239495) (lf 117658683621392) (lf 936839987327336486) (lf 3154239495)) (node (lf 1071961176664227982) (lf 864774696439644184) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 990868890009985036) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615707) (lf 8707754990291166740488) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 981877088682983464) (lf 1098986069003108400) (lf 14429905047)) (node (lf 35737953443865) (lf 819747496258879528) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766813) (lf 105014769418282) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 909804095509233676) (lf 8658034785) (lf 8658034785))) (node (node (lf 516119) (lf 138551552344140) (lf 9002902928456405270596) (lf 516119)) (node (lf 125358554259650) (lf 9150666020136072118318) (lf 125358554259650) (lf 125358554259650)) (node (lf 15503777959) (lf 909835989198389318) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 765693303735009300) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1140924421) (lf 3441009) (lf 1062939679261130788) (lf 1140924421)) (node (lf 31339370061833) (lf 1080969471201902608) (lf 31339370061833) (lf 31339370061833)) (node (lf 1966289) (lf 129755190755423) (lf 1966289) (lf 1966289)) (node (lf 16309182643) (lf 6272640657369000624136) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 878301993096364056) (lf 936842186350526506) (lf 1812111379)) (node (lf 7583834161) (lf 981868288093667352) (lf 7583834161) (lf 7583834161)) (node (lf 16644751572) (lf 909832138022010900) (lf 16644751572) (lf 16644751572)) (node (lf 68727329366109) (lf 9003074032256896827400) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378259) (lf 1080971124630487086) (lf 1062964968028782640) (lf 1946378259)) (node (lf 138001260109995) (lf 8855301938875533361192) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 108858027065392) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 990868890009927692) (lf 3227907) (lf 3227907))) (node (node (lf 2214830105) (lf 1135026963804553306) (lf 9003002007648207601732) (lf 2214830105)) (node (lf 5436399625) (lf 954863183003811894) (lf 5436399625) (lf 5436399625)) (node (lf 15906726091) (lf 111057654505546) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 936830091722686484) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 1098959680723943444) (lf 90117)) (node (lf 4362346521) (lf 136352529055840) (lf 8117477228414757322822) (lf 4362346521)) (node (lf 7047094281) (lf 9150666024534118629430) (lf 7047094281) (lf 7047094281)) (node (lf 9224444023324234301610) (lf 990906273606893648) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92919001325703) (lf 3178869) (lf 8707745998485074772004) (lf 92919001325703)) (node (lf 89464347826477860678565896) (lf 6443073552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 102157552558725185994768402) (lf 860277697908342792) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 8117315064743311228936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422773267) (lf 107212584878104) (lf 7231925411090868355114) (lf 3422773267)) (node (lf 62126769446929) (lf 6862945485923151052828) (lf 62126769446929) (lf 62126769446929)) (node (lf 16644735128) (lf 990896931314827284) (lf 16644735128) (lf 16644735128)) (node (lf 14020088513050675347548) (lf 7305577262904345001996) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3959644171) (lf 864791194952532022) (lf 129749620686896) (lf 3959644171)) (node (lf 1532061) (lf 92365419806760) (lf 1532061) (lf 1532061)) (node (lf 106994141370981130044981282) (lf 115455096930352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 7453367388276404027404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3457353) (lf 8117504222524730900500) (lf 1335435)) (node (lf 1400995) (lf 1116976278524854288) (lf 990902975675990090) (lf 1400995)) (node (lf 44535388921869) (lf 981890278326222912) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 134148204068959) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3506557) (lf 8117513238520078680100) (lf 13624254603)) (node (lf 1053944578863022218) (lf 6715317487938654404632) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206032956583854226) (lf 74773770788872) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443547861) (lf 891787497708060680) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981046451145187332) (lf 837759151358033948) (lf 936842187961401386) (lf 10182981046451145187332)) (node (lf 16443138197) (lf 9150404801462079504412) (lf 16443138197) (lf 16443138197)) (node (lf 1126020317460381850) (lf 891802892548751396) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513900345131228) (lf 7748371178268217606156) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10477894764999764770828) (lf 981891933633462330) (lf 107759119401016) (lf 10477894764999764770828)) (node (lf 1564847) (lf 6863008546213539004462) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 97863514972210) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 9002920912068589207564) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 8707610890496253411364) (lf 10000343173)) (node (lf 127005338443943) (lf 981877083783626768) (lf 8707854110164899299410) (lf 127005338443943)) (node (lf 59929625468941) (lf 136347495694412) (lf 59929625468941) (lf 59929625468941)) (node (lf 111225898279995991999184976) (lf 8707493781512778776584) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 85771370446980) (lf 107213658325008) (lf 8707628905994274553894) (lf 85771370446980)) (node (lf 26941189349415) (lf 8855220865286147522584) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416787) (lf 105012756152332) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 1062924286098341896) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838675991) (lf 878297596123529256) (lf 120952453529648) (lf 5838675991)) (node (lf 855784546461073558) (lf 1134992876326617116) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057693) (lf 765703202493775910) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 765688906225369100) (lf 2056383) (lf 2056383))) (node (node (lf 121506572181645) (lf 1135014321366990912) (lf 1062964968028782648) (lf 121506572181645)) (node (lf 1630403) (lf 954858784151928878) (lf 1630403) (lf 1630403)) (node (lf 1099008066820014244) (lf 936856481008582724) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522847) (lf 738671705970737172) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3260771) (lf 945846087204601892) (lf 11208302727)) (node (lf 26940786663433) (lf 954863182198259728) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510223437) (lf 9298276025712291807322) (lf 6510223437) (lf 6510223437)) (node (lf 7852679219) (lf 738665108900970504) (lf 7852679219) (lf 7852679219))) (node (node (lf 1433743) (lf 13087014928) (lf 8707745999584586399782) (lf 1433743)) (node (lf 7583703087) (lf 9298023787849274884120) (lf 7583703087) (lf 7583703087)) (node (lf 14430134471) (lf 1098983321835044876) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 8117504215927661133832) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598996) (lf 1080971124227833896) (lf 936859778536783920) (lf 10330428900450345598996)) (node (lf 11511308765289750265880) (lf 9297978760649094119464) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138553297944732) (lf 936842187357421610) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050873) (lf 1098955282677366796) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319063) (lf 1117009268907638868) (lf 8707773037675025088580) (lf 1319063)) (node (lf 1630279) (lf 837769592691966006) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 990900776048754758) (lf 8121032805) (lf 8121032805)) (node (lf 3195187) (lf 882786895388868628) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 8117450179329202356244) (lf 155659)) (node (lf 6510092321) (lf 1135039060579942512) (lf 945864780378947654) (lf 6510092321)) (node (lf 12175328519691929477186) (lf 954868679756578880) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 8389533805) (lf 115461539561554) (lf 8389533805) (lf 8389533805))) (node (node (lf 92368171745412) (lf 3252619) (lf 8707755005684329529380) (lf 92368171745412)) (node (lf 92919873962120) (lf 1080980466318344208) (lf 92919873962120) (lf 92919873962120)) (node (lf 120410953392339) (lf 74773166424072) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724918087124272316500) (lf 765686706665242632) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161191059) (lf 963877532842246168) (lf 891806189405798442) (lf 14161191059)) (node (lf 11289920813158002606098) (lf 7895963154052764991516) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357895706) (lf 1062930883168428052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599029) (lf 8117234002149041668108) (lf 16980599029) (lf 16980599029))) (node (node (lf 10537361547) (lf 981891933365026870) (lf 8117450195821876772914) (lf 10537361547)) (node (lf 2072769) (lf 954855486422417448) (lf 2072769) (lf 2072769)) (node (lf 1876163) (lf 6980100144) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 8707745985290935238668) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3293515) (lf 8707809040083765051412) (lf 1089541)) (node (lf 11342749829) (lf 864776894657298448) (lf 9003074068540780544074) (lf 11342749829)) (node (lf 59929625469003) (lf 9150666030031676768320) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194343) (lf 6051162634893771505672) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 3408255) (lf 990882084955062308) (lf 13624369291)) (node (lf 7315267627) (lf 9150287705672744402968) (lf 7315267627) (lf 7315267627)) (node (lf 64327672045651) (lf 1098953083654496264) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 74773770403848) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670547) (lf 89620667269148) (lf 1062942977796407338) (lf 117108525670547)) (node (lf 16443023509) (lf 954848888547278876) (lf 16443023509) (lf 16443023509)) (node (lf 68725987057755) (lf 936838888822538276) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 9002749775282748817420) (lf 1007735) (lf 1007735))) (node (node (lf 10478164980977407000588) (lf 1116999922454822970) (lf 990900775847247928) (lf 10478164980977407000588)) (node (lf 11806208975238511067168) (lf 8855256906177794457646) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852630117) (lf 107758515421240) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 8707800028486463782924) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3244381) (lf 7305676355290286866468) (lf 11074117765)) (node (lf 127005875364007) (lf 1134999473395925008) (lf 1062970465587101788) (lf 127005875364007)) (node (lf 16040730823) (lf 981901273442500692) (lf 16040730823) (lf 16040730823)) (node (lf 111225898279994892218925104) (lf 6272559592575707807752) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 85771370446980) (lf 107214597963792) (lf 936839987327270950) (lf 85771370446980)) (node (lf 91277957943850287122137102) (lf 819738700165857304) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 117112149942421) (lf 891789698409218060) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515496) (lf 7748515291257270468616) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893319) (lf 878304193193394216) (lf 891820483057057840) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 7822203205952626606120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718491165) (lf 105014501376038) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153058960071049406) (lf 765688909446594572) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 270363) (lf 119859854393420) (lf 129749620686904) (lf 270363)) (node (lf 5704884293) (lf 954858784957300782) (lf 5704884293) (lf 5704884293)) (node (lf 7047274567) (lf 990899676537126980) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 7674584206371291693076) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 1098968476816900132) (lf 11208417415)) (node (lf 57727112241161) (lf 1135007169977434128) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395921) (lf 105014367084580) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846332147) (lf 7453223270889304653832) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907356971112272592904) (lf 138549404860432) (lf 990883184466690086) (lf 82209907356971112272592904)) (node (lf 35737416622097) (lf 1116976278525280280) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430036119) (lf 105013292957716) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 945830695518486536) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893321) (lf 878301994572759086) (lf 1098989367538040880) (lf 10268893321)) (node (lf 11585104751532957909018) (lf 8855274917277769089064) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778331) (lf 93465468461098) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 801717706465624076) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 1080981571400237142) (lf 936856481612562500) (lf 1269903)) (node (lf 15503909063) (lf 864791190456238134) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 1062958370959122502) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 945837291111579668) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 7453376399873705295892) (lf 1204357)) (node (lf 105563922071704) (lf 783709901133381648) (lf 9003002008747719229510) (lf 105563922071704)) (node (lf 12175328519691862294538) (lf 1116998268757835840) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091627) (lf 120959097700444) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739467) (lf 3506553) (lf 909817291662245924) (lf 1006739467)) (node (lf 3959808043) (lf 119853210615824) (lf 3959808043) (lf 3959808043)) (node (lf 120410819158163) (lf 891817738707189768) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114419) (lf 7305676339897124077576) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161436819) (lf 1116999920173121560) (lf 7674728333653995716650) (lf 14161436819)) (node (lf 16308953267) (lf 9150341751067296202780) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139083) (lf 860280998322323492) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 6125057699778824273932) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111123) (lf 1135007172595253302) (lf 8707809056576439468082) (lf 14698111123)) (node (lf 1564735) (lf 981877084186689576) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 134148203995184) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 891789699013197836) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 9003001981259928535060) (lf 4630585349)) (node (lf 30239724216359) (lf 1080949679992307728) (lf 9002956978249003581520) (lf 30239724216359)) (node (lf 59928820162629) (lf 116554675683404) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 6567671468958578475016) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143932939) (lf 107213658325027) (lf 1098968476817358884) (lf 42333143932939)) (node (lf 3288637453) (lf 7822176175558769311768) (lf 3288637453) (lf 3288637453)) (node (lf 64327135158293) (lf 738667311078342668) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 9002812823478508863496) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876933) (lf 981891931620196380) (lf 936846584397054000) (lf 10268876933)) (node (lf 31339772796951) (lf 1116978477548535836) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605901) (lf 990882084351082532) (lf 68725718605901) (lf 68725718605901)) (node (lf 974943) (lf 7231871351402665394188) (lf 974943) (lf 974943))) (node (node (lf 121506572230797) (lf 107215269232704) (lf 111057654333496) (lf 121506572230797)) (node (lf 17248559265) (lf 8855274920576303972398) (lf 17248559265) (lf 17248559265)) (node (lf 7852564517) (lf 120959097602104) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 8707809035685718540300) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 8707628904894762926116) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 95662612267024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040681615) (lf 1135023662652194900) (lf 16040681615) (lf 16040681615)) (node (lf 140753663541484) (lf 7305577260705321746440) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973575) (lf 107215269134352) (lf 8707664934791293583398) (lf 1140973575)) (node (lf 855780147877691534) (lf 9150404799263056248856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416773) (lf 936825694683004940) (lf 16443416773) (lf 16443416773)) (node (lf 17249018101) (lf 9002893888271801679880) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642899) (lf 107213658619944) (lf 990899676335603760) (lf 14429642899)) (node (lf 31339772715033) (lf 9297942731852075089960) (lf 31339772715033) (lf 31339772715033)) (node (lf 105181121517887267174711324) (lf 105014769352746) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8658067553) (lf 76969572433932) (lf 8658067553) (lf 8658067553))) (node (node (lf 221199) (lf 131954482479180) (lf 8117459212916736180292) (lf 221199)) (node (lf 46734412128261) (lf 963865984212058158) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911015) (lf 1062957271447494724) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 8707601874500905631764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271623) (lf 3260781) (lf 936838887815708708) (lf 13745036271623)) (node (lf 31338833158153) (lf 954868679756480528) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965201) (lf 115461539487826) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 738665112659066888) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849055752) (lf 878294296514854936) (lf 801734195516145706) (lf 82209907429036952849055752)) (node (lf 3288670225) (lf 9150539907251877609496) (lf 3288670225) (lf 3288670225)) (node (lf 14430150809) (lf 882810540257738772) (lf 14430150809) (lf 14430150809)) (node (lf 68727732084845) (lf 8707854069482969071624) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805780617) (lf 954870335063883822) (lf 1062963868517138480) (lf 10805780617)) (node (lf 16845856947) (lf 7822284270745919422504) (lf 16845856947) (lf 16845856947)) (node (lf 12987084341976450695200) (lf 12818251824) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 909804095509299212) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 119859854442586) (lf 9002956971651933814852) (lf 1564815)) (node (lf 7047012421) (lf 954863182198439990) (lf 7047012421) (lf 7047012421)) (node (lf 7181262891) (lf 990902981514461258) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 1098959680723877908) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 8707754996888236507156) (lf 1204359)) (node (lf 352291) (lf 83567984181264) (lf 936859780147445834) (lf 352291)) (node (lf 1053962173196812426) (lf 9150539929242110165056) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131957302051044) (lf 1098999268176199772) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5033517067) (lf 3375485) (lf 8117504231320823922724) (lf 5033517067)) (node (lf 129204361715851) (lf 1117024657037197328) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605092909203) (lf 945860934235734024) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980582645) (lf 9002776794681489833992) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182728842672787832836) (lf 783715955829489692) (lf 891806191687614506) (lf 10182728842672787832836)) (node (lf 1466517) (lf 7822203199355556839452) (lf 1466517) (lf 1466517)) (node (lf 1126020867820241098) (lf 105014366765092) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139104664527069) (lf 7231862344203410636812) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043618171440365453450) (lf 102265520750650) (lf 909834881834975288) (lf 8043618171440365453450)) (node (lf 516143) (lf 1134999473396383784) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 909832140035276850) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 7748542315054057996300) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 747687701318516772) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 837761893560287248) (lf 1062963868517335120) (lf 88859811084653856798556166)) (node (lf 59928820162573) (lf 117654187327564) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 7453115184498247565320) (lf 1974385) (lf 1974385))) (node (node (lf 5167521805) (lf 107212584452112) (lf 765703199876530214) (lf 5167521805)) (node (lf 1351106279309082636) (lf 9297915701458217795608) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 64327135043605) (lf 765688908842614796) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 936823494652919816) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822122132367603810436) (lf 1116999920441557020) (lf 108856349229104) (lf 7822122132367603810436)) (node (lf 93696104730989123407757334) (lf 963856088607408156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057749) (lf 1062939679261450276) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105583) (lf 8707610877302113878028) (lf 2105583) (lf 2105583))) (node (node (lf 10805813389) (lf 107215269396544) (lf 114356189265976) (lf 10805813389)) (node (lf 581699) (lf 864786792409727022) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 129755190755384) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 9003001976861882023948) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 882795691481890852) (lf 4764803079)) (node (lf 31338833174565) (lf 1080959575597105168) (lf 31338833174565) (lf 31338833174565)) (node (lf 130855844003982) (lf 1135024762163822678) (lf 130855844003982) (lf 130855844003982)) (node (lf 140753663525072) (lf 8707529810309797806088) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 11745222795) (lf 117660831105040) (lf 91266444886054) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 7822284261949826400280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 990896930777956364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615675) (lf 8117477194329896861704) (lf 8389615675) (lf 8389615675))) (node (node (lf 7896026202252887867526) (lf 981891932425502760) (lf 936857579513495600) (lf 7896026202252887867526)) (node (lf 66524816023593) (lf 7822239234749645635624) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053717661) (lf 93464864161834) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034753) (lf 936825693676109836) (lf 8658034753) (lf 8658034753))) (node (node (lf 778263) (lf 981901280086278228) (lf 7674755369545411149892) (lf 778263)) (node (lf 116561454579844) (lf 9298239972726016966702) (lf 116561454579844) (lf 116561454579844)) (node (lf 1108016365720617126) (lf 909835982755938374) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457325) (lf 765693304271880212) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 7305793448880598712356) (lf 22541666230281)) (node (lf 57728186064937) (lf 1116998268757737488) (lf 57728186064937) (lf 57728186064937)) (node (lf 1728595) (lf 860264503768612872) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 747672308155727880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 837759151089598488) (lf 93465468076074) (lf 3422724115)) (node (lf 7583703057) (lf 1116976278525444120) (lf 7583703057) (lf 7583703057)) (node (lf 14363033752) (lf 909808494965243924) (lf 14363033752) (lf 14363033752)) (node (lf 114852675792889672658419804) (lf 6051198665889813790732) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378251) (lf 1116999921649516590) (lf 1098993765584617520) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 9150449844055423057960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 111063492804656) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 76972793724940) (lf 3260675) (lf 3260675))) (node (node (lf 2214830097) (lf 1135026965952036954) (lf 1062957271447568452) (lf 2214830097)) (node (lf 7047012361) (lf 9150539923744552026166) (lf 7047012361) (lf 7047012361)) (node (lf 15906726059) (lf 1062960575552520266) (lf 15906726059) (lf 15906726059)) (node (lf 3440955) (lf 945837291111645204) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 7305793440084505690132) (lf 155653)) (node (lf 6509830169) (lf 138549404860512) (lf 9002920943954426413126) (lf 6509830169)) (node (lf 1477237857751449608) (lf 864793388137316410) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1941613) (lf 114356189388880) (lf 1941613) (lf 1941613))) (node (node (lf 92919001325701) (lf 3277173) (lf 9002893903664964468772) (lf 92919001325701)) (node (lf 92919941079177) (lf 131948912148496) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438002440724053245970) (lf 738665112055087112) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 747672311913824264) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570256915) (lf 954852741401444376) (lf 7305712387385840779306) (lf 5570256915)) (node (lf 1466419) (lf 7084306414808068325404) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 990873288258060308) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824900700) (lf 7453151215494289850380) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6107127819) (lf 878307492667850806) (lf 134148204068912) (lf 6107127819)) (node (lf 2072763) (lf 1080956277062467624) (lf 2072763) (lf 2072763)) (node (lf 1892581) (lf 120959097602096) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 7674728317161321299980) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3162443) (lf 936830093333495828) (lf 1597579)) (node (lf 1466531) (lf 1134990677302771728) (lf 8707854105766852788298) (lf 1466531)) (node (lf 51132458688581) (lf 1080969471202164800) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 1099008064269221996) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 3539325) (lf 945846088681275428) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 7084252369413516525592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 1062954524547579912) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513108) (lf 936823494652854280) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86321931657363) (lf 878304192388087836) (lf 9002947950159027896362) (lf 86321931657363)) (node (lf 1351829) (lf 837755297698627612) (lf 1351829) (lf 1351829)) (node (lf 1810525) (lf 909832139095752740) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 8117306059743079727116) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 102265520914490) (lf 1062957271447273528) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 7084369475098456277038) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1062954527366152242) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 7748569336651822268428) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 765702099828031524) (lf 11074084997)) (node (lf 100616656707719) (lf 92365419511824) (lf 9003002015344788996178) (lf 100616656707719)) (node (lf 100344827939109294114897932) (lf 138546787385420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225344864161882050265136) (lf 9002641686692668473352) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 85771370446980) (lf 95668450738192) (lf 801731996492890150) (lf 85771370446980)) (node (lf 61026049777679) (lf 9150368770466037219352) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916693) (lf 882810539720867852) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 3691175955) (lf 819747502097350696) (lf 6979780656) (lf 3691175955)) (node (lf 1107989974220161190) (lf 6715398561528040243240) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725718556749) (lf 105014500917286) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023663) (lf 7231889365801174908940) (lf 2023663) (lf 2023663))) (node (node (lf 14832345237) (lf 116553870311459) (lf 1098993765584617528) (lf 14832345237)) (node (lf 1663171) (lf 95663954690094) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 945863686705791044) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 7231862348601457147924) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 990882084149395492) (lf 13355786375)) (node (lf 57727649128487) (lf 100062001020944) (lf 57727649128487) (lf 57727649128487)) (node (lf 7583965261) (lf 1135043453861691488) (lf 7583965261) (lf 7583965261)) (node (lf 7986896979) (lf 738665109437841416) (lf 7986896979) (lf 7986896979))) (node (node (lf 44533509398541) (lf 131954482479120) (lf 8707755006783841157158) (lf 44533509398541)) (node (lf 35737416622121) (lf 954846689524023320) (lf 35737416622121) (lf 35737416622121)) (node (lf 16577650899) (lf 860277698713649172) (lf 16577650899) (lf 16577650899)) (node (lf 16980598971) (lf 936823496263729160) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345598984) (lf 1116999921246863400) (lf 990902974870536240) (lf 10330428900450345598984)) (node (lf 1531963) (lf 7084387486198430908456) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 945860936517435434) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050865) (lf 7231925394598193938444) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 1135023667417153620) (lf 9002920942854914785348) (lf 1319055)) (node (lf 6912925767) (lf 864791189114060854) (lf 6912925767) (lf 6912925767)) (node (lf 8121098345) (lf 108864469794886) (lf 8121098345) (lf 8121098345)) (node (lf 3309875) (lf 891794094777827348) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 882786897804951572) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 1135043458626453624) (lf 8707809067571555745862) (lf 10805813401)) (node (lf 12175256454401242972170) (lf 963875879145537600) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7584194637) (lf 115455701016658) (lf 7584194637) (lf 7584194637))) (node (node (lf 756688309476966532) (lf 3375481) (lf 9002902910864219226148) (lf 756688309476966532)) (node (lf 11342758024) (lf 1117009263874179088) (lf 11342758024) (lf 11342758024)) (node (lf 133605092925651) (lf 105012487716872) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936101522781798484) (lf 6567806576947399835656) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161207443) (lf 981891931351760920) (lf 93465468141610) (lf 14161207443)) (node (lf 11289920815357025861650) (lf 8043537106642709839900) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439179) (lf 1098983322371915796) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599021) (lf 666609717644263436) (lf 16980599021) (lf 16980599021))) (node (node (lf 12550643867) (lf 107214598307894) (lf 8707746006181656166450) (lf 12550643867)) (node (lf 16980123805) (lf 9150539916047970631720) (lf 16980123805) (lf 16980123805)) (node (lf 1876131) (lf 129755190755376) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 9002893890470824935436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3342667) (lf 9002956945263654748180) (lf 872488965)) (node (lf 15369314469) (lf 85767007469584) (lf 8117513262709334491216) (lf 15369314469)) (node (lf 51132458688525) (lf 9298239982621621616704) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974511) (lf 6124949611188743929864) (lf 1974511) (lf 1974511))) (node (node (lf 13624500363) (lf 3506559) (lf 8707854084876131860516) (lf 13624500363)) (node (lf 2885984269) (lf 6715371531134182948888) (lf 2885984269) (lf 2885984269)) (node (lf 51132995624981) (lf 860268902083624972) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1062924286098276360) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657349) (lf 107212853313564) (lf 1098971775352242218) (lf 86321931657349)) (node (lf 134152365310100) (lf 981870486714155036) (lf 134152365310100) (lf 134152365310100)) (node (lf 53332555816989) (lf 945860936114782244) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 6272640659568023879692) (lf 1007727) (lf 1007727))) (node (node (lf 10478164982626875768844) (lf 1135009371618508858) (lf 108858631045176) (lf 10478164982626875768844)) (node (lf 11806492703664705568800) (lf 9150404811357684154414) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693637) (lf 108864469516344) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 9002947933666353479692) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3277149) (lf 7674611236765148987428) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 819750793317302288) (lf 1098999263142936668) (lf 6715398561535624495238)) (node (lf 14027382927) (lf 9298140914424935563348) (lf 14027382927) (lf 14027382927)) (node (lf 132507192107217) (lf 666607514862911496) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10470137988) (lf 102265520603152) (lf 91266444820518) (lf 10470137988)) (node (lf 96218744414351) (lf 7822239225953552613400) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832804037) (lf 909832137485139980) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515448) (lf 8117450172732132589576) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282175639) (lf 864783491727163427) (lf 909834881834975280) (lf 12282175639)) (node (lf 35737953558569) (lf 783718700582027304) (lf 35737953558569) (lf 35737953558569)) (node (lf 105181121531399715726983244) (lf 91266445205542) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105473) (lf 8707628891700623392780) (lf 2105473) (lf 2105473))) (node (node (lf 270351) (lf 10939531340) (lf 1099008059235991608) (lf 270351)) (node (lf 6778626117) (lf 8855392014166615818286) (lf 6778626117) (lf 6778626117)) (node (lf 7047274535) (lf 107764958167108) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 7748371182666264117268) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 7674647265562168016932) (lf 13355901063)) (node (lf 31339370061861) (lf 864793387331960848) (lf 31339370061861) (lf 31339370061861)) (node (lf 62127843418129) (lf 105015306608690) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662547) (lf 7674584199774221926408) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429028706310520840) (lf 138551552344080) (lf 8707854085975643488294) (lf 82209907429028706310520840)) (node (lf 62126769446959) (lf 1134990677303197720) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116164807) (lf 81370236190740) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 8707809033486695284744) (lf 16846119099) (lf 16846119099))) (node (node (lf 88520954912905) (lf 878304193596047406) (lf 945870276460675120) (lf 88520954912905)) (node (lf 11585104751532957843482) (lf 9150422822457658785832) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778327) (lf 1098983323848310826) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 9002812825677532119052) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564827) (lf 1117010368419266646) (lf 8707800059272789360708) (lf 1564827)) (node (lf 14430036103) (lf 8855301946572114755638) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 1098987173548294214) (lf 7449976939) (lf 7449976939)) (node (lf 3506487) (lf 990873288056373268) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 7748524305053594992660) (lf 1335429)) (node (lf 1335331) (lf 819738698689216528) (lf 1062958370959196230) (lf 1335331)) (node (lf 15772377291) (lf 1135012667535753280) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091621) (lf 120953259155548) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885787659) (lf 3539321) (lf 8707773020082839044132) (lf 2885787659)) (node (lf 32438747488267) (lf 131948912312336) (lf 32438747488267) (lf 32438747488267)) (node (lf 133604958691475) (lf 891787499385962504) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662549) (lf 8117333079141820743688) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 1135014318682636312) (lf 882798992432857130) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 9297915703657241051164) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733373595) (lf 105014366699556) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 6272631652368769122316) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627467) (lf 1135014320695902262) (lf 9003001997752602951730) (lf 12550627467)) (node (lf 532543) (lf 9298140890235679752232) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 105015306289202) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 8707754992490189996044) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 1062930883168501780) (lf 1409392645)) (node (lf 56628540137479) (lf 1116978477548142608) (lf 990906274210873424) (lf 56628540137479)) (node (lf 44535388872717) (lf 1080980466318344268) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 630578718380752904) (lf 1958119) (lf 1958119))) (node (node (lf 1140957189) (lf 107214597963811) (lf 9003074047650059616292) (lf 1140957189)) (node (lf 7315267621) (lf 756688306724732952) (lf 7315267621) (lf 7315267621)) (node (lf 64327672045637) (lf 860278797688422412) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 882780298319167496) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295441557) (lf 89620667432988) (lf 97863514603568) (lf 14295441557)) (node (lf 31339772698647) (lf 1134992876326453276) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398229021) (lf 105014367158308) (lf 51133398229021) (lf 51133398229021)) (node (lf 115457138689183988937637950) (lf 7305658327697637818380) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832345243) (lf 954870336271843392) (lf 1062960569982206008) (lf 14832345243)) (node (lf 140750441922720) (lf 864786791067549742) (lf 140750441922720) (lf 140750441922720)) (node (lf 6778560549) (lf 120952655151160) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 9002956940865608237068) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3408225) (lf 9002776810074652622884) (lf 1105927)) (node (lf 8486322024707295297670) (lf 954858784151683088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040648847) (lf 981902372954128470) (lf 16040648847) (lf 16040648847)) (node (lf 132507124990160) (lf 7674512142180183867400) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3154255887) (lf 13086851088) (lf 882796790993584166) (lf 3154255887)) (node (lf 1071961176664260774) (lf 9297978751853001097240) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295802005) (lf 945860934504169484) (lf 14295802005) (lf 14295802005)) (node (lf 140754200477940) (lf 7674737322161552801800) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12282159239) (lf 954870334661230632) (lf 107759119401008) (lf 12282159239)) (node (lf 66524279136297) (lf 6863008542915004121128) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766869) (lf 860285396771553322) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067521) (lf 882782497342357516) (lf 8658067521) (lf 8658067521))) (node (node (lf 778267) (lf 136352529055820) (lf 891820485338775620) (lf 778267)) (node (lf 97926681115943859833552900) (lf 1080959575597514798) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 1098986074036666436) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 9002749779680795328532) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1140924423) (lf 3285391) (lf 990882084149461028) (lf 1140924423)) (node (lf 57728185999397) (lf 963875879145439248) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192721) (lf 120959097626716) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315731) (lf 8707601867903835865096) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 878297595049787416) (lf 93462246850602) (lf 1204243)) (node (lf 7583703081) (lf 9298113859841822457880) (lf 7583703081) (lf 7583703081)) (node (lf 16711868569) (lf 882786897200971796) (lf 16711868569) (lf 16711868569)) (node (lf 70926889558125) (lf 9003001974662858768392) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 720660063086346376) (lf 981891932828155950) (lf 1098992666072973360) (lf 720660063086346376)) (node (lf 12550758555) (lf 8043645199630836695080) (lf 12550758555) (lf 12550758555)) (node (lf 106390194929471084095471648) (lf 107764957872176) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195139) (lf 936825693676175372) (lf 3195139) (lf 3195139))) (node (node (lf 855771900466610318) (lf 1080983770423492698) (lf 990899677141106756) (lf 855771900466610318)) (node (lf 4765294601) (lf 100062001201206) (lf 4765294601) (lf 4765294601)) (node (lf 16040960235) (lf 990902975072010314) (lf 16040960235) (lf 16040960235)) (node (lf 3326265) (lf 882786895388934164) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 9002902902068126203924) (lf 1335431)) (node (lf 417827) (lf 954846689523597328) (lf 8707800062571324244042) (lf 417827)) (node (lf 44535388921925) (lf 9298113881832055013440) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554573168874) (lf 129755190755432) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9597722763) (lf 3391869) (lf 936838889426518052) (lf 9597722763)) (node (lf 837765199679471754) (lf 1135039055815114768) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056162730178) (lf 945830694914506760) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114405) (lf 801715503818473480) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981046451145187346) (lf 878297595318222876) (lf 8707755008982864412714) (lf 10182981046451145187346)) (node (lf 2007219) (lf 8855220867485170778140) (lf 2007219) (lf 2007219)) (node (lf 990912328639266970) (lf 882810541331480612) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16980549869) (lf 7305649320498383061004) (lf 16980549869) (lf 16980549869))) (node (node (lf 1286173) (lf 107214866579514) (lf 936856480001851448) (lf 1286173)) (node (lf 1581247) (lf 9150666016837537234984) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 936846585403932722) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 8117477196528920117260) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 747687701855387684) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 864783491727163408) (lf 1098992666073170000) (lf 88859811120682653817520134)) (node (lf 59929625468997) (lf 119853210615884) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722695761) (lf 7674476113383164837896) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946263557) (lf 89620666875920) (lf 7231889380094826070054) (lf 1946263557)) (node (lf 1351139265060618252) (lf 6715398552731947221016) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 12544308438262509879364) (lf 105012756086796) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781975) (lf 945830694041878536) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 111055640920112) (lf 1237015)) (node (lf 100617327796375) (lf 981870487116922908) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 1098983323445657636) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105535) (lf 9002758782482003574796) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682637) (lf 1080971125838446656) (lf 1098992666072973368) (lf 121506840682637)) (node (lf 614467) (lf 8855301942174068244526) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 891820491177246788) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 1062926485121990668) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 891802890870849572) (lf 4765048839)) (node (lf 22542605918217) (lf 1116988373152940048) (lf 22542605918217) (lf 22542605918217)) (node (lf 130855843971214) (lf 1080983764853325914) (lf 130855843971214) (lf 130855843971214)) (node (lf 1990771) (lf 9002677715489687502856) (lf 1990771) (lf 1990771))) (node (node (lf 1171595) (lf 119857706909712) (lf 1062940778772758566) (lf 1171595)) (node (lf 3288719401) (lf 864774697781821464) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 990868890211549196) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 909801898499457032) (lf 8255135803) (lf 8255135803))) (node (node (lf 1253401) (lf 92369916264488) (lf 990900775847247920) (lf 1253401)) (node (lf 66524816023577) (lf 7896026211044618059816) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944788) (lf 882810541734133802) (lf 138553297944788) (lf 138553297944788)) (node (lf 8657969249) (lf 990868890009862156) (lf 8657969249) (lf 8657969249))) (node (node (lf 778255) (lf 116559172075604) (lf 7748542345840383574084) (lf 778255)) (node (lf 125357547602052) (lf 9298276001523035996206) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121032807) (lf 945864786217418822) (lf 8121032807) (lf 8121032807)) (node (lf 3359023) (lf 765693307493105684) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1677860873) (lf 3482023) (lf 7453367401470543560740) (lf 1677860873)) (node (lf 57727649128457) (lf 1135012667535654928) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033618231379) (lf 630578720997998600) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 6567788562548890320904) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 878304192119652376) (lf 1062942977795948586) (lf 5570207763)) (node (lf 35737416572945) (lf 9150666008041444212760) (lf 35737416572945) (lf 35737416572945)) (node (lf 136353804877976) (lf 936830092729516052) (lf 136353804877976) (lf 136353804877976)) (node (lf 14020102025499227619436) (lf 666609713886167052) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959660571) (lf 1135014320159031342) (lf 120953259130928) (lf 3959660571)) (node (lf 1581243) (lf 9298023796645367906344) (lf 1581243) (lf 1581243)) (node (lf 876647) (lf 111057050353712) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 1062926485121597452) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 131952334995552) (lf 1098986069003403332) (lf 4362346525)) (node (lf 7047094341) (lf 963870382258569270) (lf 7047094341) (lf 7047094341)) (node (lf 16040943787) (lf 1062960569982378058) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 990873288056438804) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 7453367392674450538516) (lf 286725)) (node (lf 4362346513) (lf 138551552344160) (lf 936857581124190278) (lf 4362346513)) (node (lf 1477237857751433224) (lf 7896071256936496496698) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 8389501035) (lf 1062963868517261392) (lf 8389501035) (lf 8389501035))) (node (node (lf 756688309476966532) (lf 3309941) (lf 7748524313849688014884) (lf 756688309476966532)) (node (lf 92919873962120) (lf 136347495530512) (lf 92919873962120) (lf 92919873962120)) (node (lf 102158438020455122562727954) (lf 860280996443275272) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250681444) (lf 8707610875103090622472) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570453523) (lf 954870333587488792) (lf 801734199140040746) (lf 5570453523)) (node (lf 32439284424723) (lf 756690504405811228) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398278219) (lf 81370840555540) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 7674512144379207122956) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107389979) (lf 107214598144054) (lf 1099008059235991600) (lf 6107389979)) (node (lf 16980074653) (lf 1116985074618302504) (lf 16980074653) (lf 16980074653)) (node (lf 1925349) (lf 120952655151152) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 8117450174931155845132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3244363) (lf 8707800032884510294036) (lf 1597587)) (node (lf 1351717) (lf 756690501989793808) (lf 9003002010946742485066) (lf 1351717)) (node (lf 59928551710789) (lf 1116998268757999680) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960495) (lf 1099008059235991647) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624270987) (lf 3359103) (lf 8707809048879858073636) (lf 13624270987)) (node (lf 3288686629) (lf 702645109854011416) (lf 3288686629) (lf 3288686629)) (node (lf 1744981) (lf 1062924286098661384) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 945830694041813000) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 864780749122306076) (lf 8707854088174666743850) (lf 10268876947)) (node (lf 2007205) (lf 864776895462899740) (lf 2007205) (lf 2007205)) (node (lf 53332555817045) (lf 909817291058266148) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056879) (lf 738667311682322444) (lf 1056879) (lf 1056879))) (node (node (lf 10478164982626875818004) (lf 107214866743354) (lf 1098986069003108408) (lf 10478164982626875818004)) (node (lf 35737953509409) (lf 7822239238048180518958) (lf 35737953509409) (lf 35737953509409)) (node (lf 7047258181) (lf 1098983324385181746) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 8117504218126684389388) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 765702100364902436) (lf 13221568645)) (node (lf 127005875314855) (lf 1080956277062172688) (lf 1062964968028962898) (lf 127005875314855)) (node (lf 14027415751) (lf 1135043453861691468) (lf 14027415751) (lf 14027415751)) (node (lf 111225898279995991998988336) (lf 6051198663690790535176) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9463480452) (lf 107214061027344) (lf 91263223595046) (lf 9463480452)) (node (lf 91276186993368266130636814) (lf 6863008534118911098904) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510330785989) (lf 882782499154460684) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 7453367386077380771848) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 878301994170105896) (lf 129749620293680) (lf 5838921751)) (node (lf 1107989974220161174) (lf 7084333443002902364200) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51132995575837) (lf 105014500982822) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023615) (lf 7305676342096147333132) (lf 2023615) (lf 2023615))) (node (node (lf 14832345229) (lf 116561319460940) (lf 120953259130936) (lf 14832345229)) (node (lf 1728707) (lf 1080959575597350958) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 945863680263340100) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 7305649324896429572116) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 90166933192740) (lf 11208351879)) (node (lf 31338833174537) (lf 1080963973643681808) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436448785) (lf 105012756471820) (lf 5436448785) (lf 5436448785)) (node (lf 7718199347) (lf 7231862342004387381256) (lf 7718199347) (lf 7718199347))) (node (node (lf 44533509398537) (lf 136350381572112) (lf 936839988938145830) (lf 44533509398537)) (node (lf 26941189333009) (lf 981868287690899480) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430134423) (lf 738671709124853780) (lf 14430134423) (lf 14430134423)) (node (lf 16846315739) (lf 9002947931467330224136) (lf 16846315739) (lf 16846315739))) (node (node (lf 84122774184073) (lf 1134999476013858856) (lf 111057654333488) (lf 84122774184073)) (node (lf 11584834533905444192282) (lf 837761894768394280) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 138553297895580) (lf 990896932791222314) (lf 138553297895580) (lf 138553297895580)) (node (lf 17249050817) (lf 7305712370893166362636) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 981902379597906006) (lf 7748569367438147846212) (lf 1564833)) (node (lf 5839052807) (lf 7822284278442500816950) (lf 5839052807) (lf 5839052807)) (node (lf 8121032745) (lf 108858631249990) (lf 8121032745) (lf 8121032745)) (node (lf 3326259) (lf 909808493555744788) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8707745989688981749780) (lf 1106053)) (node (lf 12953329821) (lf 702645106632753168) (lf 990900776652734534) (lf 12953329821)) (node (lf 12175328511995280900106) (lf 105559559340096) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8389501005) (lf 1062964968028889170) (lf 8389501005) (lf 8389501005))) (node (node (lf 92369178402950) (lf 3424633) (lf 7748542328248197529636) (lf 92369178402950)) (node (lf 11342741640) (lf 117654187327504) (lf 11342741640) (lf 11342741640)) (node (lf 118211795902611) (lf 882810539452432392) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250566740) (lf 765686707202113544) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013756563) (lf 107212585041944) (lf 1062942977796014122) (lf 12013756563)) (node (lf 12550856883) (lf 756690505747988508) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139091) (lf 860278799299035172) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599005) (lf 8707529812508821061644) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698127515) (lf 1080971125167358006) (lf 8707755013380910923826) (lf 14698127515)) (node (lf 2072733) (lf 9298113868637915480104) (lf 2072733) (lf 2072733)) (node (lf 1925351) (lf 129749620613168) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 7674737324360576057356) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 990873288862040084) (lf 1409359877)) (node (lf 1026913085091496068) (lf 954848888546885648) (lf 945870277937086544) (lf 1026913085091496068)) (node (lf 59928551710733) (lf 9298276011418640646208) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194287) (lf 6272523563778688778248) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 10939293712) (lf 9003001990056021557284) (lf 7453250302387237781643)) (node (lf 7315218469) (lf 7084306412609045069848) (lf 7315218469) (lf 7315218469)) (node (lf 64327135158341) (lf 666609717040283660) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 1098953083654111240) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537345173) (lf 954870333855924252) (lf 97860293378096) (lf 10537345173)) (node (lf 1499191) (lf 85768350040092) (lf 1499191) (lf 1499191)) (node (lf 51133398294605) (lf 945846088077295652) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007711) (lf 747674507178983436) (lf 1007711) (lf 1007711))) (node (node (lf 86322065875085) (lf 1135014320964337722) (lf 936859778536783928) (lf 86322065875085)) (node (lf 11806492703664705503264) (lf 9297978763947629002798) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315693605) (lf 111063492804664) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 8117513225325939146764) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3293533) (lf 7748398213060121411620) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 837765192095219728) (lf 9003074078436385194076) (lf 8486322024707362447522)) (node (lf 16040681671) (lf 1080980466318442580) (lf 16040681671) (lf 16040681671)) (node (lf 141303419347153) (lf 6567707497755597504520) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1171471) (lf 107214866432016) (lf 1062940778772693030) (lf 1171471)) (node (lf 131403384971431) (lf 819738701508034584) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482325) (lf 909804096918732812) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259417144) (lf 882780300735184904) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429659287) (lf 864783498371137576) (lf 936856480001851440) (lf 14429659287)) (node (lf 35737953558553) (lf 8855220874082240544808) (lf 35737953558553) (lf 35737953558553)) (node (lf 105180088500219139439820828) (lf 1062954526560845862) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658067577) (lf 9002776796880513089548) (lf 8658067577) (lf 8658067577))) (node (node (lf 778273) (lf 13087014988) (lf 7674737355146901635140) (lf 778273)) (node (lf 5167947781) (lf 9150539919346505515054) (lf 5167947781) (lf 5167947781)) (node (lf 6912794663) (lf 107759119622212) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 8117306064141126238228) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 891802890870915108) (lf 13356032135)) (node (lf 26940786647049) (lf 1080966172666970128) (lf 26940786647049) (lf 26940786647049)) (node (lf 7584096337) (lf 12818571320) (lf 7584096337) (lf 7584096337)) (node (lf 16443662515) (lf 7748371176069194350600) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907429036952849072140) (lf 878287699444989976) (lf 9003001991155533185062) (lf 82209907429036952849072140)) (node (lf 62125695688721) (lf 954846690329395224) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108003719927611542) (lf 860285395295158292) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298289549712696230074) (lf 9002956938666584981512) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805780629) (lf 878307492130979886) (lf 990906273405468720) (lf 10805780629)) (node (lf 12550824107) (lf 9297996775047603634216) (lf 12550824107) (lf 12550824107)) (node (lf 12987084341976450695248) (lf 105015306240048) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1157563659344281792) (lf 882782497342423052) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1237135) (lf 1135024766928781398) (lf 8117513256112264724548) (lf 1237135)) (node (lf 1035945575395639430) (lf 9150449851752004452406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 936859779543466058) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 81370840170516) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 8117459186528457113620) (lf 1597573)) (node (lf 303139) (lf 837753097467133968) (lf 9003074066341757288518) (lf 303139)) (node (lf 14698504331) (lf 954868680561950784) (lf 14698504331) (lf 14698504331)) (node (lf 1135039063399416036) (lf 1062970471157170268) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033271307) (lf 3187075) (lf 9002920925262728740900) (lf 5033271307)) (node (lf 102816082649227) (lf 136347495694352) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 909801897895477256) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 765686710423339016) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 756694358065217564) (lf 8707746001783609655338) (lf 1220629)) (node (lf 8929061901273685835922) (lf 6715398554930970476572) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 90166329212964) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050861) (lf 738667307924226060) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698111115) (lf 864793393975787578) (lf 1062947375842918450) (lf 14698111115)) (node (lf 516155) (lf 1080956277062631464) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 882810542271004722) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 9002902897670079692812) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 9003074038853966594068) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 783718697226534928) (lf 8707854109065387671632) (lf 88858040197222780681601030)) (node (lf 59929625501773) (lf 1117009263874179148) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911023) (lf 7231754255613330292744) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946296333) (lf 138549404860483) (lf 765703199339659302) (lf 1946296333)) (node (lf 7315267597) (lf 8855193843688383250456) (lf 7315267597) (lf 7315267597)) (node (lf 51132995510293) (lf 747674510333100044) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 891787497708126216) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670533) (lf 107212853477404) (lf 1062947375842476080) (lf 117108525670533)) (node (lf 30239992635415) (lf 954848889352650780) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 90166933577764) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 7748380185467472363532) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 981891934036115520) (lf 945870276460675128) (lf 88521223348365)) (node (lf 1597507) (lf 7822284274044454305838) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 12818645048) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 990868890815528972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 801730896981262372) (lf 1006706695)) (node (lf 1384489) (lf 981880382318559248) (lf 1384489) (lf 1384489)) (node (lf 130855844004038) (lf 1080981565830070358) (lf 130855844004038) (lf 130855844004038)) (node (lf 1153054011731837136) (lf 7748299118475156291592) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3154239499) (lf 116561319460880) (lf 891803990382542886) (lf 3154239499)) (node (lf 1071961176664260750) (lf 837753098675372056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416725) (lf 945832893937762316) (lf 16443416725) (lf 16443416725)) (node (lf 2056315) (lf 891787499989942280) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 963877533915988008) (lf 1062957271447273520) (lf 14429642887)) (node (lf 66524279136281) (lf 7084369471799921393704) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455517) (lf 801734198536060970) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034801) (lf 891789696731316236) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 138549404860492) (lf 8707755023276515573828) (lf 188431)) (node (lf 125908377182341) (lf 1116988373153349678) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 1098986069003329604) (lf 16577781927) (lf 16577781927)) (node (lf 3375405) (lf 747678905225494548) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1677795335) (lf 3375473) (lf 90166933258276) (lf 1677795335)) (node (lf 57727112224777) (lf 105559559241744) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716473473078755344) (lf 12818645087) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16846315699) (lf 9002749773083725561864) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 819744752580083736) (lf 882798990016774186) (lf 1543675923)) (node (lf 4362477585) (lf 963853889584152600) (lf 4362477585) (lf 4362477585)) (node (lf 16711852185) (lf 891794096455729172) (lf 16711852185) (lf 16711852185)) (node (lf 70926889558109) (lf 1062924286098735112) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1269787) (lf 107214061436974) (lf 990907372917112880) (lf 1269787)) (node (lf 16845856939) (lf 864783493874843688) (lf 16845856939) (lf 16845856939)) (node (lf 12987084341976450596896) (lf 107758515421232) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3219847) (lf 945832893065134092) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 1117012567442522202) (lf 8707854102468317904964) (lf 1318945)) (node (lf 7047094343) (lf 1116992771199696950) (lf 7047094343) (lf 7047094343)) (node (lf 16846266603) (lf 111063493050442) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 891794094777892884) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 8707773011286746021908) (lf 1597575)) (node (lf 1351843) (lf 83569326358544) (lf 8117513259410799607882) (lf 1351843)) (node (lf 51132727140427) (lf 963875879816708160) (lf 51132727140427) (lf 51132727140427)) (node (lf 138554371817700) (lf 129749620686943) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10403029131) (lf 3416479) (lf 8707800041680603316260) (lf 10403029131)) (node (lf 1053944579064422562) (lf 1135043453861691408) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8043744303020015894674) (lf 990866691188293640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114389) (lf 74770549178376) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182981044251920580612) (lf 819744752848519196) (lf 9002902914162754109482) (lf 10182981044251920580612)) (node (lf 12013838485) (lf 7084369465202851627036) (lf 12013838485) (lf 12013838485)) (node (lf 1126020867820241050) (lf 882795693293994020) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980549853) (lf 7453223273088327909388) (lf 16980549853) (lf 16980549853))) (node (node (lf 15944730714125) (lf 954870335869190202) (lf 945863679390810168) (lf 15944730714125)) (node (lf 1564859) (lf 9298239969427482083368) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 945860937054306354) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 909804097522712588) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 8117315080136474017828) (lf 4630814725)) (node (lf 100617059377319) (lf 92364077334544) (lf 9003074071839315427408) (lf 100617059377319)) (node (lf 51132458639373) (lf 1135026961187029068) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722695729) (lf 8117197971152999383048) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5167620109) (lf 107212852920336) (lf 7305676356389798494246) (lf 5167620109)) (node (lf 1351139264657915916) (lf 7084333434206809341976) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 14832804051) (lf 76972189679628) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 990866690986672136) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910035) (lf 1135014318951071772) (lf 114354578456624) (lf 1677910035)) (node (lf 135801968418983) (lf 9298140883638609985564) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057741) (lf 1098968476817285156) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056439) (lf 765688905688498188) (lf 2056439) (lf 2056439))) (node (node (lf 14832378013) (lf 1116999922857476160) (lf 990907372917112888) (lf 14832378013)) (node (lf 680003) (lf 9150449847353957941294) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 891820484734795844) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 1098955282677825548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 909817289648767012) (lf 9597689991)) (node (lf 57727112241189) (lf 1135002771930857488) (lf 57727112241189) (lf 57727112241189)) (node (lf 130855441318030) (lf 1117012562409160794) (lf 130855441318030) (lf 130855441318030)) (node (lf 8255348851) (lf 6125057697579801018376) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222791) (lf 119859854393360) (lf 7453367402570055188518) (lf 11745222791)) (node (lf 4362477615) (lf 8855301930079440338968) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672278) (lf 76972794044428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 8707773004689676255240) (lf 16980599027) (lf 16980599027))) (node (node (lf 13745439023113) (lf 92365419733032) (lf 108858631045168) (lf 13745439023113)) (node (lf 66524279021593) (lf 819747497601056808) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510666338460) (lf 882798991828877354) (lf 121510666338460) (lf 121510666338460)) (node (lf 8657969217) (lf 76972793659404) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 116561319559252) (lf 8117477227315245695044) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 7084387493895012302902) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500754985) (lf 945864779774967878) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506479) (lf 9002776801278559600660) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2751602697) (lf 3506545) (lf 7674728330355460833316) (lf 2751602697)) (node (lf 57728185999369) (lf 116553870311440) (lf 57728185999369) (lf 57728185999369)) (node (lf 63227757764691) (lf 860268901815189512) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867123) (lf 747672308692598792) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422740499) (lf 878307490654584856) (lf 1098971775351783466) (lf 3422740499)) (node (lf 62126769446953) (lf 6420223628153316507676) (lf 62126769446953) (lf 62126769446953)) (node (lf 136353804877976) (lf 945860935041040404) (lf 136353804877976) (lf 136353804877976)) (node (lf 14020102025499227619420) (lf 666609714423037964) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107144219) (lf 837769597188259894) (lf 1062970465587003440) (lf 6107144219)) (node (lf 12953542813) (lf 954855485617045544) (lf 12953542813) (lf 12953542813)) (node (lf 942183) (lf 114355585286192) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 1098955282677432332) (lf 3293443) (lf 3293443))) (node (node (lf 6509830173) (lf 131954482479200) (lf 9003074065242245660740) (lf 6509830173)) (node (lf 5436383241) (lf 981884780768084022) (lf 5436383241) (lf 5436383241)) (node (lf 16846250155) (lf 1098989372571549770) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 81370840236052) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p30829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160a3e0c8650b05077e3e081de8f7f1efc0ef47bd8f86077a3ddc7bd03bd1e0e3dd81de801b1e0c006477f8efe00323bdc77b00191de63bc800c8eeb1dd400647718ee200321b3c39706cd0dae1cb836a86db0e5c1b645098ad6142226fc56d09bd13862b684e0881b0ef42064411877a1042205c3bd0815121e1df8486a67b15a42b9456f8ad215ba2b8c5690ae10f861e083e0a63f082c98f5319850a4c621efc3c107bd4bf611092fca4af0f0492b4bef84462fba981c3c726054b3610492cca57b1d8495e52c1878a4b02950c3b925414a361d1928ca4eb013493d45598ab249d2940c05125010b561d182d485b70e8c16d429d84460a72150c22305410a7e111829ea6770f1492b43db87820f6a1ecc3c107b10d161d0834486930e841a4434b87420d2a24ec3c709390dee1cf837a84a70884129424f8442093a12ac22104a90a8e11182a2a4cb029493244a5878e129224fc3c7093d0936110824c87df0f0c1f7434387420d0a1a3c3a1068d0c5e1128316854b088c152441b878a106a251c3c7094549861e29260a67316ec96152f184464bc2951c3a12545136602884d8a66f0c2c9658120a66b058c999c8570f4f22443d347d591221f52420c85d10811fae44887eaa66318bc329532f9032221a996c7a1110d4cae2eb86d487c316e41f053298c2618542cf5283832e4a0a993c0df01b600a2992c0170b160332991c593003e0942990c3a10d6e05341a3531f8ad21d842b9531d85e60bd453c44a1878e128298dc53d26094c6610f804525fa16140665317896647ba98ac1ff10be069c3dcc80f0f714c1610593048aef15a42bb43df808e0f7a989c62b0c52167a988c3a1029a0d0a987c857111f2244447530d8ad207fc29e8572a6174c2c9868aaf06a22ab2986c35d06ae2d5a985c35f06aa0d6c5645309884e11047d152d98b824b62569d03323f212c492244a18cf2128255ccad315714c1e8ac8ff3096245ea250c11309414c162b487610ae64afc3c44bef878a18042cf4ae183c207a40ba4ad395a60d641a78b6095a72dec1a98bee95732b4c55c834d15c14c0e08584a2a603005c00f8086a5ff4bec97ec06304a54bee2eb85d30e950c2e10e830aa5f308340ba52f7878e042c25052bb8eca4aea97ac3c709414bce1a4814d02aa0232978c601015a0a8a16cc3a305b14bbe16a92eb8c6e18cc2cf52e9a5d24bac7c384271f714bae97492eb084a3e2a976c21f068e0952975c42b25d33e847ce843d1f054b9e21c84350846477a972c42d085247da971c03925c316b41ea481990a220623d0c8510f414b7e1af868aa5bb0ee421f81a125424adc96dc81b0f4720043d152d980a6033296bc58f0b221bba96ac5870b121bba8f6c5d923d94b4e312839b05de035416443af8ea60e5410583aea5a318943058646a59f1d541d652cd8ad21d7423a8574a5971f843cd52c9845e1d8c3a547e1912e1f8219cc39906714af61ca92bca587012c066526f82a600a40c481f48fbb22a43ee41a58ad215d40d2921d90aa1ec644f87b0845f1b8436f859e819b087c11740c9819200440664251844209428f6c22124dd0ed61ce876b07693eae7d591ed2586476a7d5d21d0852109c7d5521da43a11047cc52c7873a0ed2962c17f0a154b0e21784271f090ba631282e90c914a1e0719286a583028c20d52bf9016216e42e885aa57b082c1d852bb8c521d2a95cc39f0dda1d2a95bc4bb01f6048295ac35906a62f92959c5a904514ac60ce8564a55f085c3e28228a55b1d9439152ab8df212e434652a9818606bc0db81f4a54f0dd40fa52a58376030a951c6c102b20d1a412c825112e20420b6c01900220274044816782da059c0fa52a18b6200f425d83d4a53f12cc07e8120a53b07fc0ef85730f7622a4429529b877e198407e8486a533048494bc7c90f3f21d43cf529582861aac949c1650d9e4a463d5885d1125195e3168656a51f07940f182d90e8a0d22946c62f05b14a2e1cc81410d5a0cec367888d8fd222a444652838dc6147a32dc65b056a0acc721465b9c560adc73a40918142030a047c091001e023a32ac6550e76196a003c007000a4a0a944c7e1112e220a943c63908b50b5e1d182d6a50b18e422f52838cc60c2a435c14d02e9207644b88248ee71dcc40e44d98782136241bc42b22a51fd60a781f48f0b1e143fa477d8efa20da3bbc77710d54a061e084d507b50f761e085c107b949fe413888b10691f463e888990fc520ae44c87d089b316f426c83de85a70e8c16947818f0220aa93ec3c107bd1e563ca8f268f9f225c3e7527b87820f723cac5c11f11188642c815790fa1e520a9c15302ae00a230ec6210b0e187293cc15502a200a293bc14b029200a293ac6e324e7063c28f527181aa0bac078526f80de094a44dc7f71152226a3c4c395075d1e1e31284690eba15ac06a82090aea214c42c87890f0e210c3ca887b0a1603bc2178646a4db02dc074526ba4d23cfc15c90fca4d30ad415982a71e99499e78b906905624112932c221059a0a72931d0b520d60adc79552618316063c20d525fa4be46d4220919aa4bf10bc21491a4a4bb496c4de88d305de25ba92dd25b12f20bac472525b85da0c0c463525980ce01ac0fa5257809a0f82016d25524ae00b40188efaa4af495472380371c5149560178035007638aa929c20b0759) (ReplayFast.packedGroup 6 0x2a40c982a30b2e00a2a23c15909dd511636c937ca88708140b254418d561b32a1fc141286d477e974889f23be1104912543d822204340fa543b8db64dfa5b5cb6b173e4f0458854398916140259fc53f0a8214a459f4b398a7e150429c8b38a86f1d64999c205266506361cf818d03e950d639b8658a7b701f49ed54338c72038c22e5431855a3452a17c0a126cf17ec15047db88c219523ebc20b26cd0af614982bd0fae1f6c3ee880905921c9c3c4542d85e650ae05b8f16a85302e40fd846b284f4f0ca12c62101dd508e06f824905b11efe3df80eea8430824a0fd39b01e1507602080c28f6b07ec3da81a2a80718e4a01541b80fa0592a0cc5ff0545505e23c9172a82b1b64380541382ca1eac3f64b41a8262d042a58c42a827150c29f8b32a823010c044540f82a20d0aa06c1d306d5502e99e92ff0dfd4df63a9937ca8134c9c16c5407878e0f1428e54058c464ea2a01c0e305b150060eb80f0a7ff4a1c9789340a5a31d440fd860b016e4b429fec19303e94fee39b873b27f314849fbc1eb08b54fb696387390e764fb23dcc7b903514fd63db87fca70f05f436d938703514fce02c85cd25c14fc63dc86fea7df07ac29053ed847e4fae16c81ef06914d060719340a7d301c4118828ca7cf010c9718028a7cb4bfc99e53e3808e0f6a9f0c06d09d617541f7536184164d829efc83f10ad4f763c481a90f6e202a9e4c609279106260c4818b00514f6e0a081648f7f055c3df53d98eaa4eca9ebc75527114f567ae8f55084a3d629e9c42922ad4f4635c874a8ce719cc3a553cf8eee1f1a930d26108bd4f360328088a7974f2c21f842d22994f2e8a9842922c94f2606a862525a14f1e0ab88590ae14f1606a82eb01dd4f0e2a187530ae94f060be86db06d94efe2fd829ea77b16f493e4f4985663d229ddc20b0ec215da9dbc755276d4ee63b68658a76f1e2438093b590ea20129d9c20705ee02ec9c44823904621629d8c12d024a00a29d7c55709f14eb6149836ca75701f407853a9819e074c32553a7841201f4999c57726660592969c0b725a54e9602683daa7470b4c16c863305454e860d487b110aa15c29cfc7cd10354e7603e80f3273718842bb52d385f6035414980ef25a61f743c7539983de05d29a4c3ad269205929cbd27906914d962a19364a72b1bb4291536583fe11d417d80b7259a4d9442c81d302ae03ba9c9c6af028e13829c8c14d068d4e3e7908f49054e3d6a9c6c2eb01aa4e229c5c04901894e263c4936901dd0c563748191062a0dea9c3c7010f731ee44525385829a0d229c1c06304a14e06150837aa6ff1d4c29f860f26fb4c2c2ba537b8b720f629bcc18f0a414dde2ec83eea6eb1b64285536583fe4d92098c20d026207229a5c1d3055a0db29a3d34b0c8d211e36d8ab90c4a0a4c43b87dd0fee4d1c16447ad8f5a211a325c36d05220b5a322c64b0e4e19129b9c1fd26d54dc69b3936f90164db642d8576a6d71d7c3c453698f2e202a9b3c7610f114d969669363a43a06a29b0c7610f124d7e95f8574a6bb21ec324535b82fa06a29acd153086a3d729abc04126ab028c065535388663d529a8c1a9243a15d29a7c6e30a414d36392878891032034440534ba68a15da9a4c7ab10154d1e0e9836ca68b216c43f47998f3203c29a1c62f05ad4d0631c82d6a67f187c32947b581e6055c3da531d8efa205a284c6d90a114c2e38092ff90ea2152979c62101e14bbe405885b263d4b9610792c6a5c7017c03081f4a5c31dfc3e052dd84224b1a968c0ef0c8e1e663cc8880a59f18b422e52c58c5a196295dc54326794ade2578fe2a567391c2598e76a55738c475682b11d154aa67af9183056243ea952c62f05a91ffe3ff885ea53b1bfc2d58700a51f0124954528b8ad24a723c3c5290f0d49c61d092f2a4db0e8c977525384424bfa0d2c1ff034905b604f816c8ae71d642b94ab98ea24b42456c5ab255522ae1ab928a915307ec93648a785e24c7244fc42f25c9227622092e28dc31b8495d4899a6162ae244bc395259d22461dc92e0911700f496e48858ad64b1243ec1e7251d217610b92b290a301049524845807a4ada184c21d06110ec61ca83b085930e6c1644413877a104a407c20724e115d62b4857486770e6419d423d843208f211cc219047108ee10c823a846f086411b42cb87360b2a163c39b058d103e1de840e86d30e5c1b44229842e08a2186c21d061912161ca9252875b0e541d643ab872a0eaa1eac3b907a90fa61df848487770eec1f44481877e1202244c3bf0911120e1df84828a1715ac28547bd901e1ef2406c80f10191ffe40787fe8fdf203c3f747ad901e1eb23ccc80f0f31077e42e81de8f6f21743db480190ba21123cbc85d0f2d1eae42e87aa801b200400647cd90021f323c6c8010f191f9e40087e68eff21443bf484f90a2213a418c851106120e6428883890f721f443d482390fa208a3edc87d0fb520f6448883c907f224441f48219122208243ac89f113920be44f882e8ff3227c3fc47d9913e1f62431c8a910c51e0e4548782908722a442147f791521fda3f4c8a90fd1219e43a8884909b21d442647f390ea1fca425c88b1095209e44588268fe322643f84861912e21823b8c8970ee120ce44b88328e6b22ac39a4865915a1cd2431c8a70e69160e431858290c321842c147c390ce)) (q (ReplayFast.packedGroup 6 0x2fa412f885d0f961e842f8949d29560e7c1d08d651ada03f4258866f02420c5c0ce8dec8be300fc5f4825f10ba089ca5585f1191e004c00d93cf0802326a9e7cbe9046237fe144808a8be31f2c3d08be90b9a0e7c1d080fd096204840ce85f1062e37b60098021018917c632e866f07722fa410c87c51066218424385f10be6141471294c71bfd18fe5f4825f0c7e217401d831b19e518fe66287c70eee37b46e8863f17d2173412f85e9279e532618e8dd49bdb53246f654cf858635d2a64c39f074617eca6f53cf8d8e36a2708c507082137a617082f71779379603194f69b9319b497a4dc581fa047a6dec03f0066320a65ac4cf0a05323e1cf83a129560c5c3378e10990f03ec07e8d19295634b25f4cc87196a323c5f44c9389864bd2647cc931b8a533c6de8c8f279d37166478dc89ad30e7c1d083a3053e532414e4c939b9a533c6f28c93191f0a14a424be9990e2fa464785a90b4e3472647cdcd0b6a34d25f4cc87196a37a4a6e8be9191d324e1fa8ca0991f3624a5282a71ad12fa665a8c8729ba37a4a67873d07421d1c1d18be90d8a1b542db869b29ca324c6de8dc507f6163c6478dad80c60952649d4e5299e00fc11483f30f8e1ddc64980711b59324ea6783a10746538c64985e900c618ec12a94e78b1e185aa72c25704ea09dca428c8c9b93533c6d6c3f30802324a5f4ccb5190e53746f48be929d610046f494dd007e539c11487c70eee533c1d083a329c6539403182550b0a163c6e485e90d8e0fcc6d654e5a99e5392a73c25704ee539aa75cc87294a37b66ae82a71ae9372631d861a9b8b533c6de85cb29d6185c3e3863b0eee17a25f4ccb5190e53746f494cf0e8607b41d083a3073a37b46de8dd50b960fec2db8c8f290a018c12b82551b52163c2c8871d0d4a53ac30b84a709ae130c26787cb0f8e18ec6798dc50a3e37243d087770bd200ec07e811f02420d5c1ae8be50a6a2fa26f6d4cf07420e8c01f83f3080237b464985b7290a018c12b8255045216443e5881929fa1c7435254fd8e8607b425384c3099e0f5428f8de1087e109466494c71bb153ae1d083a3045200c4a758c8ea9f716dc35285950c2d53e62c2858f0c3504261cf83a102120c5aa7bc04329eb05c40445291a522058aa6ed4cf1a3a537469a54f386060bbc5db54f1869a2feaa77c5b70e361a92a76c8670d1553ae031825529d3163c30f54e199521b1c64653cf87f6323a70ed3cf0bd118fe31f8d749bd337a470e8d34a9bf028415254d1801e031a70ece1d056a36226f4d4d129be37a46e882b51ae937a6a6794e107e637a2a70d4cf29ca0e841d1806304aa163ca7054e7a99e5214a72c3f31925538ea6783a1074617142e5825500c6324aa70c39f07460ad4157829f1aa5537ea678d1d29bb0fcc69054d1a99e0fec2008dbc9ac31f3442e4ca580622172643ccb5299e53442e085b907460e842c2825500c60e7c2c38019054a321c65283fb1a4237a41578d60994b34d470e82af1ad1321e6528c83055e321aa6dcaeb29b353645fb54d1996a533c3a481f307420e8c93d83d9001e0044a6882550b1e106c22f54d9869e0d5c6094787830e1b743c354d78b6608a2a6aca1506a2286294bc0fb252d534e41c87caa9a31d0c0f684c1099a147aa67c3a1074653362ec806f04a9532e01d8161252d53262c7801904a9531e2fc92c0a98b0224a61c019018953063628502a97f138c1f754bd8386032aa5dc4e3297301941f754b78b7a0f62a5ac7212967071c1c854b1838e0e7c1ce94af8e3e0e426a3c6f10acd350626683e09a1f2e941ab8abe996b351c6878d411a8e343ca4e94a5196952b633686a4a9570e7c1d08d51822619e418b4d458bf2185a6a0cd41054e35126a5cc2b06ae2fb26a3c3272956352c6a3873d0e8e354436a86c70746351416f82f714b952ae6a28d4b1a8e1cf43a383a3073a0c9c6a886d50d8e29ec1708bbea93b0e7c1d1949ca953014ca53c5c124f952961cf83a3277d4b7e33180fb294a0c2c3f287e10f42220c96f811ea94b0d4c1aa94a3823e4cb434554a1894e0f62a47d48f0451527e2dc83dea93b028414e5297823e4a5c42e549b81fa16cca4cc03b023e525e94b8228a92b138c97b54938cce041c1f454918b7a134c1ef548f8d16353e43387c8996b353c15c8cb4a91b011c93d548b8cc61a2aa44c80f290f1884a34548587420e8c031824c872f0e5c36d88628fd31fa440153898ebe081c1819388a907088c11082d4a9031db496e46778ed2194a339c6770ce51c0636d87008f0f0bbc3c3547f817207ec0d4547d8b7a49d2365c6ab0d9551ee312847305de1922a3cc5fb0c2d51de3be8582a8eb1ce43a28652a8e71aac0a184e0a8e30664376851ea8171d4ca055369a6d20ec2a37c17d28db1b6c1b5546b8ec251a610484710aed519e14993c0a8cb150c0d454638286518635584dea8bf0df4151545da2be0fd48aa5183a3063bdc13790b0a8b709cc8335459a8b2516c83b826f2289516e13e827720b1516674f8ec104e23992a2bc6db26f91fbe2bb94530fde217a93cd27900520c441a3545583fe05fc2969363a6c64cf2a1fc357287d514e1ab81410d5a0ceaa28d45105720adc83354519ebe0ad4793544fa89e3d4c15a8f18a89f0ae415b9058a89b3df41599078a89742c48c182b31f79512697882230a46) (ReplayFast.packedGroup 6 0x16c433186870092042c444813b0f0a05740b8836304ce320a1b5c4af095234f438f8d30846f1b1400383291a7a12d4698810983860322081c5870b2a1a92003c4a719ca12c425d84b71a5a34f4698871f0cda34645f4833104620e841d186a50b0e34d431f82691a26345414482c31689000668c8be9066200042bd85ad0b6234e40038d3c81ff141c2434007873e0e7438e83910652067467280fb007a4cda000cd1917d20cc465883a1073a0424672800102ba001c5f3835d065234645f48331009234f4331868b0382220c09d87e101ea0c2a003cd190212339400084d71a7a001c2628d2c800f198c5f4833107420e74083830b0fca1f8441c8883090e1a34345835d0272134458f85371a6100066728be9066231ac000810301fe041c6968007098a0e4c1d083a3073a2e9c5f38a6301aa0bac10387be800f13143da83ff190500066728cb106d600044008be90662198c18587e50fc220e440c888307aa0e9c2188433083a121c6988d391a4a34b428694c680032fa419880011b7a1ed426b8d3d000e1f8c41587f11a2a098411b82df06c11ed61d0817115990dae6728be906620e841d1839d06d62b2469680330cce0c2c3f287e11072220c24387b5174e298c5f3832901aa0bac1038d3d27ae1a323dac39f074204d409c8abd158e285455181870f692b265f4833119620dac696866706161f943f088391106121c40c83d5074e20061948d3c874f141434686f10a6634c40e184d10ac90dae5f4833107420e8c1ce83291a7a198c18587e111061a342628ba714c62f9c06a82eb040e4f5a084cd19021234a41fe8d34821332c45f48331190e010468a8261021234b401e80fb07421184400836b023e1e6c3ce87cf0fc21fc4185836306c215fc331875b074e08e469e938d0986298a400cc8700822fa468a8261007a015400c80651a42173c11e88010fa52af61d083a3073a2b2455e82eb1429321e5f48d1504c2045c11881f103ce0e846418175050e2ab60b08aac98f708e432fc57f061517c63508390821300f407d8be90662199c18587e50f42048408f819d02ba058467f8c828133026418c8109063a34f21b5c15d02c20224641410981320c646588109293a344a084c09929560c64696866106d632c468e84af0be20424672839f07420c5c00980f5004200f46438c7b1a72531c282848710761e8c32f4c7b813252ac18c8d2d0cc20dac6588d1d095e17c40848ce5073e0e8418b801301ea008463d868d0de20e7445687ae990f34b4257866118f61a343a181ed1a4a148c2f98c870de200f43cf877d0242121c0ce85370ac634c2643c3b917d208642c185cd1a6931ee01e84af110e20063d0865f8242067406545f1a95634b425786610b2a16242f88d39100231ec34688831066121c28292c11a4a141c32f8d3098f716542c486f10c3d17c62f88801990e20022f8c5f110030c6c67245f18b2a52ac69684af0cc217c4443868d0de220022f8c6610be120061cf839d0df21ebea598d308be312c441c8819090e4a842828427258234921b5c09906d616c418c8d1c86d702641b585f1063234f22f8c5a7064234d21b5cd1d0642375204cc0990b6a16cca644099a9562fa41cf83a10be20c6c400803f0f5e335465680fd09620264671866f062e330c009801b04b608a43e587a1023e05740b0808918f50266400831b0be21ebc65694ab19aa12c407e8c67007e1984650822901321f2c3e487a110ce047c090868b03f20daa650cbe904b232f23d7d4ab17d21ebc7058dff194209646c44ca1896203f463b803f045202643e587a1023e04840ae8161033a33fc6504dffa956382c25880fd007e2fa41cf83a11c4219bc18b8db70026006c12d82290f961e8408f815d02c202246504ded807e326c1144ddd8042004c0634d0d8032031a67fc0412989326e64d8be89953067406447af99d652741538ce88cbf1c8430f436b8cfa52ac182839f07420e741ab835d17be2f9c0be84db0a4a06a43d787f706d651bc32f868c81330264114480199523312285c2591ae9026633084b301fa0efc5f4821907261f143e587c910661e8443383e9090e4a7c08f868b0d1a1aac0a186d90a6e05fc0fc874f0d9e4a5444980591002077c3b880990a1532a66548d7499a30f8c22e4ca9a93a0a9c6ae4c9b84b2096c6b94c7f86a20d7455e463f873e0e8ca6f45f1844e52ac5f4825f0c7e00fc2f883230212197442e87c910ce31fc2008c9b19525384647c4af0d1531fe5f4823105121eb2442c6c70d151eb60b8808e8be318fc5f48227295608c41cf83a10be233fc65687ad095e343433783170026006c2008dff18fd1eb63d6840118fd1eb65f4822704620e7c1d080410f5a34343378317003637fa3d6d4ab19fe198401f8be904be21743e488670d161b1c67845f18c7e00fc1dc8be90b9a097ca558219073e0e8442e87c50f961f243d0881910ce17c425d92a108020ff41f98c8f0f5a326c6ee804100ca02240ae811f1b6203d436383170cba1a2a3d6c83301fa198494f811f10c20fa4243868b0d1a07e40a184090db214d444286c70f5a0592647c83317d2086466a8cd1199203f43308861090e10242238ccc8be300fc5f4825f10ba1f2c3d08227295608c41cf83a10be2335467180fd096219bc200811f062e31ec0ae801300360a2404645f1807e))) (q (q (ReplayFast.packedGroup 6 0x3c1df83e5001a0f9c2c18f0f1df63c4410b86610c0e1f14419879f1e0a17bc43085cb1e060fbc26e84810a0a141c2f88f0a8f3f106c282848107f613741f78f028f030ad477e460784ee21722c1c5870b42161430390371fa6160c1fd901a8b0709dc33083ef09ba21743c087c5203e20cc2c1841a8f03025c13b866110ba1f143e4881d1066219c3cf8481085a14143c0479f8cc2103428285070f0340c42ae86f10d19181e2d08585077e100c15c8fd51f9619841fd8fc707de111c26e8fc90bde10bc2ef89c510521e04433877d0f8212042ee85050a0e1a147e786f10ab917c62ae838f0abd177e04b85ef1429160e282848087cf396c72382b91c5100362c385a10b0a00ac008800f01fa003433085f10b0639d471583e7107620cc3d188831cea198494f868d115a067437885671ce10f9e1df83e9090e137428283ef083639a473585cb012e17bc21789c507ce4b822c1c66101fa0efc10b87d11c86177c1f4848709ba14141f7841b1c7238ec2e585ef0a0e160c71f88670f3e1a3494f86f12561177e10b883b0efa20cc3e6888310ba1a3434585df0c0e160a3e8c6610fa220ec41987cd1106225642e85e70d151f4615c866101fa0fa424384dd0a0a0fbc20d8ed91dbe025c1f388948be316142d087d10cc203f42f88883110e20cc3d083e9023e13740b083ef07f641ba2f8c5a10cc203f434586c50be220ec3d1811f02ba140a2f8c66101fa17c41f44abd87f6422a3e8c66101fa09dc11487c50f961f2441987a110ce1f42415c3fb1e3900360068e4501fa3cac13b94cb1efd003607e800d216a3be413b94cb23991dd64158774905b100c91f400d801a0ae473b400d880600ac15c90a1001a10bc84b844707f64232006c403214203f41df89c507f642342239097012e17bc207882d0f46003403b811e942b10bc20743e58c7e0f943dfd25121660ae47df43e581fa161c2d085850056004400783e521623bdc7de8a150cc203f40158011001e0fa424384dd0a0a0fbc20d92152452016c04b889487cb198407e85870b4216141df87bf0f2a390410b8a1507d2121c26e850507de106c7c98f9f07ca13e436285ef29da160a50ac83b0f461f3408f80810451225610b866101fa0efc3b8800d0f36220c41d87d1823e1a2c1f4815d0fa11efe15c8e730cc203f43df83e9107620cc3d18883253e1a34456819d0de2159c85547bf8572198407e83bf09ba0fbc844805b112a27141f287bf090e141420d9093012e17bc97047bf907620cc3d18883023e1a2c0ae87be912b03f421790930836141427d848702ba1fc641d87e38f46047a3e8c4dd0f7f1b1427f463fa06a3f4415c8f0c8be3137427c450b8d82511a1c9d31d07a90dae2858228852b0dac14a800101320cb42da803f0f7e16d401f84a70fc61f2c40c83d50be252c46818393084a18fc67c45f1807e1f8c3e587a1293a0e7c1ce87d10fe206742f847f1894e048407e84c31b3d1f8e2da8dec8fa303ec2da803f094e2fa43e287cb0fc220cc3d0881902420f543f1833104b61f4418547e3894e130c2678db11b6614d43c247d18cce03ec5f482390612130c1498d648f7f2fa46608cad198603ec198825b04521f143f0830b0cce130c66a47b5873e0e74a5a43939a0610f4684436b800202641b58be8852b000404c8be9052a0dae6cb8cc519e6527401d80fb1aba0dac1c994cf04711ebe2d9866304520c2c285c7e10f890e4e2858be884730e4c3e282290af615e418587d104710e4e3e787e118f50dae04c8d9717d20cc46d44295800202645f4803f0b6a0dac6608cad01f60a5465c8cc30662096c11487c50f9e1f84185857f0cba199c11e8cd500aa0174664839f0746138c1f792f50b1e00841524295852a330c5f483310f7d0a5607d85b5007e12c425b84bb19aa336c671866d19862fa4198825b04521f143e787e1103a0c2c18485810afe08e411e829500ba3324271849d0a0a14342098ccc86d70e7c1ce836b072633bc25b84bb1b421ed46d3439386d61f8c1c987e319362fa411883a1074636241618db705120cc45a243938f5e2fa42e6825f0b6a00fc678833104521f143e7839304711ebe5f4825f0b6a00fc25b84bb04521f143e787f1038e2fa42e68db306621ebc11c47f1873e0e741c887f10e3e1c741578e16900307f49ee47f1873a0e7c1c88e1b0e420abc71247e3a93a0e7c1ce8ce9096e12ec6b38d6d0f6b071ca57436b86d652746aa8d5917d20e841d1839d06622e9c5f382df1aa50dae19687b506d633bc5f487bf066233c21b5c5b5007e2fa41cf839d055e0dac07d87bf066236ec38e8391033a071c0908db30f3e109440b83d48f7f0e7c1d083a317c20a4c5d3436b8b6a00fc5f4839f073a369438e8391038e36546d0825b084a0dac11447b58f7e366c67c80fb0f6a0abc6fd47b58b6a00fc5f4839f073a1c741c8819d0f6a36ba3dfc2af0c7e36945f483a1074636341618ba7066236ea3dac12104b6525a31fc71d0c7d1e1608387848f5f0b0c6c247858cce121a343d49d1ab90d8e19883628c7f16dc1d3c5f90c3d0e4e1618cea86d71f2c40c83d4846f203444a40078eb60ec2000c0991a3a346c6588001000e0e7c1ce823719ca12dc3d74237873e0e740e08390800f1bc41b58d2d071e08dc194869b000d08de11b84a71a322fa41988d3d065a) (ReplayFast.packedGroup 6 0x82c9ce53d781420b4a99ad3350aed4f5610593c4a79f083c06451d787f610048eb53cba63e4afc24253c58ec24dbc24253c3838e03229d3d43d09494e762088576a71b08fc9c253778d5a1b3a9aec2f705e62de2987d30f0aed190e35686430d9e223c43c4ec3a34a1004761534587e6420a83ed34520fa10bc78d53458882109c78f53378142031a996c01901114bbe8ff922b08523f02966c041018d4b2e33180fb06194ace07d8dae9a4b12cc69242bd85be0af2958c74128694a66100939c910b16944424579807e15e2342c5ab0d092f863a78be0a52f14aca22529580764a5a92bc27f2995494ea28944aa40f07fca3251d584024f6a8e7c2072719428623893a6a12f52149294f6d85c23db2485c1ff1215382e1048e0a9b7714b46dd508d807608a2679c03919e503fe25680fe99ab00e466a506f842205d280dc207278915ce2b4857295730b8c55c4eb18eda4b1a0aac1551d6138863608e209f931314a4a4fc783fe4f0a44ec3b9113912163b084849edb0b744604f03802a005c9894ef587e63b026d8c4b31b613b86a2c826d04f639ca76bc50d08350d8e12d836286731ab419c4ed58142027416b4ecf81020d4ca214ec983d2078c0e44ec580d207d2759ceb308e211bc2318a849d673acc54a846515053ace239846718813ac612283489d375164725c27904fe516a723c4b5097640ba714ce9b1c52392c1fd8e469c533a6c7148ec907ee3b3a74dceb11c963a6c7234eb19c523b1274dce4b0806473a723ce4723d5392e1ff8e4a9c9f173411d4e4b88020fd49034e4788060fe48ea4e299c523b941f98ed49c530ff41f88ed69c4b08841e185d9045d38862619446921714b499e49099212242c2cf4e1b909620d270bc5690ada3162708c6310b3d382e17780d508ea50949664dff85f24dca6fdc0ab0a2a106a6f6c0a1054536f63b592dc8c9705dc0f5864a9b7705fc6dd41a783fe069a6ddc1ff035136de1a8834f15f536ce3ac94409b6300ec6924daf8cc60c2a07fc0fd01fd369e41983e89b4b00ec94c82289b43133c2af4d9f86de0d1a6cdc75928a93286142808a98d7141c6358ca09b2b16f492b4d6d871e03226b3c285008a0332345c4b30d15178616b82548af315e42bf85dd0bc2523a6b2cd4f0451356634f84fa9aab16542c4861e9a7b02841504d3982720322631c52918c51a1637c86849a6b17ec1514d3184161d8497783b087c301441f04d2da68a191a694c27510b91e1628387849a4b1984664929e8ef71df43bd47798ef2209c2ef4411a61e1b3a001c4270bde20d43be8827102e104400188909a4301643b84d1b8a0e1be461f4d198bde10ac283840a9a13196430b4d038b0a53a267cc5b924e933ce21483d499e316e4677c4cd07b133a626083de8fc71f8c40d43dd80a60f72672c88f0d9d335621f83d499934cb43464cc3868e0d241898cb1848e167a324d3450c9132b69ae8808994b1d4c3824c9ba7964f52649cefd1fce10a47f14c878442087c1444c7b80de4dda5f0c5690a761a0c2b9930f0d992d1607d8663023e4b2c1864ac9a87a324a1f2c7bf15922f841f28053008e014472380fd0cc2129c015801118f639ac20d8505090e20ec3d18b4498f7014c02380511c8e129c0158c7a968b4a7c0d08b4487cb0ab4656802b190e2b243df84a7194a2f84006804700220f9450a8c9a995b00ac6438ac90b661efc2538ca517c21984006804700220ae41568cad07cb0ae42d9866103420f94090861f0f421bc4443868c995b129c6568c9b05460d9418687e111061a34378861f099a3bca656c4cd1d613296023805105663932643cbe10022014402380fd020e393c1568a151c952f86023805300a22f8472382b91cb60ab42fd8e4a97c31efc5f084a7008e014c0158c870572011c15682b31d5a011c2fd8e8a9943025c2168e10990f39ac63dcc7b16892f865f080470bf218046434c9b899a3a52643c2b919070ab474c4be180a6011c30085f91cea0ac47304b45899a39c2564c04700a639dc56482b91df12b260238b451dc2014c73b87bf094e00442fc841b0a0a2f84419878515923aca5f0c7bf008e014472e80fd00561e6c2538be102412d1602380511cba1efc253802b168a31ee04b80fd034210b428381210f362074419841118d716042434be183422d162668ef495930ae41568ef91d3617ec50a4ac790661e6a41cc8390fc928561b782a28f7f00341ec463f8dc6146a2f8c5fb0c3d160e2fd861a8afb1af42cf43e58966198407e81a1253e1e6c41984870a0a141c1568edf1d320dae300841a801b0134023805300a20f242de85b907ae00341f284b306d63be495982b91c890dae008802b07ca12cc3df857d1f8212cc2d08f2b04ee161c07e82af1e9e0a8c1b2836f06d63db22bec3e50966498c1f282b90af90dae333836b061915f625982b3230d0f961f2863e87cf140c30387690e950f961f385a107ca15f42f882b91f92100c7e584470b0527162ae818f0acd1f462ae85670f3f063c29146078a061ad427d45f1a03e0fec80d84470806409a2bec607206e3f4c2f8857d1fa61e043e38777206e09dc3cf85e9080618ec23c90268f3f1b1c80045f18f021f1440e84ab2062025c20985050be11e0613b8ca48c0f0ae415b8fc28b070fec7e343e59e1e1e0477d400d8b0e16842c2802b0022)) (q (ReplayFast.packedGroup 6 0x4fb4ab69313078a231c29180b712ea366c4bb4ca5918a18e4652862d07122c72652cca50c5a3c0a903c543243a481a781c1f917aa2f6c5de8a5b17561d642a18141267a215c9f487a72a05329639d955d194a0e24781555d833a5574781cb4f0e761d141be8985258e55ec0f183472ada0c647819313004a030ca9f555d83f254c65ea8bdb14b61d642a180b7267a0df442a955d176532969728b1c94af0aac7a549858bfa0a7a462c6392a6a54c431d8de90716081417d82e3118a231c5a7874114be182c6528a551c2255c45148a53130a11a494b8a56aae3182c3ab863b1bd20bec1718543267a215443a837d0e02293a652c7570a761a0c65253a38032037c9d14c25984a0bdc54a54ff8c5e55da948d2910d9d190e1ab8642a68b4d1415994fea9bf0ad41598f0ea89f012c048544da89e51329e7c319051d26162ab957091ff23fc1ab898488232944355841096234f3c5884b9da9be2e725cfcb9f05ea0bec52555898daa0c84147536d88c24db2ac3c71b0c3d225e0938174850f088410f8286846f07f444b82372ae9532695184fc8f7753243dd53e98eb24fa2ac2d56d2625560e12a828cab034be4abfc14f09f155f62fa8618aaf7088411283449a7b17f469e557982ee148aabbc5f50c35384631a8e10aaeb1d3c34186ccaae7005c01280caaae31244939556f847e0c4c1a2556b8e761d14ab553ed844a0f1c33c859e90fb4fb411f887ca7d31fbc9f4943eaadb0c4c1a3556b8d261b52aa7c3132721422684483f521013b86770827928b12eeeaa782e117752d463a98b50aad3063c0e455678db61a0c37f44bd879612f25a8c53f0add0b765a882f305ba29725a8cb5105c229225a7c62d169d36ee0ff857110aa02fc3d88dbaaacb02941505563817e06aaab0c5232abf07a42774ecf82823b3aaaec7b126b50da636d8368aab70d7444b53e5a7ca1c02aacc4bf0a45554628095510a054cce3a99332aaaf0c3c1c851a9a37646a41f9919caaab03f46d25553898213baaa8c48b0a1549a643a9414a0a749a4829554f94ee553616f8a58968f284c16f8a1894a31d642bb4a37968e28dc17882dd14a128de5a38a3705be28f25a3c2f305ee0b845a3554b861e4a8aaa4c15906952d4e5a982e1149532969f28ca4aa8f051c26f4b11aa8e2c425cfcb9f05e62a7282ad05505523caaaa3c2f3146555161798a94a9bf0bd4a6f521da43a4cf25cecb9d05e62a6aaa1c37d062e0cb2aa0cfa90d8e3eb2a9fd53f1e320a9c7a1553f85660aa4823553d952a0b845ea553b94660b8458e553985523c6aa9bce3d1f5210047c24b4f969e538c1c5861caa6b0b8c17d8a5caa670b8c17d8a4caa630bec1718a58aa5f288417b8ade98070d741a78c02a78b0d749e2552d8a864f2a9bbc35126ed54ae1e585471f0d54a63a2873b0da939b611f828884df09bc13e82711cd94d7e0a08338a6b707fc9ad4ee58a42146c0c992f484df42741378ee4890b1d849af84848fdf08143f755278eba15da321c7570c85543e2f2950ea0f710041fd907aaa4b16ec1475523a86a07d2a90c03f07a9547e35683570d9d170e35185c2aa3b1d84999525fa4be3df47b784271ee53b7677b8edd085e3902a1cd4390a05546e2e783baaa33109c4485517899a4a04260902f01fa4902a83c4cd241d540e0738164969f2d3ca8385870c7249a4a818de8aa2b05641a455139c5e3d1c1fd8f4aaa2313041ed550f8eae22aaa86c03f0451542e00d8088a9ff3ef4a7f8f8aaa133ef472183fb1f29541ea5994e28c87179432152159dee47ec1fa9214aa0b08242bb80eb8c4203aaa81c37d053d54069148fbd085247ea0d6c1ad1d311ee60bf87b9282906b688e83fb225506ae0d581cb035953fe1f98f94a9931fac19c545f8a863f1c90e81aca79f0bd417d8a26969f161c39d94c9169e538c96e822d279e414c996945ea79f1cec9e754fd89ba1402a75c5030a0212fc27754e9821e0cb2a72c2f905f629caa71c6391bd151be17c82fb14f52d3ea64873b28de2d3aa70c36f0659537613d826120815326a6494dc97b32f641708a9aa9bf292417d8b9ca9bb18e45de54cf86320d1aa65c2b705563d0a9e7d3cf258d37a66f482f905f60b8c52854c9845a0a3a035c06b04a552bea578ec104ca39faa57c27d04c6436a747d10d1d1e10048844ec39d86472a829d4af20a5531e3079296a693080c9a454c5899a0f6aa61cbdb05c22a72a5ac0a3018d52560238088a6bb420c794842921294d169ae925307e64d1415b8f1aa6bb3c7415b908a977b525417d82e305ea28da453d35d114e0be417d8a3c969f18e45a782f905c60bd45a34b7983320dea5a7cbbd16f20b7c5a754b180de0942a22d4b1288a0aac82883fb2095414e82982a91e514f5e06d93d6a9670e2406454b19cea0aac73054af856e0aac78a47e98eb6080c3f454978d5a2f82a1ac1eb286a0b4aa4ad495148e0b7452d549585c20bcc5a7548f94420b84561548580da13ac1f74de99bd229e416f8a5a977b0bc416e8bbca6bb4d744538a46a8df4b1c108808ea8cb1d64a2dc2050aed515600794c2a68b42c49a2908aa89713349d25447813e06c40655445a1622af473a532d80224cb2a20c1590a011fa6a2987e90759208e4118576a86b0dd405493a2a84b0dd415153dd8eb24e72672cce5100d4f1610193c4a7b7) (ReplayFast.packedGroup 6 0xd7c56c4aeb86b22baaae4c0472989568ead182b905624122ad1cf45055e3c6a4f5c9eb13ea11f44f051e3a162568c7de4fa19f42108c21a91e29f433e2c20e8fa0ab8f0114ae155c588ca2e5aad7c5b929194c1e0318ed29f33153440ac84b102914662128f98833702ac28c819a80170684090800b01814adead792b7260d570e2dd80ccab8310e421f914eab7f0ab487b55b7ab6e3fcc25a8fe2ab6f12e425b9158ab6745f48ae83f322a5411e8238f7ca1fb414c93390fc95f70d6c57d50eb86a22d6a600d5b7069a0d6c6004e839d0656cc13b825d21d5174e2e9824eab7b2fac1a98adc9a5b1d7469655bb9d3e451413590c6a08f411c1588f18ab4b3a5c1348e78a4d739041348e2c96b32ac45b8834f16b1443e5c38b7106a22d62743d10f1dee09a4743510f84fe099c8784f7da0f23df4156910ea4cf499c157926aa1fb3d8483482ad21f93ab6756827720d14daead282b1057239827fdcffb21e242c412e8ef69ff73fec73a825f1d0d3fee13b8ffa8c8f191c9b555b99c6a10047b755b7984e0d545f54ef196ee2d7c1a88b989c73451489c84011d3d220671c83f31c81191e44086469d073a0c738825f1de156d62dc9576ab6742ac135903eab63428c7e784b3215d41062d890b2a0072ac45c3835d16e13fee821826b21613fd67fa9003095e3fea732c5a924a1397e8208ecb1ce6397c1348e649d973b2c13a825b1d093b2e7658ec0a08356c413f826704e64102ad8d2e1207a09ac83b52e184ee097486d51c58b5a169c85851a78b5216bc2da91fa9da7174c1284ecb84be39fa6a5c4c51a95397672e84bb0962471272ed1a70966467a02ec05d0432026c9704e579d96394472b84af1cb93b2e76584bb09623bba765ced309663b2a731ceab04ea398aad7d307096612ec8a855ad8cc21a328a5c6a122954e860ff93a0ab57142c280545da8ba56a675291710802453aa2ed45d07fa100c750545d9d560ffc8aa514b8d36140a751d14b1d563a8c1f98ea0a29751741fd84012295569e28184f9029e13ba4e8c9fd08c611bc4e849fd939a11944fe4ebba33a3aec20091baab4b38bc1578e2aab470ab48954c839c86320c73a556185623d4a33cc6792ac1526e259949aab4316bc114559fa27244ec1fa8e9ea2bf457caced14f22b60fcc8b8559b86ba2ba29b9c2931e8932b63af8cad26e555fe10f822b0051554eabf81749b6f140caa98500955746a41fe83f723312a8e5518aaa893f50f424f4aa386ba2a8a4dfd5270bca1922489cdb7137e0d7456748ff91fe244a814d029095e402a0d3c17f0a5a069a6d8c5b3034236c2accc75f0761565e1a8835d159556567af86c71ec5538e7a990f5055a416247fd4e306ba23fa323c75f0c8d457eaca915ea56f4adc7f5559587ee0ff48a5515fa2aa0fc48af536fa6de4af2ac9c3f51f254d1e3ae93469a5b34b42b847b3907e1eca47bc35d06a223daac8c20b26e31d849b8556d8d361b52661d57b198532c6abd81592a2a55b4658558f98120a4c5e2448f8a06123c2804aab96460d3c55547ff9f8e1ffc9e049bf9b6e3002489c9bf1225563621491aea61f1d649878db2949b082452652e98d0614eca05489fa5d2477c44f8443087e478a526c0b914994aee3a792baa9e753cc60c82eb17990bb65398a8b05da2952528c20914a1562e105857697530a3c144806317511bee43a86faab0b0a3c144808304a903ae0758574aae3155c28144118eb21042ab0c1130945557609792f8aa7b045c196551b80ba546aa9dc04101115356a9d94d506ba0d5c530553b94f6288c1a78a68a73b08249ce53db8eb64f6a9cec75908e24e72a98c75900fa11c485081d72a0906ae3db81aaaa474b1c0f18348aa071d043a2956095472a941a88aa2a9c723fc1a888f8937f26fc1a78990a7cb136c2814c658a864f92623c5b70c2d208e8e58f7b0882468a202c82308092d066238b4098c71d6c1d64b4196823192623cb41188e2d046314d4b821604ea568cad106a22b7a601cc031a95517e0aa9278a88b1a0c8fc53ed83fe517a9f4c54b0a6e30f25d4c7490e821cec5d4535ba3f249341f99212a6a3158c26d528b813e02740fa521d8e920b3c16895229fbf1d244c29565254d3c0e2fe82a09b3715045bf41ada88a0a9c15a81ac994b02a40fa4baf870e157a462c62d0e76231496e94e297534bec12a4897a4ee225c01440cb826604bc0654ba382e607d25a3c47b28e12b0e314861e944b3f747ef86c71fb5285e4dd84631365283e1ae85412795231631c88c5157e0e2c56188c505c218e455f8a250712283c50f88c515860b845118639157e285c50d491b8a86519c48d87fd056e1edc9ad4a178a861d3c307891b06fa285a561c639118a284c17d862d15852afe5a382e105ee2afa48dd46711361c02462c639118a2e8c48d862d17b12e8e3168de894bb2e8c52e82f7177d2e8e17082df14f5246e1c5862d1236231431c953c9237231431c891b0c5a0e24a9d491b923623143ac82050c5a0b8454e8543267a214c1be87f728ce29ba58bc52d02fe4a2a48dc38b123529362a093509237231431c8b4f0e761d146528357258e078c1078a4d162e54ec48e891b2b09293639d92c703c607840fb8b4f2a62366c5d48a4d175e1d6405b837d240e05f45d14d9b8c521d243a0873b0e8a55ec1a3834925f6)))) (q (q (q (ReplayFast.packedGroup 6 0xfdc2018dbf192a13341ef4d61809a4d521ebc3d71f91153e69f81a1105221342a74caf8f0234ca436c5f90b3d21a6260937a8afb10e46704413805633ba1fcccd7195e332c63e83d78b2252ea04dc56b013617cc20941c38c36187c31687650dc61d2c35c857c827700ac65583fd07ee100c1eb8dd31b7e324443688691a3e35846e383f9095612cc6e58cf502e2010c713813b038658746634e2780860084b0e94bd198d3586a5d84e30b22176425092f725ea35246cc8cf501ea097c01d87af066236aa434c5a51aee19046d586c704f6358404685e910d21f844198e271b8e52ec27185910bb2128497a8d491b3203d4b0c4e278ad615b433084b3091233d4083831f1b31023602280650b8a17341f794bb1a92371c1428e27011935866d58d611b8e19846e28833110622126b0c56d0ad222562718c4890db0ff41fb802b08060f5c6df8c911956169425388951b8e52ec2e285d91a9236ac36382691aee19042f4886d10ce1a3c3788d02912b129c3308dc51066220c4428daa87f30fe46e28833110620ec3e6866100ca169444a94f519e90fe66e28833110620ec3e686610b4a010c0228cf5112a347a1ebd27b24ea52341ec8c7d07ca58aa015ccab0b0a00ac2e085b907ae387c69d83f7080637ac65394bb008e0194a5c8e0f27c6129c26a84f31b8a342c046883b0076095c6b043d787ae16241fc8e0d001a587ca628e1487f313041ed93e30026328c97a83f909c6379a1ebc5c10b420fdc20196152c421614b1484a707ae13046f8842108165314414962d1c115836205960d29a5585620183f70b821614b0a96252c4e585cb14562f8982377ab0bc4c12c2d58b642694d2ac57130464e562987b64f8c0078c95297e3272b13cc851a4652ec69756258b821684b10c00d07b65894b10561588060fdc2e085a1009a4e94b1096152c4b5314b125615a74a13042538585193a377c03294b908a25214b0a5625894e19846e2883b10661f34441961f112a588e26a8d04912b00ec44a5621a98a13046998d2f2c3f10dc70d402b805632aab0ec2b31aed583e024960e9a7f15ac69f4caf99ae32bc7e48ccaac3713249815619866236baa69c56b0ad258626e2c56b0ada1984240402b8b4216142b5856d29a60ffc1fe83f11946379c03294b909c63834257866109021df440b802b0ada19842b584af090220ec3d1815d02e2341c01e8dc4805754ec0448cdf005610d41ea54d38b0a15ac2b68dcf07ee100c6df8c9100ca52e42718dc70cc2389c047808904ae00ac021804519ea347c259848129a62172563cac7253d389e2b4817109ea13cc67a8dab09661b1c62840e581ca35da70dc56b0ada19842558e271c361202713c56b0ad21be4255854c912315ac2b684af0cc2389c44856198df21532b0bc2b919ad5856639858d0b1615ac2b48041014600a404484f302e64ff46254e27a63a1202711c09d0146116a205c56b0bde102a6ebc275211934fe04b840c995732ac7118dd6995732ac02396051c4e49ec2e08d3f056a364ab09c1a10a9d5846206960d903a21221f0c4d507c132aeb068caaac1f07049aa4e2387fa388ab06c4031c45582e333830a8f77549c9ef84e0890b082c24240f781f203dc07d87ba994301140318ca0a2230e8435b874a86d702b41b550898d6a1b5283dcb4f0cb1415682a82b3054e3d3a7c8c0150046031a748d25904a939ce888911507f63a42734cfb71f220fec1f98e3f292a3e1a733ce6720f64222733ce731cce0fcc73456038c5e4a34b0182d4a7eb05f49e093f528fd582600c80db04a64a3233ac6750ce21d2ab03c6b90e9619d4277541986ee5062b02c5b924f5580e06d82a29137226c1b646698cd619a43a5560183f602dc0d4536f840e0bdc3c4475f8ebe082c237936eabff1acc358859eabfb0ec40eb88070f4e506aafdc76b25c957e63b493290d621a4436a55f788f24ffa9b4c20726d203c29c6c6b7271956661819598a8370804a0d55f58ece55b2af8c75d2be157ce3b18722abe3082423a8576ab9f0d7495e55cb8c5a53ce3b28658908b16c4422866319910bb6a7982ec8317572cae7827504d240ea096c5d50e950496096812507464c9c0fa818b2761436ea418029264e018c16c425984b209b486d42db84420b6aa72c2070c8d3066103878895172a2c17b8c1895172a2c5394a9b85ee2a6a545c2f915153066a728c18985751bc61555b7ab6e454c8c084bb1fd957be25b9150a9cf1614a7355cba28a572c82c55ed80ca022aaf5d15308023aa2672cce5076157a68a9917709623fb2af3c05107b557962fb8618abc71d0439b8652937f1d5c23789be95032a4c2348a80abc31d6caefc20b26dd048e3b48658823b16d425880fd2931001609180050239577675881e525192b3e1ac834d159d576e7af82ad21f557668aa8f5f0852459a8d4d1a91556468c1f891aca1cf098413d90e6908f0b8c42355b58c9a56d28e2c5b5238955be35d956ea6bf0d5c9af55d78d76553aa8ac6c12a2952c62ec94b0a79311b49e455d59ef63dc41f98f6ea21f443caeb95d51825575e1a6835b17ed57561aa8be4aba7451489d83f322715746a26914720b20ae47a955cfa19a096c83355cd8e3a0cb2ae5c25f218d400e8a3913908823d4a7d5cfab1f433e84219843b08423e0a575d0032b962bac60955cb86b6) (ReplayFast.packedGroup 6 0xfda320c63507d6117223bc44f07ef11dc1fe83f71b7d11b6253864118ba140c00186410ad215ac4f88461029e335c2364c5d800615ac2b4846113e23174236c45d07d621b4328846c98bb27c41e2869d1c21190600186410d26000c25385030cda19bc2b58569029e335c33483a117d231b45ff865d866231ba320c461250e116c316856b0ad23174001866d0cde19742328d6b0c7a0ff43208403252249fc6cc8d5f1f9149fe2c494a09f9315ac2b68dc11b8e331c083848924fe34fa6afc56b0ada3f2467c8dc11b8e357c083848924fe026a948cdd32922329a7e4d42f1b1d35ae2b5856d1bf2368c7068107091220d4413840b013634fc70f8d6b285e337a436c3c50b6e21b26a3c0030b6e16f46518cc39bfa10746e94ca3884210cc6e04c67832600a2046c1eb08a2148a001c56b0ad2000c09d405188ae11643a2802b83de13ba001c0510006023431683c70056328c4e894f4811b15b42b4846108ae138c633400380060144015856908c202341f883c3092e116c43781eb140a32ae3718522892f18b4759408d88c215b42b48c5b0dc6148c61d81eb08ca116c3168c568007000c25380510ada15a42308497011a13e4948845b03d6148c4fec73f0e6e1b52046c051092e1184015856907e20f0ca81802b000632ac04680511986125c3a0879f094e351a24bc461005602340288003094e15a41e38fc909c6125c22b862d13fa38427e4c56d0ad211847e4929108ad3f262b4856d09f213ec250932117fa31ec6d18db906623532661c4a726ad308e22b84590e824fba549c51b0a3a1d049fb488d83324e52001cca3111a01440158569152613cc2788002952711844ee89df10de18b4627400388c200ac028888d000615a428194391526116c22b81eb07861474437855514092a4e44694390a06000c028808d0ad21d0428d84cd0aaa330c622488d80a202342b5856d0ad2118462a8c4b09e613c457c8c5f1526116c4628d8a80070144046802b0ad615a42308ca30006312c27984f115f2317c7e48b9315261164271888c952715a42b581e5152611cc03e8c5d25260d747588c22911b15a42b589f113e61ca422c845b09d21d043188e11196219ec5ff83052a3e22349af400388c200ac0288ca30ad2000c22b83c32a0721bc470c8e108ce2732001c02b00a2328c378808d195615ac3a0862d2a06122c28d8df91c1a13346e28dcf2afa000c70f55038c5a15a4627cc4f08ca30caa7ac4971c214a463168de798ae119461d4cc39bf210746e7486f88ae116c27183eb03d6070c29146e789d21d2a1f8d50308ad070e37386eb0b3d06e6316845a82a7182470c4051ac2a06e41e2808d005632ac2b585691c2a01446e78431096a273461e8c33082a105c27984f10916136c5748c43022e21bc7e4929107e2054c5c183571bce2fd42748cc280a3023401594f50372023470a802b195615a421c81c31c1a1304619927d0972014468341c38ad206e40468e15087215ac61e8415139a31dcb0a83c5005632acb0f81c2ac2b15a42b68c3b037202340158e15086210e46e794f5a4ea337a948c733039e076c39492909f9302047e454bd89c633da9abce15096a12e46e78d072593014493e4fc986be4a4a0dcc1b9194715b42b48c679876119c54744779bce0fc46e7441388ca315a0dcc08d0056104c23b81b90836004493d8dce950315ac2b48a80837311dc20981b918ce21ce055841a837311dc1e2802b195615ac2b4846103c607940f389f11946335c22e84e907d60ffc4398c4b097612bc64e8d0102e206e47e4487388ee328c20984d110e54a4e39981cf03b61ca49494fc98ac24b242814cd78e8a113c2774ca388ee15ac2b481e508c2138c22e8a818c5a11b662e8c3d08da2a02633cc6709c6118465181f30e921172651cc6709ce104c0fa80a71dad3256275845103e9319e6558477082615ac2b492c10836029c6338cd7086a30f2633c5b1095e37143be881718ce10d401c83d498cf319c0fa84eb07e2332a439c08d1956383468384af1b8a1df440b92a1086a4b0466f486f811a010c418c3ff194511de6558831094e21bc6e2877d102e155c268808d08ee341c950843507fe337c9ab8ca290df14340468e0c906332ac04684770a1a20c42578e0c906300ac046841308ee0f142b48c3313ba10cc21a88310387070c70f483198ce1ed463c458188ca313a23bc08d08ee13346e74477811a00ac1ec8dce882710541efc56b0ad204ee61e84671525023609d83fd07be104c04684210876370466383fd0b01023620983df192a0ff40468477198d16060518403192201040e380c488ef0ff463884031922019402081c70112030c0b980e582d64a2a046c413192a32ac09d83fd0c7a16942b4840319220ae468f808d1b561b1c23b85e901ca21ba23bc27b1aed039641880e508ed104e20983df827600aca5e8fc9297a32ac2c083df094e130470486611b8a20cc44188851b690f7ea5e858100560f7c2018c9e8b03100c0158cab0b02129c25c83df24fa014464045819956169409d863d0df2534c426884f10e6221c30885810d1952f664a8cab02760ff42b685691b9610dc70d8dc726ab138c61d4e27886e10ec713927c9f9310dc21d927b1c4f013466e4c959c4e32ac09d83fd00560fdc2018dbf1bc6325421b8e1b2c5e0f7a713c3fd0056)) (q (ReplayFast.packedGroup 6 0x194635b83468c830c441a1463da626194a2c0d5a3222e420c1568f8a8afb1dd411d4497892e37446ba82b705561a1c66244978afa35d4a5284971aba0aa45f48231051202646cb8dcd17d21cf41d0874707460c9c6d486d51baa0cc43638bac8afb35d4a528d5d0afa331499c82a71a3915f66ba94a50552357224bcbe90586357223bc203040e287a229c80b10b651aa21bc34d0466431a219cb2b1872150c619421b843602543b844158b663594ad643f781fa12cc330848687e31db432943ed81c652c21efc54303fe502a1a5d5f1257e566211bc1e3258d065e2a5860f270d054e9898658827707fc9b14049832e319a001c00300921b4c1ef813b0e761cdc39c856d0ad211840a98c3b046e0d2c35287651d650d2e2b6856902a630ec1a584e307ed0d2e2b4815308c2000c02487390e6e1cec09d83df0da615b461d823718661cf422a850307e21144a5b83ed02e61fd4759818f086d08de4e689cf098611541f8841507d61a8c2cf41538006012436983df02761cec39b87390cfa1cbc0e787290ad2118411b84d30986133c22a851f24e610cc1e2841503d207ac2db8711188e1db422984f30c82167c1108225140226e45028935069623dc2a5815288a715a42b68b3b092e316a11bc00300921b4c09d8461046e1d9435285b70ca908de00180490da60f7c09d846108a61c4c4e286a51a8e143427c873b0e7208dc1f8445387be0124001846127f6114c21985b70e223512229c04907be11849fd813b000616f499d8e270d4a1c442be4413863a4a8a0a9c6ff276a318a09dc569027611dc0248737000619b4209927308a6165436994b708661c44623876d0a06575c23387330ad22a2454b8a99146229940a98a7688ef012439b80030cda104c93984530ad230cca5b8eb3086f1d9421b44538d2a000a209c003099e012400187130e5e073c394856d0ad2114c61d841318b6312433e87690eda316460f8477114a2034631835d06a22bdcaeb8bfc88ab115c046845a88a70124001866d0e761cdc39c846107e2023422d8515046f1c4c39e86d3046e159a1f8c02b08b908de64a820d0a0501260018453099e000c11b80490ad230cc1f8862d0b010fc633785690cd20e845f48c6d0cba2fe211bc453046e0124001856908c218f41f884cf13ba1944708886f082a167c35e84550c8119462b480490006114c26784610b6e195c62743f1878e0f141e183f08c7b114c02480030ad615a42678c4a87ef000c2de83f688a715a4229813b8ad604ea229c23708c2114c54984e31845114e11b863d03d6114c22a873f09ca147a31ec415046e0124001856908c2190431e873f0e8219ac3718651002a16344e6927b0c3e2a02328c3c5000615a42cf886d0b7a2a043518c328c7b000c11b865108c2190420a83c5009215a445088310b3e16f431e8433186520c602485691061228600182370ca2118432080490ad221b4418c63d13b91946336851f03d207b466b86688c7b08dc230848b0a3e07a40f68cd70e9613a422e4497833a15b42b48c3b0a9602fc0648cdc882f07947584237846e118496242378ada15a46f341d586a22284447957482a70d4411b404983aa1b1402484a7000615ac2b6856908c2315424b863d02a62cec20b86a50b7a16dc2198c3a882f19ac336927282a715b42b48c5b094e152463a81530c5a19a420b86a482a715b42b48c5b18ae30eca7d81528c7b125c0ea86c5094e000c31e94ef0b2a16dc30f463d809215b42b484610cae379a24bc049094e15ac2b4856d18aa1b8c00184610e3e1c7424b8c3b086616f499d8e270afb15f470c44979dca19b454941d58ada01242b484971676385c001869b18b615242b6856900061a6c62d867d0e5e075439486ff11461edcb008a8e892f15a4024856d1c2e000c33e872f039e1ca4230869b18b657ec60f8477114a20343c4838327fe0b7c5e944778dfe151461d446da7e251fa024c04907bd105e2db865087db105c4188dce80930fb4024845508da129c00194b707ed11b639f84ed011911560f981ef08c21d2c22a83c307d6000c2b4846111c2070c2db86511d651156277851708ad0fb63a2804903de115427780030cda0f1c3188635094e27c41fb4049809211b42308641094e000c2b483ed09c613a424b845b139a52dc23b8c711b9e19a443686511ba618f4620447787fa383463b84a90e96144c70a44378ad231142538b2f0ace15247048dcb09620ca4682441787fa100c64843ed8006118422c847708b90126230804908b231a422e4049886e000c25394b708da105c37184610786138c27483ed13a2113c65185231526065c0c9871b009200a24e8c6e30006118422d8a810e961c6c0f6851e886f000c25394b708da105c371846113a218b41e5845d18e21b9a219c4370865105e2368461094e000ca5b8c5d082a105c3688c69150216dc68444339b9610cc70c4c698006129c23bd4b708ed105e00184a7296e3174281847708da317420b83c5094e000c230845d09c613a41f68a810b6e1a942ce866b0cd207b46398c710a3e12c42b393b118d12a0621b8a8118e210cc63c40499c1e374c25884351a1601246704c5d88c2116c6518d470c5a55f46614437886210dc6e94a818e96144c70a83fd1b9511b6230846d1502116a4f8c5bd24fa00542cf446d894e000ca5b846d09c6) (ReplayFast.packedGroup 6 0x2c44da89bd11a63f244b785251c1626ea3c3c9bb136a26f44698fc912de35142928e0b11a6285c4e183c70f0e26dc2ac89288f0f234c6f385051f9225bc4da89bd11a6285c4e189b30abe1e1c1c389989bcf285c4e1855b125326cc05c89289a8b234c93f82091f9225bc4da89bd0c4a497488b8605268d26d6013801f004a005c4708a1713863f244b788d301aa351429289bb041249fc7c581eb0ae221640ab8cab1bce26d42ad892901723fd2655c3c5078e32aa6f3c4a70abe285c1c789c29a8b35147e483c1078a379c64d527f88c211d48ef89bc9feb379c0774a17942e183c4d94a17942e3fd28efc3c3078a3b327fac9b3137614fc3a98ff5261615ba7fac3c5078e1b6c7fa51d386de31b28e2c933208224fa8d3c4fb0c0e13ba8cec3830545445e1e083c5113e26ca86cc389124131b6108814d18da0d1a863c98d0a1627a2841c8bf1c4e237a3aed08314061d7450450838eae1d644ff5041a082281a83ec95b0a5a258283bc9210a1624c2820c52d13f518fe1e283c70c7d24ce49985370a8627ca499c9370a5624ca81ed03d0a92150c4ef503d925e14ec49b4fc98c723f227fac9990db222344db4fc987860f14071845e85d70bac17e82e5118d0bae46182eb12853e2e1e183c50c5a117a7b9c3c1078a477c4e744538ec2114a766c62d08ad397639f95a69c4f063ca034e178a8a14bc4fd4df387820f0c8fa8ecd07f6474a6f3c8d305c225ba6eac2f705be231a6e8c3c107863a8a6e6c3c1078a227c4e34d758a52271a6a3c0e3250935160128017018d1946187865088a7114c9b74d2d8d6e0d1c0f183b48c7b16142c8863c9a1311a43048d2c99470dbc95143ed977a328c047817307d9328e662864ba3da500a1f6cbbd074635143168eb1011e328c6ae940301c634243fa874b0e9a1d946a38b77147a2df4a3488530fee0fb45b286db0c950fb61d1808f1aba1fd4316837507d9351e6a2862d177a0e8ca01808f1aba038c3fa91ed07d6328c1f680650116004402280470082351ca4183c305ee35d42c394249aeb35d42fd86011b9a28fa6bad54f0b3d351e5de8d47280531c66388a449a8f2ef46ae91ed2546351431683ed1a8e365c65182b3056a552c69a8d751f16023c18d815d29be138c08e8fb29b3f552c9ff4ca39b3e365c651822704e2494a6d4c20d031935d602395ec9acb0bcc1788a709a1347b4662862d07da17fc6d44ca3977a35143168d091b2e367c032807107c6195499883f10116328423084470e9a1da40238dcd1aca35d46514dcda0fa4d726d4c62d07da36a46ae43eda54a0fb416b4da9a3da05646a382a306f20d1a6cfcbbd1aba500c9a091ed0bf633140ac8d471b3e0a8a6cbc0412bd9328e5438a710eb6082c6514d7585fa08246518c129ad70834ab44d6595060bf46074d5f8a922cba6aecc7b2805351e00895ec9a8b2ef4a018c7b23da552cafb4d1d8b6e31a2684d4031779335e3ac89f0977b023c5de9481146d33561a48cc58baa1b04a5c4cc382fa150405f813a880b1d742f28404994b539c87e4ca38bce101264ac54303fe4df2132c5d50d6a52e212cc25929ba099263cc43f085237ca5c7c53f0a722e3a63bc7692589145e28b84da98eb17d42fb874a98e705041ab944298e30bdc5bb47b98f722e4a637c2f716e131b639c92c698d34bac2cf85fb05ad319e53d82f11491318e2a593f48833037420c4c5da34e471484185a321011a5e34886970b3d30ae76a941c953730aca378a9a82a71da40a94c4f8bf6313a186c6630619099612c903d04ca41da62dc655118a53cc30f425984e2096262cc26521b12b6e51e8351147124164828ada98af1ce43a28658989f34d414f80a505b1106620c845a9893022402282888f7f1efc1ed4c478bf637b260fc765266101ae0a6806a97fb1b04aa44afda30e3d8c15890fe89cf0844435449fa87a143425f849f15ea139c2ca8afc97a705cc9964b478b7e033257ecdfb03e92bde41d83e895eb14342514af1847e0b62577cb4709bd2b9635b93848f7314dc3dc4aa9896a335211ac7e10432198c07d88610ee208d46d74a9389ca1b0a518c53f26f92876339831693a3162430b475f82fa0d9a249c66101fa528a1b8c193092614720e6c371062d03ce6018afc81db03b40e680f285ff0bfc3af47bd873205043de49078eaa05fc29b8800906f109c41b4905943a241455982f307122aa405b8aef03f611c403f80f302ae21647e389d0920b28c457894c115e61dac5778389155228740fd839d120a241c0648ae508d62a4c560862f2662577412195f915ea4dfc36b83e695272bbc1c48aa90a82287405b8a3115e2530457980d505c250a47ae8af515031c7c3908a4daa5219da518ca1d07122aa45188af526ca2bba518d4c115e6287e30395f494030b8406a80ee93e311ac52649dd8e1a578a4e8c38b15e9273614e89b9814a32924d8c2fd06b64af2324c2ef0c4a1d74af884750c91240e0fd92d2920339747fa48f78cf2142a470c9b3136200a2452c903120200a2450c1072c1521be4378435088248ea437d1fb087647aa418c745260e0d223bac6c71f2d1cce2fc841a886f0b9421b45998b32163430f472f8e7e13ba343c6871ede3dd420e8f728d0f1a1c8ce842323351a1e21a958c8cd7088c87e465d8b4e410232bc5970b16185a16dc22305b5))) (q (q (ReplayFast.packedGroup 6 0x3e40e884db264a158c1e3858b004a165c1e2888d0546187cab990fc83a3150c3a981ff267a215c44783c5078e19f4267940b0dae1b6428d89e713ee256c2f386ca81f303e40e88a0312c2179c49b8025002e0874471807f13860314720421d803e005c04541d180ae03e449b8a0714061d3c10e948103a21e1a10ec057140603e410e8937140e1d3c09a801f0b2627fc11d8fc90f0e25dc18684e72b050c3603888e303f6046423982ef0f3251ea11dcc8f11c60c0c2398cac843b281c3a785e513fe0874a408787126e0f141e3888d238a27cc0bf878511c50876a40839083a33f244e191df12ee238c23091ce82c708fcb0140f983b23fd202bc05701f224dc0b189f3034f155c713416381f2015c49b8a0714061d3c487850502c627fc0d389cf136e07447fa83ad100a183c93441d991c604644e78a070b1600942cb83c1002e0f1430f80c71f424f620e8c2031fe9069e1ae8787032f1db4972416380ae058a0c2c3c3078e1aac35690c682c7280c6478a07121e0f0c1e389cf08ca182432185010a16263209fc425245103e602b8a0700ae03e44e7411981aa285a07cc05714061d3c48781f9033a0f1c1e2854b01f2158c44689a7017e065a07cc58b0b2e187cab98f7280af03e408c805707be150c3a981ff267a21543d8813f022e558a09fc19d0b16165c1e083c5078e136c2b1861f2ae63e840ff8753078a0f1c9bf80bf0dae55e490340f98232015c2a1875303fe4cf442987f707be0f141e380f91f9225c44e5888d28ce267207cc19d07820f1c28280f9022e4d4207cc7530a8607fc99e88550f62069a02bc1190ea60f7c013801f004a0f0400b83c700ae23bc09c84db0a4a22947e488f508c615bc42c81571176082405d8a0080af04643a983df0ad20f041e183c5078e081402b893b0272136c2928557267a27544fb885329fa27b407c8f8b08be282431188c51a1103e61e183c70a1626440a08399019e1e0c0c383831355015e10281190ea60f7c1e083c3078a0f1c02b87a710ae519499e84610a4a136c09c8c231265015e08c83df07860f1cad5805706ae436447f4057840a1d4c2b484a7076e0f041e183c702c6136c292933d10ae214c4478057108631cc0b28921116a04f40e881d9028604fc2ab8989130e262c27786d926ea14243538863081203e436686cf0b8e0fa4340947682c7045c09c81630282248202bc2050ea615a41db83c1078e1fac02b80f900ee0504356935f2a3e514c0b186cd043a03ec2d2826b0b9a016408b802f253e136c3cd85250f9e1f84430933d1c9e0b144298627072d03e6332867f0d9901de03e88ca80af1fac10283c107860f1c02b81630282248409c900907ea405202bc2050ea615a425383b707820f1c08b802f09b6149499e885310be015c07c81210f361f8411d85e3030e061416288b500ee1dc2162c6ad26be0c34366423b876e0f141e3888d0aae2494458892103063484a2940579086149401784a7078a0f1c28485e3111a155c492880112420e5c367935f0f7a514c16285c701f6015c135823b02421e843e945e387820f0c1e3898b2a3e0fec20091d08233129c1e083c3078e245450682050eb2224c4b78525267a215c3d387eb111e0464280850b132a0d5c9af8c732a3e178c4868163108a0fec8e845e391261d64102835718e6547c4868163005e16946924119878a0f1c08c817f02fa27ec44689ae823324541028a0d0eb225bc292933d10ae223c3f587a7094e0f041e183c71b66046428084dd0a1626541ab935f18e6547c2f1890d0cc60fec200868d23a2369c4414db3840a1d642929315267925be48a8893141a08141ef83c107860f1c26d8117027224fc70588570f4e058c1ab95ab1329224e1e183c7028605044b743df8cfa0f7c48a8a0d040a1d6444984cf1c4e27ec6d9933d0a5227626d9c857111e420c486489387be283448a867d127e133c3ac82050ad20f0c1e38fc912fa0e6c6d98893121a0d5c4ca850b13de050c705885320ee2c5c06a88eca0ef0e6c4fd940702ee23b406a87829c171d64102933d0a8227626d9c75907860f1442d890b28ca27ec2308c22921b1d641e183c70d9a36cc356896e87bf382c26783de90030f0c1e386ab0d5a41da1efc67d07be0f0c1e283c71266501c28d81eb0e82117a1efc8010f0e0f141e383df0dae1b6c36c851b06fa268a400c3c5078e082c98f940b10aa217c36b86d910ea203428d88011219382e33e84cf1c4e382c88b931f1fe9445e713875310aa217c43a880d222e08147fa8801aab620044fb51179c4e243436c86fea1070d747fac3890f0d1bee37d88549c1714ac29f89ca87bf0f7ca05820511dd379e3b08755140d35161cd8a16991f189450bcfc912ed266606a8998925b24b42ad89d89387238c05c89ce937b382c0d2846108d6477c4e948018db21d5437f478585ee02dc4004393807e16d421283930f0926ee2da950c8fcf16c433188a10fce222464746c58d6e0d12244c56d0ad612221b1c6c506c526de503853313e526d66de878693671d4c90349999f9225c24bdcfc912f525be4ca850b13dd24a623091de91c314942a1852b210509663029266831709640c548d387320e6c4b5402b8056117a3c3c9bb142e270c494863f136e1e1c0588fc9136a26f44b788d3004e007c01280171c1614a447049298f0e) (ReplayFast.packedGroup 6 0x82c97441878a4a389c70b402b830e0eb40d5893f078a0f1c3cf8057005613e20c3c3ad140e0eb44fd8187035624fc1ef816300ae2794293846510a61fdc1b68fc9052625f2232c759034e15ba1efc3c5078e1b5c36e879f13f506ae1d6846d0db6119423686db075a067402b847d0aca14242cd858b0d4a058c0d5846d02c61d3c36d817d00ae277c0ff8c65240e181405883de83571d3c1e083c5078e1a0c913924523f21bfc21484b10356228a236c3ad08fa27ec36e846c8a1314242a5854713c914264ec8549138d11f61d6805707860f1c162446d804a005c0ce80c507be18140be83ad02c6015c232847d13be281c47185470e9e1a0c236447d82fa1d640ff89f118ca23b2232c16300ae273c4ec89c703fe4ba21efc057075a06742b3816307820f141ef8dcd113e07fc97489d8875b0eb431f8525078e15640b18465126e22fc3ac8209267a217c40687590a1111960b1846508fa273c46a8759261a217c406850987164dbc3c3447d82c611f43ad82fe88fb0e2c3c383ad0c7e149465581770f0a330c4714465875a32ac0bb816300ae277c4e38cd711ad0ebe8f0842b23e90eb60b183ad13e6272c46f84091f9225d21d6c3ad075e0bfa208c6ad0a111026235820914a202ec42c815714010ebe02b83af1f92375498243af8a4e35d21d6c05713be3f244bb802506ca165c15289cf0782005c47183cb018e02ec9b942e988fa551a162ce5d0231058e4748a0313aa11ac02b89e30a7208242b8885902ae02ec500897a82330f141e38523138a146a07cd2ff282903de92191f7095e493a02bc05705fe03dc50181630ec2562c42f880d04161e2417b88e881ef03dc2798119075e015c20488da81ef046402b85010822119407c83ad08c2519442b888f0fd6217c102876507860f1c28587590ad21bc4253807702820d5c3f782e904320164017935f2a3e0d5c1e183c70a160edc7e48f8b0c5a00ac46980cf03e61d2c35387bd0d9a03dc33185a50d1a220c3f0877103060b121d6c11907860f1c280850b0822119407c84610eb250fc4658f8b130e033c05d950481f304641e183c70a02142c45d80f911f214241d688f28a13179c1aa939c875b0f0c1e385010a16007c00b80890b260eb2232c4110b16165c1e083c318b6457a208c3c3078e14041e2847900a100ae1e183c5078e1cfc3a0802a85d3081499a4119875e015c4f484f3121e0f0c1e3850b131a0d5c0a082e913e6238c10081190f4a475208cc8e3023215ac6a28783030e0e144d343df87820f1444f89ce875f015c1ef88e308220ba44f983af0a4a156c49b89cf017e05fc0fd8fc912ee28043c887b128fd1046494847313fd0f7e1ef847108c623521efc3df00ae10263ac946910be20341c5878705ee1f5a1efc05705d2237c1d785250ab622fc6dd88d4875f015ca7e83c1078e1a8409a84da861b1d6448542ff87161e1a174c5550c7d08761f98fe283a354fca7141a7925211bc505416388e223a207cc59b0b16165c2c983c3078e1aac35689090a1623e202bc0f902c6015c7e481a724b6082c3a983c107860ebc8af936d1015069e6ea8753075e202c42d89292b15015e0b1805701f2069c3c394811f920e241be821d03a211c449c897913520a4c3ff421d91ca0746237952710aa216443a887b0ea6182c55c891d12da150c38041a78f0e52047e481ff07120df448e8939124a11bc423416381f2058c10581ff0f0e0e2449f4163843a24fc7fa8a0d01f2058c50585e511da19240e8416380ae087449f820d141a13cc4f786ab01f21d6409a816312524f6c2bb835110b223b44ca815710d601c41744163843a24fc02b84f313de283407c83c107860bfc33e816315561184987416380ae083407c8a0d0eb2069c09a859706a223b4494899528d221ac42c807102ae203c1c1816312f90bfe10e80f9141a015c09a858b004a165c1e08017078a0f1c26d8525125a187c9e586c711da031c97780bb1f46109c7c6421d80ae13cc4f78a0d01f20f041e182ff043a17945558a0b08c252049ea878685ff03e4506875900ae04d418688ed28d2216442f887b101a0f7c1a889951bfe282c17f80711f16079443543df9f921e1c4be948128f6282a1d6cfc92b050c363ac85e50d8e282ca40878705fe0f041e1807108020fec57091d9099e37cca03904085ff23b4a34885902ae24a4174c80f03a33f244be41a7834e283402b84f313de1aac07c8969026a179c10e835b0f0e08440e8421d8d564e7447641d192d2179c00f801711da022c9ce886b06aa26520d3c0f900ae13cc09a81d1041a069c10e895712ca256c35586d90ea615a400f801707860f1404588c310d651a44a3885310be0e64431880d0c464dbc22f878703de41ba10ec1a700ae04d410e89f70a560e243c393cb041a007c00b834d1322022c435421d80ae179c10e835b1fe908760ce813502ba129c1c4821d0f0d08ee2308e28843b082c1e083c3078e46a48e08fff08c203f400293db08221e6c3548da683a303e402b81d1123224ec40084f312621d4c09a83c1078e179c11d8fc90f0e0874991887910fe21dc447885b0fee1b2c367867d06aa136c490852526220df42b98305124a072ca36423b8bce082c1ad82ff082224a449c421d92323f243c3891d042208747588938843b11bc17441d18782015c09a83c709e6)) (q (ReplayFast.packedGroup 6 0x281c10581a726e103de01382c503b203dc47141d9804e03e46f3936f1016216ca3581d881f303e401382c511c62354105846326e103e6015834901f201c41868a81002e0094063858b0b2e0f041e2861b06cb11e47d5434981f2005c01280c7058a0f041e2807119360c360138207058a273c4cc847125e651aa07cc2c51ba1009e01587871b7a0c3401389110f0e22ec2398fc911ea03e447e8903108e23bc1c6891481f30c3401389110f0e22ec2398fc911ea035431282c501f20dfc48a92d111dd0c363c382c5003e0f0400b83c32902022475142c5804e00ac1628fc90f0e36f445d82e111e90b167e48dd4854b26d4015423b8ed21b520d5c6070309061e84484fa830b1d8cab64177816e01461498f3e804f01440ae801f002e02240138fc926464c9472f80250b2e0a9400f801702ba02244a588c3128601f414982e11d15009e7e4802b004e1adc00f801702ba02241e083c31d460a3c1938dd50daa1dac3c34077a6d6320a02ec4012235009e01280510b2e0a9400f801702ba02242cd80270782164c1e1831704aa01743c38077030a233c463829302ee061c19890bd07ea42fa0c3c3c1078644141fa9102830b014402e878700ee00ac00f859304aa009c2cd8317002e05740448025030e57ec03e891d018606120c3c05100ba1e1c03b801f0b260954013859b062e005c0ae808900fa061a0d2cf4106623cb20c3c02b0ed600942cb82a502ee4b94012801701860a4c4928185816e38b41988e3282ef3a341988e7880ef007c0128597054a005c0ae8089130201dc465896b02ee24840618293016e38ba0bbc58b0b2e0e3410789951d6218644c782930c163a6202ec01f002e057404483c107860d3c03b88cb12d6017411d880e80bb055c42c946b13190146028834f00ba232c7e4896b131a1d8403b847129110466310880e80bb00ac02e805106b20f141e18651061e07bc3628177047e117c015865103d20c3c0128597023105de0158651027a0e141e38395078a22344ad89690eaa258458b838312310176028834f1f9201720b1c7690277356436a405d80ba033c01580250b2e0f0c1e28651061e07a422f81198e824e0207bc8e1260901764b580d51195015e35b834880a30df43c3402b80a200ac4ce83850232058c07b8051139e017402b805100560f141e3899d111a272a02bc1190a7614142cd858b00ae1a941e083c30aba4d6a08cc05100ae271a07bc68300bb2764028c05d1252014202ec05d00ae03dc29281190c7e061207bc02b078a0f1c07b888d134e04ec1e383c5111a00ac2ac892503fe32ac0bb81630eb215bc42a87b1078e0f144468925017e06a209dc3c701ee015c1e182c481ef0174015805701ee269c1e5813b175e00941e08017070e24dc06289c32a5504ee02e816300ae166c2c583c10d4a1574a228a0681ef015c07b855d0b1600942cb83c1002e0f1430f80c7113d03de1c28fc90056058c467840912d901460158057078a0f1c07b89a9111a04ec4f5847907860f141e38050827703dc4ff875d027601741e383c5005626a444689f50a5e058c0d2818708c215bc42b883d0979061e0b1805d01ee00ac4d483c7078a22344fa852f0276069402b83c1030e47bc8ee91e723e6157438d842123e1061e0b1805d01ee00ac4d4813b034a015c2cd858b030e0e1435241a58d060e1c5054187878a0f1c910841d246504ee07b89ff01ee0f1c1e2802b135222344fa893902fe0174297816300ae00941e080170eb2157c7e48979018a239409d80b91f0e12c44de41858a1215140c3893e82770f041e283c7243e47bc2148fae81ef0174015858b0b2e04ec1b680f7030a18fc4d1852f06190616292836d02760174015816307820f1c38f92b7034a06ac1c683650f0e269c0c283511a61069608b81630eae00ac1e385591956269c492817708d2069405c88ce86db04ec1c2836d078e0f1444680570ab90db602e858b0b2e0db4186c61b06190db61e383c5111a04621b2c4dd00ae04bc27e430d87820f140e5d17f106e45920d5c0570abd06161e183c71342142c4c0413b805603dc17c82e31f921e1c1c0896c823314e429789f281ef017402b859b0b160f141e386a50cae04644468e170aba18341e083c701ed04662cd858b00ae1a940b1875700ba00ac1e083c5134e26bc29f86830c1248ac8ff924f030a157436b811880bb058c0d5875b00ae0f1c1e2802b133e22344ed805d125e05fc29a80bf0276277a02ec05700ba27940158387133d06ae02b805d13ca00ac4cf80f987021e1a02ec0570056267c0b1874f0c1e0f1c1e2888d13b614cc4ef805d01f20c3202ec0570056267c1c1892e8057015c0d5802b02c61d3c0e5805d13be14fc30789df125e3fd40eac70125fe4c7a0c2c53f083a109c37d8b5080bb072c015859b0b16015c1d686a506ca058c013801f004a165c1db83c10b260f0c1e283c70d0615141ef83171f920a9412a805d02c600ac0e5854507be06143c38057075a0e242b3418586da06143a7836d2ace07544c643d1a5de4c248f2842f1f190176913924523f2484c8ca912921de199c08383d107a6173c2f9805c87bf0f0c1e3850b00ae13e20e5c3df0356058c015893700ae24bc341903d0e9e1b6c23292e90dfe072c44d446583563f24149891c87bf015c0b1802b138e273c7fa836d8db6) (q (ReplayFast.packedGroup 6 0xcdc85d47df876e0a4c3ef87fd114b0b2439693ac86cf0edc1cd82250442088c1b390b90ffa0cd60ef833522010eb6378821f04463e441d6489b816e509a1e3c01d002a229444d8087078e0f4a44dc651076e089411082230d9a251444d89170706252414990b721e60cc487a489b8d9a251445289670ca223041db8225004608841118015033a02dc061889b06fa25241498f411e5a0cc47a148a58ca223041db8023044600541c2838f1292030c0bb891691471dfc3e595a091370674378894f0722241c07c8958912f0edc460823311910f1e1e388c100fa23c2449c44322ad21fe1f78e2890f311ac29f936090ef082407748638b320f12430c0bb13ad216e17083b680db01b4762484783120722421c0ad0c020a822e8c0e10051054e10492e8825b17440964017802e054a41ec01718d120de00b8d1c8d2f005c34b463d802e18f2418c0172811070e00b81c28093005c0244801802e436a0c4c01703111fbe00b95f88fd3005caff4125802e04923e0c017272d1ef600b8cb08f53005cabf47a5802e517a3cfc017112d1e6600b8e108f0f005c93c4785802e4ec23c1c01725d51d7600b93e68eaf005c9944751802e4c4a3a7c01724d91c9600b926e845f005c1174705802e49da014c0170051167e00b859e8e0754d45ec46ff8dfe0a9c7a446ffa09a0aa479046dd8dba498a167c2cf20a51b7615982b51f811b3e11282210d891b36112822126211b2e15782b91e591aa678982b120711a9e86182ad1e751a0e10f8223208d07b60f6874a8adf07fc2b7468183fe26ca177c75105dd0e4e25483928697082c1a545498a923b2a33fc0711d35159690e8564839b18bc578410f821e0732335c5b1155119762da865c8ccb16a46eb465789a652da23bc20b08ed19060a886408ca33db41db44198c621062324c00319f9190e0018d7e8c7f000c6e1462780063262306c0031c09181e0018e028be7000c6ce45e38006358a2e7c0031a55166e0018cd28b2f000c7034593800637ba2c5c0031c0115ce00b82c1076e4c9a005c035001515be3a98c6485df0bbc9e443a5874a2a8a2b2c5fd1fbd156e3a9891a8ab319b4564455588e24a622a4c27325c114be0fc92ba8a130d3c3f444df8eb64dda25ec21f0446411223fc99702fa249a23ec3b705be0b84468446d831e155c09844658a6a275a172c2e503fa4eda210c923016e2332204c7530aed0f4e7c8859907a50f7e3aa936e876f0b6c1db425fa1ba472c12f907887a7087c1118076878f01fc04088b885b7038c31c82da878b087c33543c388e257821e0c4e907dd0ede10f8221076e0a244a04237868a0d0c39c8236876f087c110818a876304d419643ad8b3243f207cc19901f10e663ad9368872f1c14392870282330464a35439589c631ea1c0c03d0b624b7a1b6c6d10da61d2a17fc0a3271505b6a7b816d00c2017c94742eb8c9a193c33442e998f633149c242c3896e12c48df41d98c5e20c20d3c5b50b4e419a0b1c6b30bb5051e023808a820b07fc0fe81fb14ed03e611282230dda0dea07bc1fd03f62342075c1ff0a8211ac05c80ea80f3148c28e86e30acd00ae0ac86c129d5009e7ac914d088245a200bc105002e0b8c17d8fc9118d00961fd9198803f1da4998401780f2009c1e183c1005646a4230801f004a005c47280f90f0e57ec0618939016e3dec1f98f7080f300ac03c80f70de208ec3a2802b0ed2162c2cb933e80f300ac34f801f00f227841e589d281f3009c9ea89fe80f300ac36980f70de201e407c858b0b2e187c9988677064e2ea207bcfc9028e03dc505414785fe3f240ec4105804e0f0c1e095d281ef009c1e183c11f16079475881a70f0d007e7e480250b2e0a8401383c1003e0f0c8cc91a301ee0feca7b8eb481ef0f0403c8027221203e400f859304aa43541e1919923460fec75a810501ee007c015801712e613dc0444105804e0f041e38901064e0a2207bc2c32ba501e60a380f900f2041407b801f0b26094c46582f1004e00ac7e48787118e36f411993011cfd051e00b801f0116041401383c107860bccacf410580f203e44b18947118624a40158105028e23cc1c08960828f009c0a0941b04021ea40ab80f1019e3e2a082c027020a23cc0a0941b04021e9c42b8961004e4ccca8e857112d21e1c292838d0c7e41f448c4105805636f4175878680f303e4015816309ea13dc1b68963128e255c4aa8961028e1abc2b683991166009c1db83c5078e230c03c8075041211c47e48f8b1286033c0f589530a7215c442b885310aa20fc3f5878310ea138426f82e9067604142e7847f12b622342918cab12961b5c4b481830ea60e5c3bf929d0c4e1f021c0c9b5004e0a921b6c0f9003e164c12983c300e2009c1e0836d04c6567a1b6c02707820f0c86b83f521a9058e1b6816311e50bae7e482ea86db020403e88c2869320241d542a58ec2577a0b1c07f117503e607c802b0d6e0f0c1e3850b02c60a9407c89110406009c4ff87611f9225e416f83b11016216c2bb847111c90c3677a8eb6858b0fd420091ac854b00ac3c3876b1f920a94991823700ad0a9601587871a5a1e1c01582a50ed61adcac442a581f2007c00b808881f300ac57280f900560a949c681d9804e0f041e181a79baa574a07ccfc9264503de00f83c1002e0f0c0458ea2804f03e401382c501ee) (ReplayFast.packedGroup 6 0x427c20190b0836706f40d981f491672a1417c8a70906f1d1439d8b4f118a17d4abe86970da91c4676a92cc8c330e8c2db88370e2218620adc15b03e914262848a66916316dcac342eb8b6e0bac30f48af841a1fd23f2cc6f147d0bae30a876505d61c1c3f248a98b72187a388c7110cd1228e0269336912f100c84f486394e20b7c529486182d62e8a42dc0e92a51202694580c68fcb4bec2cf47e397a64cb43efc16b03e91f5e3b286528fa706240fa47b78f6e3ca42d18f268f6f16a42d78fbc8f63012428f47918386146a079cc0315a203ca3c7c5b321191dfe7e18efd05723fc237fd38f01621bfc83082ad21f11b3e367877f1f2a0ab488e477f855e0ae47a3472781fa068401a83670f360482367cf1d21160ac482546cd832a064401446af869e0d745fb44239eaa453c211914c8d2708b430f468388e20a9232fc1e5273119461d0814d03e91786a3292bf2b9d14c61d1814f041a04943fa8175010a0622296c127026615ca293c76b08ca1a7c20984fa8a2f16e441e40238cc2008a289c03503424a7a25ec045168d12160d781f488ff11fc242902d096a4022242c4a90956404223fd029206511f634a883688cb1adc36a44379c963b8473144218cea4e9a12ecb3f04b90f4e1b7830f0bc10f1e331833125664a2444243ad80a635021d5c4cd0f7d0e6e007825086cf20744198c6a86934a8440887e101f6198c95985b125420cd440b835729d90cde54c82f317350cd6950803d0fc50cce4dd85b5273e5482185c35b29e10b9e1a78bf485cb2e242958b808593010406382c78032022a15ec287187a31142988c32850f0a1c29d8527187d0a1e61c852b1861097612c8b350a562cb212cc52d0a8630fa119c71d0c3908562dc861a83f719ec2cf41a3801e34320c1c5130a2d060613a82731db905de3a990a0827b39b411f956f045608b43208783106103e6357954681ef14fc24240e98d3a1a4c2cf40d7824655ac3a840c38376024205ecc49011d01460b08492804703f425883e8803b03a402883b701ae0b9c10f80230442088c00a801d06fa0e2449180c3084203e4a16401d817a00740588862803b00740748051076e035c173821f00460884111801501ee0e0c0618f1701f33cbc12d81d081ef0edc110899711f61b3421b897e803b014406b80bd04ae007400a815d00f6021c1e940e980a20edc06b82e7043e08841118293216e411412d90f481af035c05e88eb00a2095c32883b7043e008c11180150526233407c838306fa237445e80c311a21b6429b825905c9035e02882570ca2007410f82210446005409e40bd80a2095c32880bd00a2095c1db801d043e08841118015070a0e3c4918293216e4114119825d01d2247a05ec05104ae087c0118221002a06741c583850ca2030c07b80bd02fa11fc466842101ae50b4797815704b60d2205ec05104ae0edc00e821f0442088c00a83850ca202f44668293027b42dc822889704ba03a636680871d1502f61c58385017a1e5c011819d002a030c02882570ca20edc111817701af0edc06a8023033a0054061805104ae194410f8221084250b4454825d1e5d02f6011819d002a030c02882570ca20edc10f8221101602f406a942d016e1f7c797899704b60eaa05ec80b0ffa014412b8651076e234406b88cc80a30edc1d6805111d60e2c1c2838f11a2233445e81fd02fa11f405e87fd1016035e9a693ac817b01441d688eb070a233411282210f6e210406b80bd060e041c4648bfd0d9a1b3c46c88b928c6239a06bc051075a23ac1c5847d076e0e144668293044a088c87940bd842a01441d688eb071e22f4111821f044a22bc011801501860e2c46881fd076e0e14466829302fa03a406c80d7027a02f43bf87e50fa61dc43e282210302060ca6b82290af60c2c0d18f7d0662430a0d1c051075a23ac1c5847d076e0e14466829304461c7487f418380a20eb4475838b08fa0edc1c288cd052612f20c0c21f0442088c30282b920721a0c198865f047904f678a8f410346045c01d80fb2b9a1dc47a687c52b4103a602883ad11d60e3c45e8385119a05f41c5847d0fbe0edc14988d103fa0e6c1128221044603a4464813d2172355c19a413d876e0e6c1108223027a0ccc0ef413d8442088c6a183311ab503a602883ad11d60e3c45e8385119a05f41c5847d0fbe23440fe83b7073608941108bfd0686236409e856d03bd01461db80d500460054074838b070a0e3c061818100a2060c49584672765060e1c7876112690146074838b070a0e3c01180150186060442d83b7016e01440c1880b0f2e406c233899a83071f5c4d24051816e03a41c78023002a030c42d83b7044601420c0c18110b60edc06a839b044a0884111847f124e265c05b82930fbe32ec7a08f2d03be0cdc09e83431305060610381fb124d03a61d680e9040e07ec4e08389127903a61d6885b078e03a44d680f9070624f41db80d5030222a40388286830327e449e817f016e1e443d88465035103a61d6885b076e0354149836702fa060c0c0893d07122704074878f02ae1f7440482c90e4e4dba074c38913820edc14988b710b6035410a8a050fae200c40287dd0fb20b1c43082bd01d20aec018805911450d9e1db829301aa1f7c1b3856914090d9e1db839b044a08840ef813d06ce0d0c4c943678442088c1b383338666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4320a4cf971f1a0fd4722410da806030c08692dd0e6e1ce4108837d25e20b3c115832705820edc1168319050a090c12082cd0f3e0a6c2cf87250cf50436061837d021a0a349d180bc821b0b3c1ee82cd059e030c1be92f1064e04343b59089124d0436166824104860b3c061837d25e20c9c16083b7045a22dc1c5832510fa0e8c0868021053602a42cf81490a05056e77c840124a105260a488bf09b5052633a848d0766056a086c2cd0482090c16780c306fa08ac16083b7045a22dc1c58319064a21f41d194190f520a8c2ca810d029251242b14509a06a403c2008e5a86cb236c15b8ec282930c9c19293e4821b043408881f5022a0ecc549874a81e7012c99b40c38dba0b3c16083b7064a0c64116822b116e030c1c2838f25e203cc142943510620b6446981ef022a33a40a440f381860e1497882c1076e0b3c09e822d116e08ac36e828d0462090c166822f01e60d94279892686cb0b3c36e822d0456030c1c78091070a4bc493e814881e70e3c048838525e20c9c19283a301e60d9439184cd02910d963b1850882930d9441b40f381222a2c079871902921d2c3b784e50cea50f497a476f81222a2c463927d0edd03ce39188b90ec603ca3b7ce57120205843b782b7201e40ac25790368edf3c0478884af1e111c961ca92848d5f1c643a542f98d5e0be224fc1150f510be61ab8be481870b3c0618131850a500a061c2c1076e04f41468231018604c424f850909e60be224fc4f105f3133463d872482630b3c16083b7051a0b3406182f9027a0c9c19286dd29522a2c0988ae10e4a31ec1ca849e8e4b11e4714449f859a090418c832505820edc298814f0722045414b87a882630e8c4638131072a052424f9284829306fc10941319cae240403e81611166182c80784012069030e167828d0482090c16083b7027a08b445b822b06320c9436e83a305f21c9457080c3117604c427984f707221dbc14b81490f5122ee1928ae1051a0c9c115831929522a2c48d80ad0f521c1408a83951206238c45d853b056e4d6c25d8f8681870b041db8ed501861e7a392c2cf051a08c416083b7027a08ac11686dd0a121c94491838325e249ec48d4725859e0b041db828d059a090411688b704560e8c76a809101860e0c39292f1124f31ec942491986ea06c41c842f992320bdc17c8a9c92470b341208243064e08b418c82c1076e0e8c1c8821305320a5c1ba837703ea167c3f487a9021a19ea0a4c0210292506408a874b0cea1b0a45cc8b9056e3dfc77f84b91ef1247e48f8922924b38fc1548e9492473f741548f0c92433dbc1549108923f289436382a91e21247688682a91ef5245e77f82a91fb522ee45d900d1cb20fd480c48bb917610041f98e52917739441fd90048dbb4d0416785bb0b051aee35f86bb0b3d0b3e36e82ce8fbf4bc42988d5d25091c4616083b707460a5c1ba870503e91b761be95f68387070c30cc0490a410b3e30c828f0dba1c448298289048608fc12082cf059a0b041db83a30fbe02140b8816b02e607d4054941900520db4a7447df87464cb404494190026010c1b68917065a1c7e1518595062d1c4614783a30082511c14482410e2206eca9d80e30fbd1c4616083b7117630aa36ec28f0c320b041db83a315361c4492990530512513411f8241059a03cc36380850dba52440b5817303ea0dd40c4839125e21c7c48dc89f106d1c464628711051d246653e82fb1859240e61282f91205245e16083b706de0a64074832c922b161c1c18dec8c6f399c15a88e28c330a24120823f04860b041db8637051e18649a0490781d21fb62fb836c8c330b041db85fb059a186448889070fd9244699680891a6a010ca704907870a1c5c1d188fd059a34d40b38021143a57323f6c2c1076e0e8c2fd88fd059a51e430c81670b121eae19683d3062e008469a45099536231c0798509120e543ca29814114f21fb43d5941a921f313c16a490d8bf6167a485d3d10a01242682882a91e4d241e53082fb17d9240e17d8a768a130bdc17c850891ff2a7c54b8c95146923f61ba80a91a6923ee38687170e9523e602280cd169e20c447ac01b011523ce951850091e32e941708a6091df0d5c56e452d83ca07bc29681748c6718cc8ce48ed9c6a3dbc1fa8f7091d7545428048e997a61f7a473cbad069e2b123a4c73d0e92194a1a0c01906812396664812091c748548eb8ed107e63b62318c22d299a31ec03792a30d821ef43188e2306221ea202ece7311c6017474948e387e60fd474b434184622fa4116834118ea1d2c36fc61f0dbe167a470c0d711890d061188be90f5209541a0928a91bf1da4074816f8fd21b520b4c16902de07d246ed5411ee9236eadc8f7a91b32a4c08a48d797b62c745d9856f17a923560be86808ab728cc5378a95153a156c52d48b394ce0d3c53c483791660bdc17d8c108c6f18dc41b48d3a7ae5072468cbf106ae2b8a073d54101ce39043638e44919f16eca3c48cd85ee0bcc05b8b048d231d943298b4f118a1d44348952891971b1c7a748c98d8e3eea463c8c705f254ba463ca1905f62b7a079c0f305f65352461d4d506ba0d5c1708ba4918308c45f48673067e31d42cf486390c60bdc1708bb4917f158c2b381c32ab122f603c855e91772d3c45b48b9a39a472425c9000916f2314ab587829003006c40048b59cea) (ReplayFast.packedGroup 6 0x51c15ad34505330adc15a8298831b030c07383ed02f60d9403993310eca4bf498c858505e20ddca46860f26890566061808f01cf0d9403993310eca1ce415f80e7029a55740a4c39106de4e42073c2bf06ca01cc99887390c5e4fac0618377057e0d9403993310eca0bc40bd865507460b3407392d90292111c63d889f02b2063431bc39104fb159c2b184bf111906360df818c81cf0afc061836500e64cc43b282f106ee183c0bd865508c2494c32d827d0292039c6518c7a829318bca1193310ed21cdc06183a3066e054c96c950907ce1404710802b02921be473442bf82f60d9403993310ed218bc06182bf072e0d9403993310eca030c3b4817b0c6e4b6417891ed11c6054c307910f11d90bc639282f105e629f231bc0c300e605ec222c64b066d0e5e29682d886ef35943f2417b81420ddc966817b029a5574064437786ca01cc998876512320284966817b019206eca01836500e64cc43b483a3059a51040fa417ba806030c0398377114605ea1bbd44f122a4b0a1b2c0c3114d06360c681f525e206d444f4337a4a6196c0a983fb2a120ad478e42bf9132513496c836482f747b431b41798d6e06120a9c2b3056e238c96c9253157a196a075c6c10a01036e50882fb156d021e3ef8a1080e717ec0618073070a1c5c386838b1a6a006445382c1076e0e8c31786150e32580a039c5fb0522030c1d1861d0c3e340c31785bb0b6e01cc1be83890eda4ee469a960325ba118400880192c12021c2328ee11d6207dc06d80eb148a2c3c5c18c6316d103ae07580f726fe02ec36b86db0e962c0c19f815281ef2c1c3ff8b6681d7289c3ff8a3a81b72c545b78a4b066e2e245d0817d19ad01ce681861d11fa030c03980eb0706083469a80db0ca25822075c07302ba17ec30f85b70b761684302829101860e441b780eb08c203dc17882f314fa28ac538817914ed03de3928c7101ee0bdc5138a3f02f302fc0a9d53d27d903de3a98b71147a2c142a589f1119a3f1c0bc93ed10aa1f644178875057e11141cb84bb293103ae1c8836f00e617ec30f85b70b76168430e862f018619643a687390ed24e4407582f105e629f45158a7718ce29840828355292e0ec453940eb82ba1c9463880eb05ee289c6338a3906a254b2075c0c916e228f45828b7b08d627c4466954102f23c849f68153293101ce30280c300e60e0c9ff846101ce0bc41798a6d143229f45388a770db6081451840e78e4a31c407382f708ee28fca1d8a3a81cf2dc451e8b650a7e0824a2b40738186023c2fd861f0b763b8430e80e70c9e11841c883770bf6187c2dd85a10c5e181414880c30e4a31c4064875301ee2dc451e8951129a2c1455789f1119a3f1c0e9817902f64fb442a80eb24aa1f640398771255e0afa07bc2f70f72284451f911101ee1f7e1a78a3881cf17ec30f85b70b76187431780c30cb21da404780c31dc2032463887b9147a2abc5bd88cd01ce54c23dcc2f718ce289c5088a0f147d1eae1a78b628edf4bec129472596fa0bdc5254723948a0bec5cb471f8e3e02dc522929714851c7e9f687b88e331d2c97d86bb04a50a6614c8f1a8e233e047c483fb1c6d1c06a9c90488cf73c74154904a8ae312dc23f449b88fe12ec56940c381864d0224ad513054e24244158e2a83f708242b8885710aa20fc43a876f0ea61c045ef80f9180d07569dd81d510ae20fc54880f914d504c62fb86e90b3d030e06181310eca4cc42fd83a311fa07ec24a960324ca34d412088e91a6a00440444495870a04c2246c00f100104c6061862f02620fc40fd837d1a6a2f4c75843b3a7a21af42cf413583a603aa098c1fb026204d20b3ca7315121c949ea413583f604d4041808505120b3416083b702ce0e0c3ef4167859a0e440b98710826b030c09a81fb02ce500c061862f0cee140c0fd932d0caa11847368071048609041668089289a004c021804729aa0bdc1d9832d0d2a1a8c65a8bef113e303c56c8be5287e304a1d9c3d30e3d059e31783a32a7630ac48c81bb25c504d673681fb018618bc0b383b3010604d41448243059a12321d9c1fb02ce500c12082c1076e090c166847d1221059e47e8e6d03f6030c31783a30766020c1448243059a059c246c5f10b1216dc3d543b383f64cb4a0c80c30c5e0e8c1f342999e3a0fcc7934187830e140a14bc8d1185d07ee061828f03f60e2c317871907e107ee06181fb0eca4cc414782970b760b041db862f07461c341928385051a197c9788243107a4f4449342978eca4cc42dd85fb05820edc31783a30e1a1d2c3f48385051a4994121890b1079054e10481530e562f820fdc0c30e464cc439b8739051e12340fd832506320c9c146865f0486090414b92f107220eccaae4297845a0b041db8299052e167c3d4867b093612523b7cbf101f23082392c72514e5125624a84f88e4b2a341a88a62891b18bc16083b70cee16ec2fd87e9064e08ea0fdc0c30e464cc439b8739051e0b041db832504560c9c146824304820b341ee81fb25e20e4494281890c5e0e8c1f38395091a136a0fdc327045a0c6416083b7053207ec1d18383052e084ca1e87a88e470a3c38cc5bb0be11b765f588ef184d12361d181bf03ea0ecea429284859f16e42f8429b840a2862071c67509b5030e16780c305820edc11688b701c60b5a086c05d0556238a061c0c30712)) (q (ReplayFast.packedGroup 6 0x118c2fc88dd0d0e0aa489186c7224902be04885bb050a015c32680af29023ac405e81e500ca039e30f85f908bd02be04880452c0a015c326864f06320a1407380f9010605ac98883190b760c94022801d1a06187c09885950bee17e41c88189021a117c05794bb093d04360f980dd0e9623643d440f9812201cc99680bd26ce0184032819106860432073c091008a581402b864d0c9e118418c85bb064a0c9c1428605003a01cc11d89fd0d8a422413287e90bf617e44318191054e020c0b5817301ce0bd41c8845f031203740e487a90a4a045423d80f905ee0b7c1d481d5149d03e60fd8a7d14c229d45a893df01f10a9e04880570476099405e829980be117a098cd030b3216ec2f8813101cd02be30f85f10bf202ba0d2d4a50349078e7fc91b71eea46bc39391b880474c7401141e1883a3e720d2c1a5054e0aa400041a59a260acc65c4149a0a60244ad7814880af01cc0f080571b7a37a202bc1e100e637a4afd876b01220b7402b828900c608dca4880731bd20e2c1be852709ce533414c405783c201cc6f483b503c657ec048932d05ba0a1402b82f30a5e0e2c1be831909ce0a7415b82ab03490b8e0738390846f4cac36a86b704a9078603981e1091a08dc6f4870325ba1d9c17180731bd20e241be832700e637a4108839d012205ac27389cd056e0aac24a88cb1e850b8e108839d012201cc829828902d627348e9837502a607d211bc0730e0615bc048932d1bd212340f082e3050a0bcc1ab852f063208da179c0731bd20e2c1c4837d053a532c27342e39bd2414c1be829c85bb024402080731bd2511c996953b073a2144971421f8dda2de20f0c0731bd20e2c0398de90c0a0e241be84e682930bec1bb83f3029106560ca81e107e63efc154912c83c344641548f8c832b3e5c154911e8323248448e83f31ee20aa488541498cf60a9c1598f46821b2afc4618a5c81cf0c641bd819503221ea2048c2e301ce007404887690c7a194c5a7862911bd024603982e301ce23141f88a37051a05249e7809107ba18c4086409180e60b8c07388c507e228dc0a4822b279e0a3432a884301220f7432d844d06c9024604880a107060a720d6c2f705c208245e094c71771052617180e70caa05243b48653051e078422581ac83c301cc17180e70caa34f4225833682930b8c0738073118a0fc41478a3681cf01cc10f8a370716039c2db8073043e28dc16e82e3073a0bcc30f864d0fd9039e16e82e300e6087c51b876d1a06039c2dd933907ba570c2f88149001e42241f740e79a060b7438780e703c216e493d937b001e13c41f741e1843e01cc1718a3705e6193438780e705ba1114681824f1cbe2d4c2308dbd0eda18141c4837d076a313c0fb81e121121b5482a82fb06ee061c1f7873f0d621004223801b062e0cb408b84d1124a148437b825d0e3e2c3a387c073043e52cc51b42dd85c601cc10f8a370eda0e7416e85b707124b7419380c90c3e039c63a84e90a010b7610f807305c628dc3b6839d258e083c68180c905ba16ec1ee95c30be2187c007814907830f0463a42dd80e6087c51b82e30eda4b1c10780c905ba0df49df8701a0aa0bec36381d08d7304b41f786b90ead1abe2a080bf2741196e22f8631a99a4a8c63d43778e020a9c1598f44868319d497a42fb92120a9c1598f4a843f0bec00e82e3051a08c45f4828f0b76087c3b2870d0c264bec46f88c50e961aec1ee8376843f0a3c11585bb051a08c45f482fb05c601cc1a0864f2c0a1a4c2f88c7502924f8410f94cc868301cc147822b0b760a3417d801d05c6035c46286590e721a4c2f883dd029201bca6684190f0d0bee147832705f654a446242fb85c635b4147804b051a00740398cf905f618c471442fb8c9e03246ee8d03018e06ec1a042f597760bdcaa642f38eda4ee483d8ac281cf039c16782f485c70bcc1c482f300e60e2c1be82e309ce183c30582fa8a5f54cc29742fb950a0b845e342e3a9860bec1718a5e8adf523c17d82e31425156e48f89168a5f299c1708baa89cf139c2ad82e111ad139e17d82e31452297c527856f14b1125624a8a571f79125615482b722551236a5982f2888b1dac23243ed80da0fba1d1d2590499087e10f93cf045a0a341a392a3048a091c35d83ef02b20d9415485fb00b90dde0398385051a53340ac836505524efc02e436591c60adc0ac42f59cce0acc0ac42f380e637a2178d2fb1d210afe26094a8856b1c3c35741539ad207940a9418d9dca12720bdc637113d054eab2858f1d21052602e82a902b1039e24a82b30552242433d83fb1cc101ce039934081bf184c3b286150e1a036e35d874a81870e8c16a82d700ce1dba039c0db01be039c6de88c5029201cc06183ed0116051c02080450569052600c848c81cf030c04780db81be036c0738c6d0636139a06dc0df00e6039c0a488c507e2037c07381490522030c06d8b9c82931dac696831d08c9036e1c58389173e2c4406d82f305ea2884aa2852f10a61fdc1be93c114dd039e07380730186052496c864b02a6056638888810802564a0a4c0c300e6111206dc0db0e462e7c588852f10a61fdc1be93c116d60bec51d40e7a966037e03980c305820edc1b293310e721d940bd80e702b2037c1668063031a052410686510312011415f40df8c5e030c16083b705b2037c47c82bf87da) (ReplayFast.packedGroup 6 0x455a20ec41d06b20d7c61348a396ee2e641ae8ab4910309c48dd47c1aaf61f02439c3dd051d1b7648986dc90c7152c5a18545166d0b9e1738ae890b72e348758b7290a3109c8d84845809207d241ecbe904ce0984644426397d235cc1318c8c81ef03dc5c446bd8d7a2aca41ccad9069a2b2a41bc359069a2b32417cb8327aa2dc2415cb2906aa2c7a400d4af2b751ffe8dd8c59227d1fbe5b28b5506a22db2376c6ed15c51eae3d58aba8a97151c2a58c528fdb14ec60a4757840a2b6237dc53f0df50dc6292825d06e214f238fc71f1c76109c721471f888210a476f449b95a6126c98b847e8a7b2ce4219853b0a7a2cd237dc75326162d42370c49718f20a522bac7530df615d20f0c71f25ce078234bc53f0a723072117c6150eca1d5c11793d08c7b321c3938c870eca1d24a3a863d149a1b8434b43b387661d2a3f2d25904a11f7e2808503098a142a2aec50f0ab91ee62dc861f24f61b8c00887328ecf04cc09380288e0f1c1c30f4737a9623352268c18909a11c9e3f786b303091c96314862b10b5093e118824f0e472fa497d471fa3d24b9c7c34719a1aa09ac75a471180ae5172387c4ad0e4d1c0e29485411619196e29f865a8e0316dc35246f786520a52024c04910e51bb65be835317e11ba670e885c802f1da462b80170b6e1b52366c63122f91b1655a8b77069e2d7a35ecb73069e2d6a20fc439083e10c47c146b99f0a0ab488946b19816564461946af861e4e42353c67b0cd22e0a348d121055a426a33dc67b160e14e4584467b8a7a366a334cb930a6a2c3a21bc43728b1196e2a58b0e8c633aa41fd915c8bb700f477d45238d7a176a290c5210a4612fc97a45f1a0d60ab487f45bd80ae457a2b7c0571eaa56fc82d455b96262c041a88b048a5f3aec273c4e708060ffc8d145278d4e410a273ceb507fa3b02157c2af05723d2a015c02b0a0113463668390893f16142c886a480a300bc028449585262d9a246c5ff0e95107657d8adc87a31da431e94750ca61b5431480e8879f16f493d43b59e4e0ac482843a9973656445be43778d3e52da1b2c057197a363415c8d1480bb056402e82b111c5033614f829d0b0e00440664337970656445b8433596c62df41a88ba085f7013475142f99ebe3d541f98f5685ef015c75142f5a0ce41741f9905a85c3529417042f38e1a17dc30f421d9fde08747f242e180ae354ca188cbc85bf108c21a841d1eb10b7687b8f550562455a15bc5a70b46455a155c05725550aa602b8afc854f015c0fdd0f52ac2451a0fbcad9182651cc60641f3807a3f0a0ead4db0386565c56c41c385f253620d6c35f06ae28e20d2c6bb272106562fb86ee832302dc46a416789760cd20a4c32d07a60e42071c66901c504c6276874a821b079c0f88174815302a415140f996d21b6c5cd40e78146117a072c1610239035e36087a4812320e4a4940738dd20dea02bc09100ae01cc5de40afa54e273202bc09100ae02bc06b874901c9035e0578d6d012202bc020944700e6035c07c40e58082032406381bb01ca4cb206bc0730122015c06b85bb015e039c4628041296a4f0c67c9447003a03240638d0310c606ec00c932d013a070c32888610e7a125c32c83cb08c204c41f9810d297213cc17a81ad02cd04c670984251bed04366f084251bb1039e020944701ce03e69668d03265a02745e986512b09039e3b48041288e0c9c36a8747259a4cb404e88e8815f015c057801d0d22015c057801d012201cc30a870d291a039c0d2810d01f223140a4806502f503e60488057015e1854a4680e7034a184c3868765003a1fa4098874a81cf024418c80af071601cc14280570c2a523400e87650e3a184c0b780f90106057462d846114ba23141c293bf10c60c9438687210de20bd4073844702f6125c63c8ccd084a336a0bdc7650d721d2a073c55b032a064407381d51c8e05ea0ead11505523e220bdc3cf108a2d140be86ae81cf3dac1549106815f015c0488073015e1d24073905302f619dc329873903aa05ac0b98289139a0dbc1ba939102a621820eac07301224cb428082a1053a163c1b78289254636b20bdc629130a3c0cab283750fc5039e02b80af0caa01cc1938a4d118a0fc452e80e7092a0754193807310c60f74223925f0d8e0f42073c09100ae19542308285008a0c9c52688c507e2194c39c807314ba0bd4073817302d61d2442189cd10c60f741c1817a83ab015c1938a4d118a0fc40398a5d092a0f740c8c1910d8e0652073c01d012201c4039932d157e1f049e2943f11e1035ea40801d050a16ec75880bd03ca019406b88e12771035e32680e6815f015c0488073015e035c09881230cb21cf408693b914ba024437f82fb07fa0ddca488700826318b402b40d7815e024403995af034a04340a480d70122015cad781a5026201cc086864d0c9e11843028d03297213a463a874b0c3e1b5c2db805700e61c0475881f7041e23fc1708bc917ae4dfc5ee41318c9e007414482650daa176463a80e881af024405780732b5e0694086814901ae297404880732b5e069408680570c9e340ca5c84e918ea187c2db870081af024403995af034a035c086d36711fa17ecab287e281af0244ad781a500ae193c0a4826518ea187c2db823a815f0f7403980af00ae16ec00e80d7118a4ee417a8a5d064e01cc43185f10c3e))) (q (q (ReplayFast.packedGroup 6 0x3243908711051a500c51b8e391d46443c2238c9a90730a348874637820a1d9409d43c1a21e24742358ef08033006469a4381a8ea4e121b7c0571ea50416388828d010e520406481050c9e500c51b8ea3088e0dbc41c863719350dbe6818e5f04c616ecae1861f001e0f02135c325064e0c641c04105810e520449d871108c20a340649475270a015c082826b180220ac1b780b70a86564453e488d947e24d42388b82905720ac1ad834d164520e65b88b83147e11c4ac847b596e22e0c583931b16fd14ee54180b7165d0416778855b123a0cd405b847102090dbe135853b07220dbc9888c01260a20ac05b8a6106aa29ea38cc53d1abe3112340cc1717f20d4462841058ab6247477881051136074c34046eda902021a370c60f0d190e061c088d68d771aec9c2430d8e0a4be210fc21f10862232162c6c70b4a0142012c025058a0c3235ec8b911fd1a765fd834f18351a6e1ab835d17cd125651f807d156106b635092ac82c71da409dc62d0ca5021e02b81ad0ed2021c35b9515027503de2db82f306d9021e0d6801d07a2021c074c01d0e4d021e07b81ad051a38e400e872507a21da432c8ea3088e113441c8d03290a021c844873d1226125464d4087803a06b41e887690da203a41938329010e1c643da86e081ef06b43b4801d0e4a196423083d1051a0e74afd837d0192243c627816321121b5435980f70d360c6419295c311b2003c1f7891f02b11a6e21b856f123e250a07bc37d07160a344008f53122e03da29dce8704d60ac449844fb889207d224ac1bf0c6d021e0d6801d0e4a19f434d869f064e397c14586c5010e1bb435e853b0412502c36b836c82c70074392869d0d3e0db42fb88df02c60fac27d40f79692125407b42e785ce303a2ffc3790bfd247e48b8b07016e28fa1c0c92504f20e0246bc92511ae099c48f4087810e28f21c0c2611c9239f41c08e88923f3abc74e83811c99105e02b893c835b24ec14685012a2a22641be841712824efc3b6839d07120e2c02b8ea309d231d4064861f0b7610dc2b781ad1286245c48f49439ebe1004718494192760a34280951512722262073c09d01cd24fe05d81d4852f1d4c14b493d9fe23f641588efc835b23fc5248a110eda548c0d6493b80ae38e2246d49d091a37b249cc62d07e10e961d28b1f154a0d5c5944937913a204440e85df2366100475c4025a346009475a493588ce118c5224933a9aa11c436e4931ab4a09fc13390c0925f2bfc1498b02925b24b4ac8958e925b2ed41498c04924f303cacd8c4290a324b4493843d10a124b68d291c9084a46d237dc60f0db61bea494c04b2969249e8d0842b233522e649383591171249e50c835b14452496492826104f23a02492cea104ce4322491c62f0f79248600783ee91f3157c1a080788f5738c41f28ea68ddb1bb447c87aa8ddf1bbc05f80bb145d1bbe59580b714fd17fe2ff86ee923f02dc583491d95b6292248cc9191c69246e8278f230562429a48ccf7b04ee3c6248bc0bf0176289a48ac63905a9244e1f7801929a20fba47fca1114920d7451e426b84d649ac13f82671e7119e66a892b90cf1105ea8a928d082e226238cc2e118e91a3e38c91a28d131d2c09686c28b5b169c2d691ca84d73dec71a826b1e6115ee347857b0d11191602b860b0c8914663cc8456883f244c1f741e183c2107c28c88fe92274b5c0964519887e14620dfc1bf036a07d2453c5f91bf51d1e0dd81b103e915c61c183168937229c9468a3688ff126c23f84b90ae11cf63a3873d0da924467f184a91fd5242e76b859515e9224e4858f551126454a485c90b087a10fc7b0490ba2fe11047ae48ef86de43f2013c8ef004d2426258833292071d8c36a4901970a11bc5c148d391a600f401c8efc91ff3e1421691da88d357142358469148d09b613d826d21391dbe888876e9103220483948fd87421adc63a4791807e1e4206dc3a101b523e61ac834d15a923c678b905b0852417a477c8ef27a63d82477c42711dd192e325943291df10bc7aa48d991b245548c28fef070244d23d5c7ab0dd923b66758d6f069312ec1a448e9a6824bc46a347878d6e1e1a35fc6bf270523861ee95d091bb0114ae848d984d2235e86290c91fae0e048684837aaae0cb22edc0390bb51e4601b803b1e01124624887908d7b1af441b8be706a6241246ad1491fc212ec89c483990722d62469cf55006a3f8a468c7230b3d23362ca89d0919745648b584291ec5231e89e8f53085244e228bc2db0a2d01462598050824b0834092483d80ae4aa20f0c46103c11ee62fc87b882a70b340a9483180ae564212cc54104b10e0625d83808f7b520c41846c18d821ef23a7c2db0e9d0aee02b82ba84c720f413144a3829a5572010c50d098e161c20d80210b12128a461c6150c2600742cf472384621c8a2bec2190af9124e2598492917f0c0ca72440588de10123c3d57b0f0d22ee26194ac8a970bf415244238a7a152c59b42df85be108c8b184291eb522e61af8a7a916f416c8ab82b91ea91dfe02b877e86170c2c5f38355183504662388118821f043c19642c780220b1a07bc0f7170522ce349828890734ad441c48a39852303c2a28c16883b1074451441f83c248647d3842923d1078620f81e08ae312b42b891f2886b10d47b093531eb510d621a914f088245ca21ac43b086a) (ReplayFast.packedGroup 6 0x10404540ab81561f8a440c44d0e8d216e1d9812c854b2d941528b6890a303bc43b868e902b29fc2388c328dcf0f641ed85851241174e6a389150c721b9c63d44a9902a0f52219c4330952174a422c289011d206e12b808f086d204e3b6933080e716ec03994ff121d0c568a18fe11ea644e4897888b229101ce2dd8315008a014c18c8385010e233c03943158b760c542fd95c3070a1a4a08fc5a707e60f5440d88130f461ddc08f85e9203a1b1c7fb43af908a0ebc1c28c46908b012c2dd88451daa031a422c62f2af90ebe02585bb1bba53fc1d7470b8eca4444385844482ef1d4c0bb875783ae50822edc66301f623922a5c3590a950d76100807d0eb60d74afe936884171e442ed42038416303c1018ae88417082c3ab483980ae009a417c05720051cbe25d83328c43188407646758cea0ecc2524335a99a0cd412a4697802623d2178cd4708be07ac0f281ef0e5e0bc2124c1eb0d2d08be124822e905702ec27d47ff9dd20f9471f46bfa0ca1afc8bf47f1a2b23abc20091848fdf1cc49ee47ed966211bc59747bd884a0cca3dac3b30a011c7e75283fb22b51afe15c8f5c8bff19cc2ff874a8ce3173411e44ed89da175433886c286870d0c35f9390825b04b41f7465d8e3e19723cfc46912011e763ff90e722e209a4865474f9ae623b46c8449986621f9a03cc49900f11c4e47b92a28e13066497841ed8e261c240f6471197e630dc1a88c0a8e1f1fc494d46eda3420b0c7fe46ebaa2a2b9427c46bb8d763e247de843d1f6d1aee35d91fb087e492a35dc443088247d235cc5c1291901de157807707f61b3a359d1c71d7e0fec8d545a388ee42c42d590b288ef16a42d285a321690ed6a3892f105461bac28d42afa3c60ed415791e2853711dc14d468f88ee1a3c1008a768d4f2e5c5c1860917351a5e0f78115073d1a3e23b829b15b919a65388d31150519767688ec7085e38da0d3c1a720b616a48aa465babb6419a0a8c4a125ea05441a341bd819206f4404414b91461a5c605814b11450a6e104829a895312d4254917a8c6f1ae483f46359f6e38fc13b8f24879b0f3422f450f9eb6458c7f4850f22dd18ce256919e84db18cc13688808c6745c48308275227d04d609a89f08bfb1c8c12a44d389a652a22f0c65b0bc22c5212ec25904ba2cbc5a185331679091e1188be90c9e19341238a1c8bc315045cd4247848e08922e9d177095e460224dcacf2b790d96294853f18990b6e02b88b684b3096424d413d85b604f2124c63504910b86170836482a707ac0a942d18bfa0b422e8c223121905be3b1816e85d708841754017802e19522b9c6331e05089611288c088fb0b6c23e456198023bc209bc8e7177d04ae09b812b005114bea01884285a30b44ab24523847e5452264cc9b15d504c6264813086ab0d6c1aa8a6089374fa424d4067a3da351c033450f8e1e45b222dc39f0f32116a169d1771fda12cc8c040738e9e0b4c0f580728a13004ca85421f843e197484285a5210113ee4a18f5488bb4d04a66419b8a0250e40cd43158e9e0c5422e44e7abd645f224dcc450a6a318222ec57305a504c633a8130886745448ac84ab22a510c69a0836b1a8d108eaf484ad2bdd0fb65cd8b7d1742178455d43cd81c20952092c4db1936049427d43c187824d648b743c1ab823d542188f5a84df09bc830917104ee3a921d7c57305ad019ea58824d0ba6019c22f439f81ba174219ac06708b90b5622e80dd0e6509ae381866884930fac291415b9bf613ea098d61b0a1e04c40ad421f8cba16cc2d491fc8337557c28e415b8cea4bda0a5c5390fd904fe0c7851c824f108c21941258222066a086c5f908922112082ce2b04fe3c9a07bc249029a049497c40e9837e159a043c105010e052c07480f70dda0e44aae81ef027d03de082814b01d2021c27b84f5021a00743928769073e0df41c180c9051a03dc18d8133024e0d043de821f146e1584353891f1eb903de0a5826b051a0e0c0648087020a0df427b84f5021a00743928ae10cbe126c75180f702b6111c64d87b481ef0e7c07b426b98ee04120adc7690daa1acc39e83ef088e006c47c410d9cbe09ac086414b82c60412086c28d0dda38e4a018a36820b04341c78104821b021c082812f021904fe04394810a5d04360438105041a554c0438105041a197c97c810d15c21fd41c4852f07820e0c0e482d5029621ac0ce815d003a18ec2538637066a012c18c83270f3e028c316845f07da16142e292c304ae04fc0ad850923f647fc87183c72319056e1d7815b0856479480390df078e46220add1f921c2462c1e3900a827f0f34347850902b600143ce877709ce04fc925468f884e10f476d8401244518de0438105071218da297cd03290a0a3424d8ea2878304141c4871107060f0429792f10caa111c02e452f810e197c146849b004d0f060828087041a0e241e082d489cf1b1c2f442d5810e0414086820d15c2197c3fa802507da340c2c7852f0c5a111c27383890d1e072442883831bda0b5402b892d1d1d1a3e043810507120834297810d15c2197c3fa80252aa6129c1f68d031d86111c273871111b6497c49b868f0d751c460e381048c6f08341e0c86b10710cd672f828b1de20cd41e086368d770a3441746378df61fba2adc82b0ab50c2e185885a820b007404381050c6e185430986bb0dda)) (q (ReplayFast.packedGroup 6 0x5a600081688e870004430417b800205ea1d1c00107450bae00082ea80db0004036436d80020db239ec00118e91cd60008a1c8e370004b0346f780024a2a357c00127f91a7600087f487cf00041f34673800219ca34dc0010eb9198e00092e28bdb0004976457380021d2a0fac00103e9088e18184752b21028605080c904460e0c36986d10ae61232111c0010142031c020804d0346088c0648785041a21ac24f80f3051e094c0438ae10cbe1fd423c887e863708049d541859b7a4c8418d86b7029a533c18e81850946240c41b418580024c8435b814d299e0c7418886af15ca007403185ed030a08ec1c88173139a198c042839f0779198e0319383111632922f6c6b70d5e13d46ae88e88ab32b6403d8b70840b08140fc8b2e896f26fc2f2846f0fdd125e0008907047510863fb9404877b000410687d2874318143ed42d981f612da13dc00109c6156213cc4471d450986130818a815f00042b282d9015d098613086b904f609840228325063209e213dc257097a098213cc05704ae098446c95ed2ba5099e000880884c3099c130827b1001098613c82671d0a0984400427984ce09e440042678742200413f826721990e8673d8eab04d22002168d43310860b42150c001054105d6041817485fb179c17e400b83421e8c3c687cd0016001403d878e85c30b8434d8acd06a22412170c69d15e5098e3168478847b19943e488670d8e12e437c857a83e31f24433868a83cf05840d0800481330ef404b87788003015c6b98d89013235bc18e80991ade079c67594ab1b0200046c885a50d8e1a2c44487cd0cca0f7468a41e784c60c7c17040998002026426c809917d20cc413482310742364439e86c716c20c94144409997d20cc4182800119d6079c04c8d91078e129ca54832c83cf33ac5f4826903cd0266a48800197d2125c11e80571ae609a42108099197a00046b7826319d60d941938d9083cf08c40f881e707420a346448175155910862108325064e015c67584211ae608f424b8be91b2212ec1e383191add108605882e08773020c0428028852b0194a7b423d80ae3622000cbe90b9a125c04c86f700020a5401f885d04c61f146718cc10f9e0cc411e436589760f1a11ac0fb023507b60f5818f0841077e26786570896077c27c8c7b0da611e404394b90b0a163cac3865283bf11342258447099e138c27584e903be22f40f681bf099e1d0c8a587d083db133c22384e3089613a40ef88bd089a11e445787430fa21c6c3a441df83da27120cfc4e31b91020603f80811435024e25d803d0772198c07d844106ca22740b381210dea1bcc408881703f2067c3f0886725664b2ca45814127821ab43fd87fd0ff21fac0ef87350676024c2f682348e1f015c8c3468d81fa1c3a1b2c5ab0d1a4cbc44e428786ca0a1a165c62505951ebe2c895d704a508f63d78009047922b696093e30982358493995e308f100863ca843b08861b8447688ad11ea111c91a922f00420f6247ad20f1106482a476c43b08861b843df88ad915a111ca8348ad899a48d23cac79507ba3c9a441c021098e49f40088013121515fe1dd857f11591e5611394508dc318143ca822724a61b84213888328961b84215805722f9239ea4c825705911e56370842708561e548fa83dd21551e563ca86e1084e220e02b91548f2b1b84217842728961e5467746e180ae459a29cc5ab0cc212cc1fb883311061b821b2c53906c912462c8849082db098c0b6468f808e4f32105c3c904150a6e14d868e890b06dc131848491cb015c49644918b121242150c9b90541236ead888db1faa12b485448db895612e47e648d189d23572461c5b9074d1a463488fa690ef00c401d8e5490a308249cd88508f6b1ed484e85a720fd1ed62d485b523d51d3e238948710ed1a6605e828c8ceb0cb4a708d508c33018c04544eda8060a821e6c04129690e7602b8ff2845f18b41f341258ffe49041fd9208823f138c7d7410d9a06355430f85d10bf211749a083cc81c754ec67f805f00c206ca039c07307ba1854a46828e80e71c8403940db803a08ba039c70d0d421ed46b68325063201cc24b80571b0a32f421f874e80e700743b286130c2a572c32686990766140400e86130c2a1d943da83252b961934071859f0b8a136c34c80db0e9613b4468828d070a313c039838f008a0e742308d6d094e095c31d815d02d605cc041810d0c3219d407a8057024a234c49690f7023e43ea3dad5cb0c9a1d94147828904621c8c5f488c31bca038a1ced5cb0c9a184c30a86990eca00741ce92dd13ba1ed234cc01d0fd21a6411d48d184622fa4390870d01c6234246bc1eb03ca07223d6d2a3044a5452367cc7b12290d16aa58c7b068908b62c2822d04a108de3b4823684c704240589281092e0ca413183250002015c6c88d85096a0ccc212960f1af5098e12b87ad04c51afe02b86be8b0313549f144b7896e048601e812125b60f52299d53b0a53018c4224459809a52d222bca8926c229ca172c2e5173614cc5c142e58a520b92168c45705a21162157c2af0d9e0fcc2c042158bf20852345c6610d15233e23888ce85fb1d6c1ad82fd19c9233e3ac807f283d22c638d84cf1162355468185f5120e53ba36fc5f70dbd039613980e4918316cc0188273045122e601788b784ee1052451c04302e2352a44dc0631117) (ReplayFast.packedGroup 6 0x149444184c707b24f8c1ed8df90b12325c00992f507f6138c10a40558ff61ef4372805507ba0ae469340558ff61ef402786e50aaa15ac2b68569088e06ec0ed850b00aa30ec22183bb1c1214e4b1143bb8ada15a42ab886a80ab142c1ee80551b8a20d4425854f099a218202ac4f31bbe38342b685cb07f60eec64e80552929142e9f187bf1c1a202464e41db8ad615b42b48c55088e076a0ddc3dd103e1df44268dc50a9e0ae40dd41db8a160f742b58569187a312c5ff844309e2317c2798af910ea076c40f877d057237146974875899a378a0edc357039e076c39481331156514c1fd941290d72cec05c8a8e8ff3110c2b487f9186521762b585690a1a12fc62547bd809e155437287bd0ff51fe62b5856d0ad230ec2458c3c8fcb12fc61947bd885e177c414884d29a61df46e285690f7a382415c82bf1a651ef62668c328a231104448404f8ff21fec2aa86e50072110444884bb038a013c13341c580ae360a099c56d2a35013e37284410f7a04cc37281c51a96013c02b82b91a2d04ce00e810b0ad615a4099839f02d2144461e47bd8fca1ef23fcc4a729521f9437287f910ba218615c8d3290bb52a467794c52b92162400992f509c60ae469b8d2307f632123fcc6e50aaa129ca5492810ff212cc15c8d2e90b737c4223880987f6377a3fcc7bf1a011f962538555096a12ac25c87e51b8e4a0468047e58dca110c3f287f929524a0415c8ce68ff315b42b493551b7d1f963f28cf505720c9468f47e5a5024f8c68383fb1901189e04b856b085a584431347b9958e371238ac4471bf91b9604d80571b1d153e22194d2842b376c4418de28377349c69988831a5d04c62b585690a1a30f204dc09b0ff608542aa85b10376201425a87bd0aaa16c410a81bb100a12bc214854f0ada15a40988d011876138c68383f319ed04c637e85550b6208540dd8805095e1b9402b84790c9a362c6c1813110b506ee0dd860c8dcb193c38a861c8b371934abb4215842a1fe22a7c2150ff2155404d81bb042a18342cd85a50a9e1fea313c56b0ad210b4b09460d80ae32fa2cdccdf0c1a166c6fc460d8976373a2cdcdcf0b6220122c1c59b0b2618fc2d8854f8976201204dc09b0567015c6c5409b87c2099c2aa81bb042a0acc9bd84a72c0a0054008800f07ba16e4a4695b50ad615a4678809b0c1a160c693854f1a6518362b58569192e327c2a7c42d0a9d160e2b587810f8a20cc1fb88090ad61f1441983f7103a34fc21684c11c11026e6678cb318fa1e043e2881d07f6026c6658cbb0bf6160c151861f0dca05ea159c5b90b36164c1598cf10c0d0ace2b58569085a34fc414877d109a0acc32484b92c250ace96484cb094e37142c54215837615542b685690bf21f942cd82b30c7e16e410a88c32b5e1ee49bd83dd24f61d9431380730b9e0054306862d04ee0ecc5c842b385661bc433587210c0d0ace2fc861f0b76173c15986428fcb155402b87e50b72111c42e466b8ad615a4335843f096a3e6242ecd8b10b635da3f2c5f90c3e362c378885d19161f946bb83e107ba4dec2608ced1a2e129c45c8d8290bb56bc6bb844710b70fcc6bc4809898237c2402c4291a7e2094679480187e61ff62238de28ff7015c6bb47f980ae35f23dec0571b0d099e02b8cec8377015c0dd41c1896a12ec68241bb837611e432141bb8dfa015c2aa80c9038233b49e18d87037637740d18d8b0c9e193467c8d770f7a345c2dd933900960bcc3d482670ae64f8407347bd8972100464582c9079a095c3de8d7c8fcb10046c546fd80ae190a055c4270815029e05380aa8aab015c6c942f18a160bc21efc569181d0d3e86784411e5d0bb61f784510d39088e224851c84031b1c70e8d28810700740428083077905e600e844d00ca0ef20bbc05702ee2f341008bb714aa088c5e5417784022edc17687f9158205dc1a78ba702f22f443aa8769076e1c9488886d70d6e08ec33e8a5507be201443a86fd0c1e2f0a100c38b17a208045e887fb179508060cb8b1b17961d4c3fc8ac114aa1f942aa417794aa2f2c3fe87f905da2f2c52a8ac100fa05dc5e88801143e2eda0b2c07d0402215c42c87a702ae05940eb831a900329543418bca8ff32f2c3fc880107162eda400c45314a91fe65e58bd114aa1fe45e6936516360e0c5d88a5504122f4423888008ff32954238805729021fe2400c6db26fe2f0a3fec46b17851fee5e68a5507124d9458d47e581722f0a17ec20705f90bb65e587e5179a0bb45e78bcb0bca29543ac946910b221ec238864507162f42176ca5508e20bb43fcd591176d1f965e587e514aa114c5db47e5a902140a169c2d30fca3fac255839c8feb428c0d08fcc8fdf3a7c8a283fb22751f9616984ad097245ea3f1c743114e06e212dc7e304b609d487841ed83da096c13a8f388fc742c4134904283db3c9c1348f12800300040f6422f800208ba3edc0010fc5036e00080da81c7000407147d380022202055c00101551e3600089b88f0b000442d4779800222c23b7c001120d174e00085d2825b000409642f180020bc22ffc0010bfd06f600081bc8ebb00043f240df8002037a098c001026103a600080e882b700040ad41b3800206ca20fc001083d1a260008688868300041a041bf800206fa3a3c0010e8d1d2e000876e8e93000447d43b380020eca15ac0010569)))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c34c401b8856015c8318d1b20d5000e05580030072006c0bc947d1b7d006e37e801b00aa013c08581131c2a38340db816d1b72039468380390726041a089c1af00a9042e02a816d02ce042a00dc05502da059c00d810b880234da00dc16d00e2006c1ca8548803701540b6801b080236e200dc0390036026e261819e803701540b6810b022626ec3e484010fe6341c6d18395003605841b18d4c80ab05b40388167007215b402a804f1b9e347c6d58dcb04ee026c6e384c309c6067c1ca84a105163524a078d9906622d7204dc0551b9e05b40b38d1f04ee16a46d581110072015467a84d71b9e05b40b38d1f0f021f14419809b025104460b080fd095a526200dc04f007219b426184e3033e111c24e801b02224d3c24f83ee836f111c6fc41af880205b20b3c17902ce1fea0bcc16d08020aca0b6c0570156000c3218d79191604ce04f813282cf00e4001804b079d04ce00e813300821c140bc941c82670194a9d4131a59a027e04e809f0fb504a601c8129064613646cc4129800600e46ca8cf4820f0c8c6d140a3889a09ea001c0a3000618342b4853a814704a408380a30c1a00e42b480b90796133c54441298ad2000c59780a3000615a408380390796133c59b410780061bf4051860d0ad2041c597843f0262200470a41078c1a015c08381a11b0d041e02b812919d9000e09480030ad6073c0ee87290ad2059c0998107187a015c0c78d6b03922ba4541820f07be1e244058797063504ce0b380390ad615a42db871d0c3e0bcc2fc93790265059e37e803900ae02ac0ef8d788157015c0558d8a826730f4098c0a30c1a10a421f8df482530ca401c410781461834220843f1c3102ae1f980a38072195c3fd409b8cce041c24440558cae00e2027c1df007300e43068055009e1bf402a809b0aaa512c9d283dd098204a405180ab1c1a383c704813110b502ae2aa8dc510761f3409980ab195e3852099c09b1a761e0470f40ab81561552051c12900aa1bf4a2580a3013615546858d071a0a04c41fd8cfb088e33da094c055274a1304a2580a3013615542b585690252342c6808d051b8a1be4098883502ce33ea094c055274a512c094813300aa4e9426083dd2896026c2aa856b0ad234bc69d8d331b8a1be409888351a4e059e4258d61033a1542099c055274a1304a25809b0aaa059c70781331c11059e01d856b0f721a340ce815d19fd04ce37e8055274a130493a85872896026c2aa8131015622b46f840ab8ad602aa094c055013615542b5962b194e327c055c5391c35028e94080558072026c2aa8055014604a40558cc71ba6372c25c8cf5064a347c09987c5118236aa099c81d2c1e3704215840a815704a405180550dfa026c2aa84b5038238641928d3302661f1440e83f501560712099c8c11b6904a602a81290146100470a80a3025200cc04d85550376387a094c0550072026c2aa856b0ad2331c6e98dcb0df204a44248132825300e466385550136374c02a8dcb0df215ac2b48129026732a42a841298aaa026c6e980551b9604c46e08039198e213c443960f0aaa1dcc37e809b1ba601546e581311b82028c67a8129088e36fa094c56d00b615fa051c0550072026c2aa80a3198e374c6e58c91025204c41e68dc0826310acb0641298146324402a8dcb0072331c2aa84b9095633d40948dc6814701542aa81bd014612d425781c1193e3824094d4f71146018402f8484814706f400e8055013604cc70c8c9f02ce34141928d33007e04c46fa80a305fe06bc0db81290d35059e04d80551c3200f409883cd1be904ce0de809b0aaa04cc01e81bb194e026c2aa803d0376387c0208555007a06ec00e86fd01360fcc6f58065011205740b581730dee00a407a81db02cd04ce0de816d02660c9413341338136155469d8ce7190a0854a7b8de51092019468887730266348a0b6c09b0aaa00fc0dd8d0b02da329a0dec55500aa00e404d8ce119ba31f421e84b51c36534c0de8849007a00fc3b98cb3194232dc09983f8837716c40dd4215887a534a0edc4250e2907163fe8df4837b15542d880390136338466e81bb887a12a4a6940558ff6015408480550dfa06f410a8447037632041fa8cf68377071404d85550ad612ec42e81db07ea329c0dd8c9c83b71bf4223809b0aaa15ac6f581bb03b5085602a81bd038a15542b586e5042a325c67d83f50976376c1d581bb1be10eae2b68569097e225210ac1c50ada15a42138131112230ec25d8c811a020fd4a5e41bd8082038c0b581bc83b7026c2aa8cf71bbe37ac25d885d0262376a0e2c033007a32020ddc539112104c605588252a31015601c860c809f129c9d24039809e155404d85970072162c02a86070df219ac31f81310c92132c15c85cf0b824b22098c4b90c4e164c37c82b10bc602b430081a1006a16ac2ed8a150be50156027809b0b2e015415c85ce80ab013c2aa809b0b2e00e42c584bf00aa04c4a54863e826300e42c584bf016215ac2b483c90976160c2868c4a80ab013c1928648807300e431f80550756181a02ac4431c3500e601c8510809f155437280550072110444881c50aaa1b940278055007216ac22083d5102e21342a781bb088e04c46f183f31c2906ee01c85ab08820f5440b884d0a9e20142b487e51be9015637287bd0ff60f7402a81bb10c2013c3fc86e48377) (ReplayFast.packedGroup 6 0x14cc0ae93a5094e49d42c685a1008e56bc260809f02d6507401481b1071e1d1c07a84490446239c83a9071003641e2020c057229100ae02b8fe080330f7413c401780ae0064020838f002e00ac1c1813d009e0a24147824528220224a9d932d0a120cb4023829d067e43f42b7865b07fa1bfc123864d0c9e15cc96a9439030e155c26d404f8082005c18c88f28083013c32a92b100320e3c020873b0c5e18a434980928083065c00b94d503aa02ec0278057003200744998f5b0346388c6ee80290f520104147404f832e005c02b94d500320e3c14d86dd009e01a4038828d051e07541ee80bb1d4613ec079845c80d3118402b94d50aee21640ab893f01d9013e3b08296805700ac02780690caa194c3a68017032e1b7414d846100ae535400c81d5017615dc0de885510b204dc3ec8157268203b41488071051e089c15d4069832e005c027805729aa00ac00c801d071e16dc6818d550c3e1b7c0ea886d0ba202ec9a0893300d2193c39e809305661b0a034c01d0a323d6c20c81b9066a01a46ee87a90511013e20980170a0100ae015801d0d2a1a8c3a8402b809e18a43178019002e1d0439d8745019a04a4015813924e6104c0a84129809e18bc00c8017118a1d0439d8197071e024c17085bf045652b409441398032005c314838f00561c0432a844b02f1033619583232992024a027c62b0c5218bc00c80170e821cec00e804f0b3e00ac1938092809f18a431785b70b7e0e0c14f93c321f900ae2c48695033d005e00b801d0b1216542c888de802f005c0b1838f1a05005e0b1801d002e193424b86d10d6e00ac3b48019071e013c2dd86930bf2043414680bd02da0a62027c28f0a12099a015c019064a030a00cc01d00560f440158769003a013c39280cd11fa1cf42fb8018819b00ac00e8725009e1da4066823b13fa1adc00cc383003103360158c7705d6013e047802b071e021c96c85b90ed24a046aa837724f60cb4009804e805706d44758197036a0e3c09c94b1019a206c1088655146e1184047841d00560fb4aa895910d9a14ac5ba4211871e065c09c808f146e52c475188a92c0a163c1cd40cd82720e3c06695c3001e340c12840cda5b2033410889290caa04e40cb86bd011e0e3c51b82ab107a09fc575846101763d8430783ec842304e40cb821115d628dc013421182724b0c0d1822c819b04e41c180cc827304e496c8211049617ecae180112339092e0cb813925b2084402b838325e22bac0798026842318bc0da82d703de0844a3a94ce8423065c02b86bd011e4ce44158aea82734d0440d8197071e015c1c181390caa118420e83ed2b222d9437d8aea827306d40cb838325e20b3402b824b188e04e419e8313037e145c2644139a54613fc09c847d065906d61c48898800306d400084da840b126c3624137826e31fc687417d82fa0a4c4524141816e19a203dc393145a2cbc03d82c1040a050459080570eb20844104847128d23ac4553885903ca01f41af815701e22c1c06a81cd16310b0603d8057165e1d64104847128d212dc0b283ab166105060a08aa705820db4516807b00ae0d441e18b2e858305045538a2d00f61ab459883290bca11cc593835127b62cba0a0c07b06ae0504597807b0eb24284516407b945a01ec160836306a50b065978057164e56443f6807b87260eac599839305822c1c3168b2f145a0824238807b08120d4e1c58b3480f701ec516876900ae214c42c81650fee055c1a980f116420354888837d16321b5c9d48b24858318b41c98b2f145a082459987691256015c31e9481277219dc59a8aa708c2102442c807d02ae03c406a8b192bba0904121849705820df4474407b945a01ec1d5d481154d0e4e5978b2708a628b21b6d481164d0d8e5988b2f08ea015c30586f10c3a505a102cb3100ae2cbc1088aa7040a0d7c1ab89bf160e2c84312887d16310ca6597821184223ac4598838b166a1d64516946910b221ec23885e50c890936325824c860317ec8e982a285ff097435f42d38c422942030c53f1725017ea2a806100bd0b2e3b480390275093e36a89fd0d6e093a160c73f0d6a04b2159c5bb07ba1a4c68185f90f5a04340b6808705321a620b6c16d0d310a168a8833320c502362ab8455011a084c28a81f484cf0cb41c18734841f00ec107402f9fe245e4017826684f73ca47878fc1005a083c7d942678a4a0b4c7f89187041e41a210ad095203e083e3c787cb0f421f14419841507ee14dc94f41f3a27241648a4872f1fc1077622684ee80bf017c3a341dba0c224247f441cf8fba1fdca0682ca83930c0423a875900f60d7c3ab9436838b4e1442241c18e4609420dec0d510a106ee84e91eb232248d49178393243506de16083b70f05024e144828f00c617f2001c003012506be0018864807f00fc0f9905a807f00fc01d8fe282534ef4094419f8d8213f20bcc71309f905b6032828c81870a246f2828e810708340e48ec903d6020c5704019849e175c12980190185059e0a683bc8253108c48895e88227205423184671511042e0e881078cb61b1c2f8959481cb0a1483040ab8e7a187a01ccc770c9a00e42db836d0bee1c1a01cccf918ee068c3268039026227f43b4828f0e96021a02ac7470721013e36a86b70ae100e63b4804b003a0ebc99c86d5019227f435b81a3018e17f40c4809d051a)) (q (ReplayFast.packedGroup 6 0x27f422c851d15c2066a049c51b24e63582017c00b009a0f3c1ee928119f221cc21b93a5098235b493a8587258201640178a4d0caa51d4131845f03de197c6db402f9d6611e40174061aaa2226202cc2e5170201845ca40378dc2492a017d023237248b47719235058a48e2010cb8f173615145c54015a41a491c1fd8eec8017002c9d28129002a002c67c802107ba22d4017918304e23ab2017c3dd0042002c67c8015116a1954a25809f051e1e7a00ac00b24ea16149d28cf9009a0332005c02101d2002c26687bf26f6015c8bc400b81d20f7432b800b0b7256bc93d800f002a1ffc01b82cf005e187432786ff00ae100c8be402f801616e49bd927b001e00dc01784f31a060fba017c00b0b7249ec0078657006e00bc02c83ef0a02175411d4059806e13a40554015801616e493d800f002a00de38b870d025a13a43a4862d2aed00bea73861707de13a439e4015801616e493d8015001e4a0407482f3005e18746aa8d030a361d441f784e90ae6097432788d7037100be2fc85b924f6113c00a800f05e6230c38b878480174a0407480210cae00dc0059249248e00bc04c8eec805f0f74853827707ba429c7d9902b09721e3c3e587a103ce470a005c03701d200841ee86570f7e129c26a800b18f603cc7fd802d04f600bc8588fd31cea42d48218661043201640499095088e225a049c0fd077e025c3bd80fe805f1efc26a83dd094e008432b8037001603cc0748c7b1ff6024c02b802e80171efc26a84a7006e03a401083dd0cae137408f813900163ef4721827704f5002e32b83dd004203a401b87bf094e135426e811f027200b427981370016054404b842d0a0e057c1ce810101fa068409f836715ce1e2c03e80c082bf141c21680970cc2120441a882708190546914922b04ee0852005c657004200dc3df84a709aa137408f83dd027204dc223800b087248ec13b809e826f396c09b8ef88017111c3df84a7001620b4928400b80ae3fc433080fd00162bda09ccf291fa642d409bc0fd0cc20fa441d87a30a25047e09487be82033f041ce81a100f610e4216923f088e48aa01bc0e900420f7432b8fb9215a493c92187bf0cc2129c26a9031249603f401b84dd07d220ec3e68665239100de07e83bf07ba42b401b821718f603cc8768e831de601643c787c51066086c3b883f7224e025c282836b244903a627184c10dcd0086010809982524f8a010c65707ba04dc01093a50f7e0f642c283db001e0fbc271809909d2521400885872bce18140808f232132111c226844b211e03a421788db0fea428c03d86f91872246c1c382a282030f7409b8021274a1efc1ec858507b6003c1f784e30202065c7d241018cae00849d287bf07b216141ed800f07de138c27494852bce113422580e905723ec409c811e81d30ad40744099a1520ae47da4021813204dc1ee802100ae4182010c021009a49d42c286050199026601092750b0a013426684d50982129c09b86050cae0264066c44d0896511ca4287d303ea51541f7847907e213cc109409981324084919922d245e08f48db409981320e7491e8ee701fa495c8de409987c60f7405892750b42026443b86f9019a395445b9024819b09bc107409990ee48d47719239204609dc114866101fa36943e287c9293207e4419886707ee0fa4345817f28e61ecc0d44021899a1354253813707ba195c06680210132426c15c8fa6813302647d48f211c7a3eb47838277041d026602b917520c21be402b8db11fd10086066802107ba135401684cd0982129c09b8657088e057c0a88101073a03f40d0807b027e05b404b850706ce272415c878b013239dc03a80c082db015c8b5410180ae129c1f185ab0df2040482f8db11fcd054630283dd07c61edc0a88f1f02023caa0a8c05707ba3d8c30287b707c604047cf815102d9040637c86610bde141c68c8829103a219c3be884d10e21a1424384810a9a154c30886ab020207fc3dd415f877e00b430283e302f21edc71f8fb71e163eec66c86351e4a3e743c088b901fa198410b85ef0f8a1f3437a86f329321f0c419815f0b8e17241f484e1108206ba0bcc3bf0c0a0ae42d190ab1f9e39c4857909101fa19842f780970bbe20a43be83e909ba31ec81f821927e5033626684c107ba03347d782b92145033632b83dd098213540668137027205e40cb84470572423a0bcc657026e130426a83dd019a04e40bc8197857242620bcc6570982135401083dd019a04e404b85ef0c0a11dc15c90a90df2103c40e887108f218ec308413987ba3c8c7da8f09047a3dda010c4cd098204dc01081390856110c7cd84471f4904e67d7922d085e111c90f40218cae0f7426a84a7026e04e41f180210856110c0b6817902a23c7c2238f2082a3054410741799f5a111c7d1416d9e0e111c782415184ee38f42238e3a8273195c1ee83e30042135426684a7026e04e421782b92136111c84841399c7e3c2c7dd8f250c1e22e209bc3a11d6504a634784f301e752342c294b8819b429415c8fb0813f195c91f9237013e129c26084d52462083c813409f87b20f6c3df8585001e52fc91840939dda396c77c820f1de500a648e83550051024602b8e9e80d30244450405f89ee13d497a404f8d96149a014ca4914f60d34534401b80365244020401b8cfa006cad788e0803700acae4805f0d72) (ReplayFast.packedGroup 6 0x1a5caa1408184661c7400e8129021e16dca4884bd0ef204c430f8d03019a09842fb85f50bf61dbc0f081af117602043484129821e16dc09484790c9a010c0d483a682332d2c5b98b8b02322902094c15b11160074047810f292201c4130847925ba015c3bc80cd1936500c51f8b4916e204645c1410f821e04a40adc64f08f104a62db808f00c6043c38e819f025217dc17595e4825308842db8723038221b42e885d2821f018c2db808f02d61c7408786d302b613cc63d80632866093418e8342821f023c38e889b097a018c2db819f021e05c411094910cfa18143bc8d03020605e49c182530dbe21b43d68225094e130c367851b03c204a40dd81e302fa1ed413a86910c6e41b47e5825905b1067e110859104a6165433781a482b71ebc3524103803a16dc681861f0ede040a083c0ef00ae10c49b381072ba5033613081af011e05ac0b98171058e56bc2fc81a908360e9c2c285b7079a06dc11d815b1ad6247c0cf80cc82b7056c62b41b7879a17e4163841b011e05ac0b98171036e063c6b5866305da3b5c9d7815b18ae13ba0dbc0ef00ae06d648f81b1ab2a3d4a0d7c935111906a600e87270c5a036c29781a900e613e20d4c057003a1c9c31680db1ada0e3c13080ef09f2025448f86a12b29067e02b844705f1066ea5c8c7b010d065e05d80bf146906467de87950d7505fe259868c81df2e645248b8708d605fc5898541016e015c0ff8191278e03ba0c8c17f1626074c9d0417f83222dec02b8a49071e05fc5d04191970e0dfc1c68b6d17421b6c524820908d64dfa0bfc879170d034e3a9946880eb01d4069936882eb05d450d8ae907160e241be8aed00f6064456b417594362ba4238883115b1049e02487428133015c3b6833681032e0c5c480590a8649cc03d404180ae010404c803c80834a041ee846100ae020409b8041051e065a020c081026e024c01783c50cae0f74020804727c6572400d817302d6130423c94752bc64ab409388470f620bfa093c06302ea49c488740818cae002c1ee804102be015c147812701021fbc75586c71d5d04dea408478824f0a3c21b8b86821f06dc76940778e32049a020c657012601dc02093e301fe026a03bca4d08f1010632b89fd005e0f74940800b0126015c0bf84a70982133427b95f301fe0cb4182819b188a2ba40878203181e1d543c48807100620843fb80410d660b9c09b86b7061e0a2c11d8c09046208fc62086db039e2f12020c00b005e024c02095090df20e747bf81611c890106005802f0126010437c807720f239d40b08fd280ef0cb41828077055a53841b48c0880830f241ce804103420d640b084071cee3bbc23b9554833727f4af9810f00ae56441018c150812214c3fb8077065a0c1414894e106d23012087c32d13fa54a402b876b088a57ec339810f00f6147c12c86cc82ff195c01783dd2502002c04983d907b6161c2c4801100260cb40bf830f054601da0bfc32d062e538403b4093812656bc1ee85b907b249ec32b817f00ae130401787ab08c2066c0409481032d066ead78872832f10dc19b417f88f2024a0beca3f17062e2402c8b8104121b642ba409380ae00f42dc809307b105e668185d082030404449416d88f200f2080c4350202009a0afc529292900d63c88f1b006a3f120a8c7dd0fee05f209cc5f90c3e186c38b92c4826f2e0c5748359181d04a62308ecd1d6502560e8832703a20c9404a805707ba0c6418a409586de0a9c02b87210b3245140e890f50b760c9404a861f005617ac2fc913d075a1de489c88c72292169c25d8cf310222074207411f86d6114435741018c02056a07fc46101250396047949500c61ae4144409b80ae00f2045c1f10f1d00263f087cf066209a46d780090ce1010e0328298807b00f4021800b28b9010e8b8871f007b00f4a489175011641842d980431fd244fc02391710cca1b1c3e488670d1654448b6408b8d7200f68a79171007a011404582570c321e72021c04322e203948ba80ff098a13548b6914f227e00f43638ca12196126404d40ff81fe00f4af3914e81ff010c072917522e23284a5490cb227e453c8af86c7063e44cc19887e707ae45b2072c3cf229e0cac01ec3c9007a03940b8884500c65042072c3c928b900f6136803d1fd1026e18f9132811704047f4945d22be019407f9175227e00f411380450116039404d90ca81ff04047f4945d22be019489f803d044e0114190808b01ca03fc8654101a8ba0a548af409ba29e0d9418c9132807b517401e9061229e26ec3e48867013645d43e288330b6a045cace94bb297245b426e80fd0962076c2418da50a0a067429a8da122dd026e8b8913f229e41842da86c70d1656748b694bb2b5100f68b8913f20c2453c4dd87c910ce1f2c40c85b5007a171404d91750d8e080495084bb0af618ec378860929ce45ca04dd061229e567403285d905122114045815d0026047404d916c81ff08c41468231051244cc022917101fe0c9c8ba40ff86ca0f1c8a784a7294d03a625395b7260610ca066cf851f5254dc1f982651f1d030637682c30c65027e82c914129364522040c08109290266049937b0caa3aca049ceb3099a130400580931d66002c766862d05aa195204bcf791eee3dfc1078f1881274ac428f81eb259d00be098944b009a0f3c0059281274a130401780930e7e))) (q (q (ReplayFast.packedGroup 6 0xbc13b85a9024a21a49bd84a7099a03f4b02804d00b6198404b88c11a9e221204bc2270056025c0599554824b09dc11395af0243024c08cc28f000d03f61fd921280b7013402d83fb202d016e10b878f0f8a0efc07e82c50ee2016c8d5407780ee2462060c0c10055045619f832c820f038446b80dd02550416121940281db17ec150403d8c9e00f206fc0650259034e36383fb1c8902b608280ad2902044c06f40ad986629fc0ba807d00ae11c4056885902ca055c08c80ec815b29fc23880ad14a2034c61b863d187101662b380591d5102b65bf80ad00fe29fa056c0ad0226041c6de80de820f2dfc0828057015a044c01e8263059630cc53f8209011e05d4718854b1816041c07881d7022a30e49998119802e1bba08ac38f0ddd041e53f879302ae1e9c42c8ecf01a62fcc3858c38820b30cc02b8c3508de05b2056cb7f186e02b40898c3314fe01fc2f380570eb208244678577019e035442b885f02ee1f54406928d136208c4605828129020d7c0ba40ad986a30cc53f80ad181604141a540ad96fe30d408c92dd015a04540834119986630dc0ba81c914fd04560568c3508de30ca056cc3700ae1db453f8c33181604141e140a5814a02b422f406d80da0bb2087c1eb24c1042e0b9878d0771041e23c809a820b2dfc1ad8c3681f30c4408a40f7a9aa0e9409a86dc81a3140c1ca808d09b502e64218f03008502d62d78e6480ef041413a82731c8101d63ca8fbc80d75004a1b40598a7a218c03b40218b1e01aa003c075071e008403a8389017214fc03a852500b229140688007016a13dc55a80f916ee1d5407b40f9828613c45c840f796ee2ad403e9348816b1a7c3b484f708ca0812003c07500b202e429f8007083a158423681310945001e05c853f01de24d403a8059031e2ddc52280f7019e02d410686510706015c00340b581de2ddc05a8ab481ef2ddc9ec8a4481a32e5c3538469148a03dc39680d081ef22fc5bb40d1972e1cc4522846901ee03440778ab516ee0c0c3aa8c19100e20fc2788b91028603e45778b6881f32ddc3aa8a4516ee2e5c1818c1910061fdc3128b4d0c4611a49d493b281ef2ddc5228b9706061a9c2348755040e11b41c180b101f22da417793891832191c5a68421100503465bb830306ba2ad205cc0750712292c5cd846b00ae0ea203ac5e101a201d4292826b0a8e2e2c52280b9020e0324371895d021e1854085813901ee1e649fc410f8dc606b2085c6130c2a1c743b280570b3615cc3f481b101dd041e02b846902d9034603a8b0e816b015c1ae40758a8201d45508a2700ae247c064807d011e38c203ac91f00ae149438185410cf6289c23584f701de1d64104874f0aee01d40eb885708f6122c41f9461161501d6a3892831ada015c48f83b5268224bc79f4007840e001c403888f0fd620fc341875b00ea042c35684df05fa1774152895f020e02d41fd9393172213cc5c59575071e2e6a05ac6ad040e001c4058797100e1fac1cc880f01da075c06880b50afa0cea085c207000e200c3fb880b0f2e201c3ea868317c62d7c2f3807f05fa0e6414180ed0e564d2a083c307028a0ce2074c02f010d039e4648190818f1dd47c9409d8192015c025802f018e042c02580c7013a00740d181890c5a083434e80e90b22244c07340e9809600740d180c7013a059c10681890d3a041caf183831bba0e2402b94b5059600bc1928317021e0c9c1c781c726f203a425284db0d020a1c0e58710821f067489c913d228e00ac89785ad084e03ec090832711a9041e1c781070596012c00e864f2672340c6aa86930346031c39e8189013a043c106869d02ce1b0a087c04b018e015c017810b802e4cb471c41078caa16ec316804b0cb21d9432a94b5003a37746aa845a806b082c01a40f78b3a1242026c04d0249037e02b86b0819b011c3ff4079832601e204fc25b04bd0206187834480bf088407b403f819a0e42000d5af00be000416395c7010200fc6cb91ed031603bc02b940326ce042a01fc03f00ae11e48af403fab5e023c01f84f3058e015c04f95d31b2e35749b38094813f023c01f84f300be000434b8171021e571c02b808100521584238832d007a0b24327864d0e6a19cc13383730d12156c05b82f8807f017c000808f02e2057408795c700ae0204a4f84f9007e138c272915f065a193c3268678807f00fc10f92b706163f848a491452282027c2f3849280bf0004047869702e2043cae38057010201c427b84f52a5227f4a4f805f0ed20d0484b80de80bf023c27b949f00021a5c0b8810f2b8e015c0408071020e16142c492fd00be037e0c5940301bd041e0409529011e13d427b805702e21a5c00e82c9020e05bc3b187210bf20d0423c8eb30a1d041e02b808f09ee527c000869702e2043cae3808100e2539c466947925fa017c9a0818b01bf4adc08c40cd86e60cb2000c0df071e3554681808f026256bc0b5812903b20614163869702e605c4ae38081065a0c3c69a815b0c9e4d049c1873703160714a8a86eb019a1cfc0008521020d056e62b81c527fe4e0a06fc08f02d6043c09481d92b8e02040b8801d01be20da094c081058e18741c7941d025253e49c183851a6a4d02094c38f011e0614ae38057031606d4077410fab8e0204047948125ba05c438b873929ce2334163810f038a4e0c1809340821f) (ReplayFast.packedGroup 6 0xc897404580025742021c057000207ea01fc035008602740008045007e03940264045800251d49968043008a32843e085091246022409d817501721db40e180948087023c0088461000251d4af18257051214cc0af8047009218b42238c7b0ca613743a6804300ae05d42818395094e170c14295d1002e249c0ea807b28b60cbc04086c110a601a430187f72b220a443af8c0480870004021404982be14cc0008049007e0132024c503094e023c12b853302be000402b807705b5011e00089388087227c01fc03f0002038c072882e807f023c000813b0eda1d943a6803528ea01c400b80f702aa0224a088045196a20da018c263007200d400e8001020e00fc021889f08be005c76484f31ad600c46d482e9221e1db41c6841e807f00e422380171ad60dac00082ae80730f74017948d27c657242c0800b0b0e03fc04d82630072235c087874302bd00e62c093e301fe026c131948d0b0a002c02383dd006a007401c804308be351c0a3949503d607bc06e839f008e007403640398b024f8c07f809b003652342c394912b9200bc02383dd008200d400e8001014e112420d815f02d605cc3a186af00920ee4031826101de001c48f80e6806b00040b1402383fa1e22008c0010ca9002660f80018002118402f4001803a18b402f864f000218543098727006a01cc27c82f30765000602f864f0c5a008c0328d4708be038400880011a06002439f803904aa44440754039817a021a004c03900460194316845f03ca07bc02f8d030012000432792c7003a15cc05584970b7616dc28194eb020e00fa01cc05f1a060004008862d0046019422f80e103ca07ac6a394f7010e1d7412a95250fbe1adc05540098002017c008864f0c5a008c032845f01c207bc00e80392a761404043871b05e21394a1c848f0ae606541cf804b051e552c03340018c5a008c032845f01ba038400e87670cbe000404280a90f0e13d427b8039077203d40ae805f0022193c0f292c703de07ac6a38d551a0603b408182552b0a27f405a837b049206341718525033a030c06680090129033602b88e5043a43dc25d90fe8013015c46595d911a6324c25d811b22624324004879a818702b402b845701760be205ac02300ca351c316845f01ba038400e87670cbe000404280a90f0e340c18c9584815318b4011806508be037400e80e10ece197c00083b9010a017c0f781eb1a8e3554681806d0b76359c05586410d86139418c824880db561406b831101f213e426183b080cb18b402f864f0bf2187c2db80352a4a029c20d80110b76030c00e84490512018c0468187030615cc28480651a06355403681152a850236042812680db1124316801702910196011801100ae574a01ac0010069017e01180110b7900d602b8011006900f60188016806b3a8c011c62d015231ec05a80230b6e104c086402380be04c400080a900464ac431693b918f63284ad785d9290a0e5412b806529ee02d400e8035011a02140b984f309a200f403687d108fd00f602f813100ae00f2046c0b500be0194a7b800104ae02a4650839518f61764a4295af004618b49dc92b1006a048c117932d01a2136c3998563002e1a1a01ec05f0152008c958862d0cb24ee4ad785d9290a0e5401e82df0782044c05384510e661f8c04640358c5a015c0f992b7015a136c279808d002e158a011c05f015231ec27484dd194256bc1ca800104ae0194a7b864f02661cf401a80db00ae069c06682eb256e0a1419983d51f86008c83540db81b60336316805f0c9e03340548c7b09d21cf4099844d088e3284ad785d9290a0e5403294f7016a02ac175832d07a64b5406f8391026e4cb4a0c856e81b7017c0548c7b09d2193c39e862d019a113422385d9290a0e54650806529ee02d405582eb065a0f4c96a80db0292037e0df813e81b702d4316805f0c9e03340548c7b09d20194a7b8ca10bb2007405580010e7a0bac2d084972b5e04cc01a844704ae18ec09b932d0a065064253809500ae23c4aec88cb0af20802054c05f000218b405a80a90c9e03342fb88b28153017c00080a9051103362b984e901bd02a602f80a9297602d468140a98632017c0228065003a16eca7b80b504920e9c0dc405f80be0a3402f80a90b7631ec274862d016a007405585bb0c3e043420c80cc8157193c05540a9851e017e02f94b10022021a02fc62d016a007446893411aba500c2fd84eb09c60fac8f683471b3e193c22385730f5a17fc1bc85bb0b6e02a42468057092e10dc28e80ef0362247c02f9570819b08ac3d240b5803a1854005862d016a021c0378e2502f502d63168615003a0194000807302f61c9c71280db09f102ce2d486e8811716cc04540978b6602d2049d4a927c60a3a008c6570021020e3709500809f149c02786a880ef0ccc17a405ba12242b42178f24809b015c4494031825e020a008ccf1002256bc01783dd26f6581426080cd024201dc1f28eeb1cde09d475e401187ba4dec01895af07c2024c005802f094e130426696050022013483a867f023101360168097009a42bc02d90b2812f3f447e7805b84fe0462026c04d214a0fec843404d82c20b1434690ab0a0a141c3999092806300c4113867e80634dec11395af012604642668031238e49342d984cd094e00c41f0902f2a2e0584a4c4031806256bc1f080930016)) (q (ReplayFast.packedGroup 6 0x8341d180e8801b18bc76a94811ada00141cb852d26860284006809d29c200fc01082a2801b18bc76a80ca800b00340988004801b001404e828e800b015c0018043001a0014025801108c2000427d8ea3003204f46ae84eb004e38e400481d52aba564429d40239c5610bc735401984f2004200ad1471ea610bc89e400d8032000c147828d00ae0044230800d00020054a668c7b008e058c95183dd06421fc471c80270d8e0024ac88c42802b0064001828f00ae01940068ea30fde014c00a83cf298a0afc01e80690c62146c5a086c71d5e0fec8b0401980060a3c02b8019002100562698022801b000401b8003051a003400a91cb1dee3ef46b6802f23f6238c01983ff00de17641f78395290a026c274805f248e111c9148425249606cc0ef81090ac6494481a850502c205fa00ac00d000600dc3708043002a01240ac4015888e0042006c0030002013401b800d016200540498054802b3bdc05880590d76492c1ee800b0cae4a0426090b1002a40d404b805c80b302c42668055810621bc22388e2809b000c01b86e10876026c22382f70087000c439400d816200048e588230dc2110c8e38883298a33bc00691c0806f000c00d805700820004751828f002200a471c8037072a01bc2ec83ef013a1184004805f02c652147af95910632249c29d80430bd9012604e8003051d00de02384788063015c023801e803b1b8403a8037085a48a200dc041010d002602b801f006a303c538847100ae304c018800916e201fc20882d300922f94036802b00f5002602b801f14e2015c607847100620024038809b0082021c316801b00ca3a8c1ca844718f613cc3e8814b09cd00260188a71181e304c2388a5110b2055c104805701e2033c06a8bb500924a3412081052686015c02080091a8e3a8c300801c80134a3412080090006066c02184f300b101265388c0f08e2294442c81570412015c07880d5176a0124608403194e2303c609847114a221640ab8857107e082402b8175009a01f4018831b0386033c06a8bb5039a148c31c847919a207da026c17514e2303c104805700aa01342388c1315d600c2024c40507c60122026c035009901b605b8a7080d7005c043802b23d9018e13a806280d30004956406780024cc2032c0012bc5018e2d2820080bf07bc0ee405d84e6044202ac55914e101160978044809f065c03d80b7150d013602b801e80970004409404988f250ca00ec01d0119011600e830c80870074298403f9ada015201dc197123e02ec05f835b145500e6000805c8063519442c815700d500ae0a680032ab900a6000947480470004526401f9d6605b200dc0010fad0016000801e800700fc0b8817302d60014098800300ae0004929883d1fde0c9c18c8039230a44d4080834922a9001600281310036000c01f800102e200e4011805721fa0aa420b8319005200ac1b2834f069100ae02b91371ea20ac4879402980ae0b72011c03f02e605ac00d878d09da00e4300803f002211840b581730aca0004329801b015e04c402b81010fae09843c6801d0132500c226810b053a0be41c1827d0a760dc4ad94005806a0c9c098800121fa0c740028023058e0c9c01581310036000c02b80010062204c014856108e2098481d9057066256445ab403180ae0a741be8383005250ac2ad4023864e006c1444005800a089c098800100921dfa002c2270262000492982270036000402182b9013e0ab401d81170056000c31d85a9000a1c3c36382010116173487486752185001600186650f8e1ddc3e487f30f961e843e287e10f9e16a4113801b0002010c15c809f005600fc0ae863b063a01142e685e90d92008ca488031231a001405f8332808b089c00082b9013e05748699295292200c2021c227005604c400d8003007e057400081ed00863ce4027804502e6524479983fd07e6047404d8f3501463cda022c117044e3cf433a86c701163cda021c0010262089c3db8003003607b484687c70eee015c01f863b008a17342f48043063a5652021c117044e0cb4a488042808b0004098822724a5010e84687c70eee1f243f987cb0f421f143f087cf02ba18ec2e685e90d92008c7b2817307fa0fcc08e809b1ece028c7b440238076015c07d8235066208e4338830906c203640a88803004500c6000822718ba00ec0ae82b9013e42343e587c90f421fcc0219197006243c2021c2b902ba000402190e302e60fcc08e83fd21ca43a4051809a80870ae401d815d000200c48c6817307fa0fcc08e809b231e028c8c9403180ae08d419880b706c24c6c532402b803600fc0008380803704c401c8011194200fc000801b28ea00ac932815311de4e42015c001007e05ac0b985650fae015c08081712902000c0fa8375072206fc0c786bf00620af200dc001194243f2001c131007e05cc316800300ae00fc00e8001008a0124015804d2902021402182d1014a006c382804b0892497c03d95d503420502026c0450c5a00fc00e80010d2e05ac02588dd073d012e22f81f5012a1c241b5404982e200fa022c03f02e2000446e8003007e57b4021804501e6066c2c7804903d207bc3a140499aba0a82022c03f003a00040a784f307d6042c9f194bb023e497c03c80ad0abe0302001c03f0086011435c8291025e00ac02b80011ea635c48a3914522720c9c15b83192292) (q (ReplayFast.packedGroup 4 0x15c00a4007802e003400088390006005c006800100164a0400386e1003a1334316845f0f7e197c0099246800f4a0400583dd0042000c00b800d000a000413f8007001e016c266862d08be07bc32f91a700270f9c28181ab0ab9003e002802104fe001c000865707ba000c0069281005a002c00b863b00260fec9089217298a1b1c0318d47001e03bc2e6823721c9004e005865700060f740069281005a008413f800108ee00140038023002e10bc1fd92052026480c3638051298a133467780ef2402004c2c4876921124bd2011c003002e003400280230b9a172c79a80c701de1da46a3824e8047003431d80630166034c7cb40218052003400b800300021974010818107ba003400080231ce9008600b8001001a000c32e83dd000a3b7432b823b01de1b1c73b8e4505721c3a00bc011000a000c00b802125b2111c00680388043003400090fc802f005c0018447001a001400095d125b2009200bc01725e20dac0cc8449088e0df401a8005000600340308169003211b4ac04019923e00ec027835b0011005e02b8447000600347188f5707f63d7a006c00505920b2c00b800d1a722b8401080190191008600b800d09e6015c3178ed51aba0bec02280c4802f015c0178e39002e0322006c503000a0034017808729620bda00cc0050056) (ReplayFast.packedGroup 2 0x57003e000c00380570082001401880091d46024400680011c62058c03580188013000c003804100ae3a8c00280070006006ca58800b0062002400884610002019c0b1809900fe0d6c543400b8006001c020893a800f005c003800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30829 : (runProg 6 (evenMask 217) (s30829,get4 s30829 0) p30829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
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
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h72 h86 h88 h90 h92 h94 h100 h102 h103 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s30829 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z7116 u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z4714 u112 112),Z7770,(R u15 Z763 15)⟩,⟨(R u36 Z1834 36),(R Z5648 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2745 113),Z6631,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u36 Z161 36),Z3832,(R Z7254 u116 116),(R u36 Z161 36)⟩,⟨Z995,(R (R Z4871 u72 72) u102 102),Z995,Z995⟩,⟨Z2104,Z5959,Z2104,Z2104⟩,⟨Z2976,Z6769,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z421 1),(R Z4086 u102 102),(R Z7411 u92 92),(R u1 Z421 1)⟩,⟨Z1201,Z5060,Z1201,Z1201⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6147,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R Z3201 u30 30),Z6891,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z630 15),Z4424,(R Z7563 u88 88),(R u15 Z630 15)⟩,⟨(R u94 Z1530 94),(R Z5280 u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2518 49),(R Z6378 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z6992,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3654,Z7152,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4748 u72 72),Z7807,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1927,Z5742,Z1927,Z1927⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6706 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,Z7277,(R u65 Z226 65)⟩,⟨(R Z1072 u86 86),Z4904,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2133,(R Z6018 u116 116),Z2133,Z2133⟩,⟨(R u90 Z3010 90),(R Z6796 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4140,Z7470,(R Z484 u26 26)⟩,⟨(R u90 Z1323 90),(R Z5118 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2345 u111 111),Z6198,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u94 Z3223 94),Z6910,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z689,Z4492,(R Z7648 u92 92),Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5312,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z6434,Z2541,Z2541⟩,⟨Z3418,Z7014,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R Z7185 u116 116),(R u65 Z62 65)⟩,⟨Z949,(R Z4777 u72 72),(R Z7837 u116 116),Z949⟩,⟨Z1943,(R (R Z5811 u102 102) u112 112),Z1943,Z1943⟩,⟨Z2878,(R Z6728 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z269,(R Z3982 u72 72),(R Z7304 u116 116),Z269⟩,⟨Z1129,Z4959,Z1129,Z1129⟩,⟨(R u108 Z2164 108),Z6050,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3063 127),(R (R Z6826 u92 92) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4194,(R (R Z7506 u88 88) u92 92),(R u15 Z518 15)⟩,⟨Z1387,(R Z5188 u112 112),Z1387,Z1387⟩,⟨Z2363,Z6234,Z2363,Z2363⟩,⟨(R u127 Z3254 127),Z6933,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4550,(R (R Z7675 u92 92) u116 116),(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5463,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),Z6539,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3465,Z7036,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R Z7208 u88 88),(R u65 Z116 65)⟩,⟨Z975,(R Z4827 u72 72),Z975,Z975⟩,⟨Z2030,(R Z5865 u112 112),Z2030,Z2030⟩,⟨(R u49 Z2920 49),Z6749,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z4034 u72 72) u112 112),Z7358,(R u103 (R u79 Z344 79) 103)⟩,⟨(R u22 Z1185 22),Z5010,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R Z2214 u44 44),Z6095,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),Z6862,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z579,(R Z4240 u112 112),(R Z7538 u88 88),Z579⟩,⟨(R Z1415 u26 26),Z5245,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2397 u112 112),Z6314,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3274 63),(R Z6957 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4664,(R Z7745 u116 116),(R u79 Z742 79)⟩,⟨(R Z1763 u102 102),Z5591,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u36 Z2657 36),Z6586,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3553,(R (R Z7083 u88 88) u92 92),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,Z7131,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4724,Z7783,(R u15 Z767 15)⟩,⟨Z1879,(R (R Z5676 u102 102) u112 112),Z1879,Z1879⟩,⟨Z2767,Z6659,Z2767,Z2767⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3849,(R Z7262 u116 116),(R (R Z189 u72 72) u100 100)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R Z4885 u72 72) u112 112),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2109,(R Z5974 u88 88),Z2109,Z2109⟩,⟨(R Z2988 u26 26),Z6778,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4098,(R Z7424 u92 92),(R u65 Z440 65)⟩,⟨(R Z1256 u26 26),Z5066,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2318,Z6162,Z2318,Z2318⟩,⟨Z3209,Z6895,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z645 79),Z4448,Z7589,(R u79 Z645 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5284 u102 102),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2527 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3341,(R Z6998 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,Z7159,(R u65 Z34 65)⟩,⟨(R Z888 u26 26),(R Z4753 u72 72),(R Z7815 u116 116),(R Z888 u26 26)⟩,⟨Z1931,(R Z5749 u112 112),Z1931,Z1931⟩,⟨(R u127 Z2834 127),Z6713,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,Z7282,(R u65 Z237 65)⟩,⟨(R u22 Z1079 22),Z4914,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2141,Z6026,Z2141,Z2141⟩,⟨(R u63 Z3019 63),(R Z6802 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4148,Z7485,(R u90 Z491 90)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5146,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2350,Z6206,Z2350,Z2350⟩,⟨(R u63 Z3235 63),Z6915,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4504,(R Z7653 u92 92),(R Z695 u30 30)⟩,⟨Z1624,(R Z5439 u112 112),Z1624,Z1624⟩,⟨(R u49 Z2545 49),(R Z6454 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3436,(R Z7019 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,Z7192,(R u65 Z66 65)⟩,⟨Z960,(R Z4782 u72 72),Z7842,Z960⟩,⟨(R u103 Z2007 103),(R Z5839 u112 112),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2884,Z6732,Z2884,Z2884⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z3998 u72 72),(R Z7310 u88 88),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1153,Z4980,Z1153,Z1153⟩,⟨Z2169,Z6066,Z2169,Z2169⟩,⟨Z3089,Z6841,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z539 79),Z4206,(R (R Z7511 u88 88) u92 92),(R u79 Z539 79)⟩,⟨(R Z1392 u92 92),(R Z5213 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2367,Z6255,Z2367,Z2367⟩,⟨(R u127 Z3261 127),Z6939,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z719,(R Z4601 u102 102),(R Z7683 u92 92),Z719⟩,⟨Z1712,(R Z5479 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2596 49),Z6554,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3493,Z7045,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R Z7213 u88 88),(R u65 Z127 65)⟩,⟨Z979,(R Z4836 u72 72),Z979,Z979⟩,⟨Z2044,Z5883,Z2044,Z2044⟩,⟨(R u113 Z2940 113),Z6755,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z374,(R Z4044 u72 72),Z7386,Z374⟩,⟨Z1189,(R (R Z5025 u102 102) u112 112),Z1189,Z1189⟩,⟨(R u108 Z2223 108),Z6110,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),Z6870,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4252,(R Z7544 u88 88),(R u108 Z595 108)⟩,⟨(R Z1469 u30 30),(R Z5254 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6338 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),Z6965,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4680 u112 112),Z7750,(R u79 Z747 79)⟩,⟨(R Z1791 u39 39),Z5603,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2669,Z6594,Z2669,Z2669⟩,⟨Z3572,(R Z7088 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7136,(R u65 Z20 65)⟩,⟨(R u79 Z790 79),(R Z4734 u72 72),Z7792,(R u79 Z790 79)⟩,⟨Z1896,(R Z5722 u102 102),Z1896,Z1896⟩,⟨Z2774,Z6670,Z2774,Z2774⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3861,Z7268,(R (R Z193 u72 72) u100 100)⟩,⟨Z1023,(R Z4893 u72 72),Z1023,Z1023⟩,⟨Z2115,Z5991,Z2115,Z2115⟩,⟨Z2992,Z6783,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),Z4112,Z7444,(R u65 Z450 65)⟩,⟨(R u90 Z1264 90),Z5070,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2328,Z6171,Z2328,Z2328⟩,⟨Z3214,Z6900,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),Z4464,(R Z7615 u116 116),(R u79 Z656 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5299 u112 112),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2531 113),(R Z6398 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,Z7005,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,Z7168,(R u1 Z38 1)⟩,⟨Z917,(R (R Z4764 u72 72) u112 112),Z7821,Z917⟩,⟨Z1935,(R Z5797 u102 102),Z1935,Z1935⟩,⟨(R u127 (R u103 Z2846 103) 127),(R Z6717 u88 88),(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩⟩,⟨⟨Z247,Z3902,(R Z7290 u116 116),Z247⟩,⟨(R u22 Z1086 22),(R Z4928 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2145,Z6034,Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z6814,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z498,Z4168,(R Z7491 u88 88),Z498⟩,⟨Z1343,(R Z5162 u102 102),Z1343,Z1343⟩,⟨Z2354,Z6218,Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R Z6920 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4518 u102 102),(R Z7663 u92 92),(R u94 Z705 94)⟩,⟨Z1631,Z5447,Z1631,Z1631⟩,⟨(R u49 Z2549 49),(R Z6470 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z7024 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z7199 u116 116),(R u65 Z70 65)⟩,⟨Z966,(R Z4802 u72 72),(R Z7852 u116 116),Z966⟩,⟨(R u103 Z2016 103),(R Z5848 u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2906 u116 116),Z6738,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4006 u72 72),(R Z7319 u88 88),(R u15 Z302 15)⟩,⟨Z1171,Z4988,Z1171,Z1171⟩,⟨(R u108 Z2175 108),Z6074,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3100 108),Z6846,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4211,(R Z7525 u88 88),(R u79 Z550 79)⟩,⟨Z1401,Z5220,Z1401,Z1401⟩,⟨Z2371,Z6290,Z2371,Z2371⟩,⟨(R u63 Z3266 63),(R Z6946 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4610 u102 102),Z7735,(R u15 Z731 15)⟩,⟨Z1729,Z5493,Z1729,Z1729⟩,⟨(R u113 Z2632 113),Z6562,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R Z7050 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3810,(R Z7230 u92 92),Z141⟩,⟨Z983,(R (R Z4850 u72 72) u102 102),Z983,Z983⟩,⟨(R u36 Z2048 36),Z5915,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2952 113),Z6760,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z378,Z4054,(R Z7395 u116 116),Z378⟩,⟨(R u22 Z1193 22),Z5039,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u108 Z2271 108),(R Z6122 u92 92),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3177,(R Z6878 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u108 Z606 108),(R Z4336 u102 102),(R (R Z7549 u88 88) u116 116),(R u108 Z606 108)⟩,⟨(R u94 Z1479 94),(R Z5259 u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2476 u44 44),(R (R Z6353 u88 88) u92 92),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3317,(R Z6973 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),(R Z4694 u112 112),Z7757,(R u79 Z752 79)⟩,⟨(R u36 Z1819 36),Z5607,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2707 49),Z6607,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3582,(R Z7093 u88 88),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7142 u116 116),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4740 u72 72),Z7799,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u103 Z1913 103),Z5735,(R u103 Z1913 103),(R u103 Z1913 103)⟩,⟨(R Z2801 u86 86),Z6695,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z207 1),Z3868,Z7272,(R u1 Z207 1)⟩,⟨Z1064,(R (R Z4900 u72 72) u112 112),Z1064,Z1064⟩,⟨Z2122,Z6003,Z2122,Z2122⟩,⟨Z3003,Z6791,Z3003,Z3003⟩⟩,⟨⟨Z460,Z4124,Z7452,Z460⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5093 u102 102),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2339,Z6182,Z2339,Z2339⟩,⟨(R u94 Z3219 94),(R Z6905 u92 92),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4472,(R Z7643 u92 92),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5308 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z6411,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,Z7009,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,Z7173,(R u1 Z42 1)⟩,⟨Z939,(R Z4771 u72 72),Z7829,Z939⟩,⟨Z1939,(R Z5801 u102 102),Z1939,Z1939⟩,⟨(R u127 (R u103 Z2852 103) 127),Z6722,(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩⟩,⟨⟨Z262,(R Z3974 u72 72),Z7294,Z262⟩,⟨(R u22 Z1095 22),Z4935,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2155,Z6042,Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R Z6821 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4180,(R (R Z7502 u88 88) u92 92),(R u90 Z504 90)⟩,⟨Z1364,Z5177,Z1364,Z1364⟩,⟨Z2359,Z6226,Z2359,Z2359⟩,⟨(R u127 Z3249 127),(R Z6929 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,(R Z4538 u112 112),(R Z7669 u92 92),Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z6483 u92 92) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,Z7032,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R (R Z7203 u88 88) u92 92),(R u1 Z91 1)⟩,⟨Z971,(R (R Z4809 u72 72) u112 112),Z971,Z971⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5858 u112 112),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6745 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4026 u72 72),(R Z7336 u92 92),(R u15 Z317 15)⟩,⟨(R Z1180 u88 88),(R Z5003 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2182,Z6085,Z2182,Z2182⟩,⟨(R u63 Z3127 63),Z6854,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4234,(R Z7530 u88 88),(R u79 Z557 79)⟩,⟨Z1411,(R Z5238 u102 102),Z1411,Z1411⟩,⟨Z2384,(R Z6302 u92 92),Z2384,Z2384⟩,⟨(R u63 Z3270 63),(R Z6951 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4620 u102 102),Z7740,(R u15 Z736 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5506,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2636 113),Z6570,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3528,(R Z7068 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3828,(R Z7236 u92 92),(R u36 Z154 36)⟩,⟨Z987,(R Z4856 u72 72),Z987,Z987⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),Z5947,(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2958 113),Z6764,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4072,(R Z7404 u88 88),(R u1 Z411 1)⟩,⟨(R u22 Z1197 22),(R Z5047 u112 112),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6138,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3194,Z6883,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z619 15),Z4360,(R Z7555 u88 88),(R u15 Z619 15)⟩,⟨Z1491,Z5265,Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R Z6367 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,(R Z6978 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z759 15),Z4706,Z7765,(R u15 Z759 15)⟩,⟨(R u36 Z1825 36),(R Z5634 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2732 113),(R Z6619 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3591,(R Z7111 u92 92),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R Z7117 u92 92),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R Z4716 u112 112),Z7772,(R u15 Z764 15)⟩,⟨(R u36 Z1837 36),Z5650,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2750,Z6639,Z2750,Z2750⟩⟩,⟨⟨Z175,Z3842,Z7255,Z175⟩,⟨Z996,(R (R (R Z4872 u72 72) u102 102) u112 112),Z996,Z996⟩,⟨Z2105,Z5962,Z2105,Z2105⟩,⟨Z2977,Z6775,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z423 1),(R Z4088 u102 102),Z7413,(R u1 Z423 1)⟩,⟨Z1202,Z5061,Z1202,Z1202⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6154,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R Z3202 u30 30),Z6892,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z632 15),Z4426,(R (R Z7564 u88 88) u116 116),(R u15 Z632 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z5281 u102 102) u112 112),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2524 49),(R Z6379 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z6993,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3656,Z7154,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4749 u72 72),(R Z7812 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1928,(R Z5743 u112 112),Z1928,Z1928⟩,⟨Z2806,(R Z6707 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),Z3878,Z7279,(R u65 Z227 65)⟩,⟨(R Z1074 u86 86),Z4908,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2134,(R Z6019 u116 116),Z2134,Z2134⟩,⟨(R u90 Z3011 90),(R Z6797 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z485 u26 26),Z4142,(R Z7471 u116 116),(R Z485 u26 26)⟩,⟨(R u90 Z1324 90),Z5125,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2347 u111 111),Z6199,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3224,Z6911,Z3224,Z3224⟩⟩,⟨⟨(R Z692 u30 30),Z4496,(R (R Z7649 u92 92) u116 116),(R Z692 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5431,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6439 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z7015,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7186,(R u65 Z63 65)⟩,⟨Z950,(R Z4779 u72 72),Z7838,Z950⟩,⟨Z1944,(R (R Z5812 u102 102) u112 112),Z1944,Z1944⟩,⟨Z2880,Z6729,Z2880,Z2880⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z3984 u72 72),Z7305,(R (R Z294 u72 72) u86 86)⟩,⟨Z1130,Z4963,Z1130,Z1130⟩,⟨(R u108 Z2165 108),(R Z6054 u92 92),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3068,(R Z6827 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z519 15),Z4196,(R (R Z7508 u88 88) u92 92),(R u15 Z519 15)⟩,⟨(R Z1388 u92 92),(R Z5189 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2364,Z6235,Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R Z6934 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z715,Z4552,(R Z7676 u92 92),Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5474 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u116 116),Z6543,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3467,(R Z7039 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3771,(R Z7209 u88 88),(R u65 Z117 65)⟩,⟨Z976,(R Z4831 u72 72),Z976,Z976⟩,⟨(R u36 Z2041 36),Z5868,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u49 Z2921 49),(R Z6750 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4036 u72 72) u112 112),Z7360,(R u103 (R u79 Z346 79) 103)⟩,⟨(R u22 Z1186 22),Z5011,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u108 Z2217 108),Z6098,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3153 127),Z6865,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4244,(R Z7539 u88 88),(R Z588 u44 44)⟩,⟨(R Z1418 u26 26),Z5246,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6323,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3291 127),(R Z6958 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4668,Z7746,(R u79 Z743 79)⟩,⟨Z1765,(R Z5594 u112 112),Z1765,Z1765⟩,⟨(R u36 Z2661 36),Z6587,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3555,(R Z7085 u88 88),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,Z7133,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4728,(R Z7784 u116 116),(R u15 Z768 15)⟩,⟨(R Z1892 u39 39),(R Z5718 u102 102),(R Z1892 u39 39),(R Z1892 u39 39)⟩,⟨(R u22 Z2768 22),(R Z6662 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3854,Z7263,(R (R Z190 u72 72) u100 100)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z4886 u72 72),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2110,(R Z5975 u88 88),Z2110,Z2110⟩,⟨(R Z2989 u26 26),(R Z6779 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4100,(R Z7425 u92 92),(R u65 Z441 65)⟩,⟨(R Z1259 u26 26),Z5067,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2319,Z6163,Z2319,Z2319⟩,⟨(R u94 Z3210 94),Z6897,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z646 79),Z4452,Z7593,(R u79 Z646 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5294 u112 112),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2528 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,Z6999,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z7161,Z35⟩,⟨(R u90 Z904 90),(R Z4757 u72 72),Z7817,(R u90 Z904 90)⟩,⟨Z1932,Z5750,Z1932,Z1932⟩,⟨(R u127 Z2837 127),Z6714,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3882,(R Z7287 u116 116),(R u65 Z238 65)⟩,⟨(R u22 Z1080 22),Z4919,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2142,Z6027,Z2142,Z2142⟩,⟨(R u63 Z3024 63),(R (R Z6803 u88 88) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z492,(R Z4154 u102 102),(R Z7486 u116 116),Z492⟩,⟨(R u90 Z1334 90),(R Z5158 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2351,Z6207,Z2351,Z2351⟩,⟨(R u63 Z3237 63),Z6916,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4508,(R Z7656 u92 92),(R Z696 u30 30)⟩,⟨(R Z1627 u30 30),Z5440,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2546 49),(R Z6455 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z7020,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,Z7193,(R u65 Z67 65)⟩,⟨Z961,(R Z4783 u72 72),(R Z7849 u116 116),Z961⟩,⟨(R u103 Z2009 103),(R Z5843 u112 112),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2885,Z6733,Z2885,Z2885⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4000 u72 72),(R Z7313 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1154,(R Z4982 u102 102),Z1154,Z1154⟩,⟨Z2171,Z6067,Z2171,Z2171⟩,⟨(R Z3092 u44 44),Z6842,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4208,(R Z7522 u88 88),(R u79 Z543 79)⟩,⟨Z1393,Z5215,Z1393,Z1393⟩,⟨Z2368,(R Z6282 u116 116),Z2368,Z2368⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6943 u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4604 u102 102),(R (R Z7685 u92 92) u116 116),(R u15 Z726 15)⟩,⟨(R u36 Z1723 36),(R Z5490 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2597 49),Z6555,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,Z7046,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R Z7214 u88 88),(R u65 Z128 65)⟩,⟨Z980,(R Z4837 u72 72),Z980,Z980⟩,⟨Z2045,Z5887,Z2045,Z2045⟩,⟨(R u113 Z2943 113),Z6756,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z375,(R Z4046 u72 72),(R Z7392 u116 116),Z375⟩,⟨Z1190,(R Z5027 u102 102),Z1190,Z1190⟩,⟨(R u108 Z2224 108),(R Z6114 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),(R Z6871 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4320,(R Z7545 u88 88),(R u108 Z600 108)⟩,⟨(R Z1470 u30 30),Z5255,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6339 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),(R Z6968 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4684,(R Z7751 u116 116),(R u79 Z748 79)⟩,⟨(R u103 Z1808 103),(R Z5604 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2700,Z6595,Z2700,Z2700⟩,⟨Z3575,(R Z7089 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7137,(R u65 Z21 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4736 u72 72),Z7793,(R (R Z810 u72 72) u112 112)⟩,⟨(R Z1897 u39 39),(R Z5723 u102 102),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2781,(R Z6690 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z195 1),Z3863,(R Z7269 u116 116),(R u1 Z195 1)⟩,⟨(R u22 Z1025 22),(R (R Z4894 u72 72) u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2116,Z5994,Z2116,Z2116⟩,⟨(R u90 Z2995 90),Z6784,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4116,Z7446,(R u65 Z452 65)⟩,⟨(R u90 Z1265 90),Z5071,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2329,Z6174,Z2329,Z2329⟩,⟨Z3215,Z6901,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z657 79),Z4466,Z7621,(R u79 Z657 79)⟩,⟨Z1553,(R Z5303 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2532 113),(R Z6399 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,(R Z7006 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,Z7169,(R u1 Z39 1)⟩,⟨Z922,(R Z4765 u72 72),Z7822,Z922⟩,⟨Z1936,(R (R Z5798 u102 102) u112 112),Z1936,Z1936⟩,⟨(R u127 Z2847 127),Z6718,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z256,Z3906,(R Z7291 u116 116),Z256⟩,⟨(R u22 Z1088 22),Z4930,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2146,Z6035,Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z6817,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4172,(R Z7494 u88 88),(R u90 Z499 90)⟩,⟨Z1344,(R Z5163 u102 102),Z1344,Z1344⟩,⟨Z2356,Z6219,Z2356,Z2356⟩,⟨(R u63 Z3242 63),Z6922,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z706,(R Z4520 u102 102),(R (R Z7664 u92 92) u116 116),Z706⟩,⟨(R u94 Z1648 94),Z5451,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u49 Z2550 49),(R Z6478 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,Z7025,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,Z7200,(R u65 Z71 65)⟩,⟨Z967,(R (R Z4804 u72 72) u102 102),Z967,Z967⟩,⟨(R u103 Z2019 103),(R Z5849 u112 112),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6739,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4008 u72 72),Z7330,(R u15 Z305 15)⟩,⟨(R Z1176 u88 88),Z4989,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2176 108),Z6075,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3109 108),Z6847,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4220 u102 102),(R Z7527 u88 88),(R u79 Z551 79)⟩,⟨Z1402,Z5221,Z1402,Z1402⟩,⟨Z2373,(R Z6294 u88 88),Z2373,Z2373⟩,⟨(R u63 Z3267 63),(R (R Z6947 u88 88) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4612 u102 102),Z7737,(R u15 Z732 15)⟩,⟨Z1730,(R Z5495 u112 112),Z1730,Z1730⟩,⟨(R u113 Z2633 113),Z6563,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z7051,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z146,Z3814,(R Z7231 u92 92),Z146⟩,⟨Z984,(R Z4852 u72 72),Z984,Z984⟩,⟨(R u36 Z2049 36),Z5931,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2953 113),(R Z6761 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z379,Z4056,(R Z7398 u88 88),Z379⟩,⟨(R u22 Z1194 22),Z5040,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u108 Z2272 108),Z6130,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3182,Z6879,Z3182,Z3182⟩⟩,⟨⟨(R u108 Z609 108),Z4344,(R Z7550 u88 88),(R u108 Z609 108)⟩,⟨(R u94 Z1480 94),Z5261,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2477 u44 44),(R (R Z6354 u88 88) u92 92),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3318,(R Z6974 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),(R Z4696 u112 112),Z7758,(R u79 Z754 79)⟩,⟨(R u36 Z1821 36),(R Z5618 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2719 49),Z6614,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3585,(R Z7094 u88 88),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7143,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4742 u72 72) u102 102),(R Z7800 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z5736,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6698,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,Z7274,(R u1 Z213 1)⟩,⟨Z1065,(R Z4901 u72 72),Z1065,Z1065⟩,⟨Z2125,Z6006,Z2125,Z2125⟩,⟨(R u90 Z3004 90),Z6792,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z480 u26 26),Z4130,(R Z7458 u116 116),(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5095,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2342 u111 111),(R Z6186 u92 92),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3220,Z6907,Z3220,Z3220⟩⟩,⟨⟨Z669,(R Z4478 u102 102),(R Z7644 u92 92),Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5309 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z6418,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,Z7010,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,(R Z7174 u88 88),(R u1 Z43 1)⟩,⟨Z940,(R Z4772 u72 72),(R Z7830 u116 116),Z940⟩,⟨Z1940,(R (R Z5803 u102 102) u112 112),Z1940,Z1940⟩,⟨Z2859,Z6723,Z2859,Z2859⟩⟩,⟨⟨(R u22 Z263 22),(R Z3976 u72 72),(R Z7295 u92 92),(R u22 Z263 22)⟩,⟨(R (R u22 Z1097 22) u30 30),Z4936,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2156,Z6043,Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R Z6822 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z507,Z4184,(R (R Z7503 u88 88) u92 92),Z507⟩,⟨Z1366,(R Z5179 u112 112),Z1366,Z1366⟩,⟨Z2360,Z6227,Z2360,Z2360⟩,⟨(R u127 Z3250 127),Z6930,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4540 u112 112),(R (R Z7670 u92 92) u116 116),(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5460 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2574 113),(R Z6486 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3460,Z7033,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R Z7205 u88 88),(R u1 Z92 1)⟩,⟨Z972,(R Z4810 u72 72),Z972,Z972⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z5859 u112 112),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6746,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4028 u72 72),(R (R Z7340 u92 92) u116 116),(R u79 Z340 79)⟩,⟨Z1181,Z5005,Z1181,Z1181⟩,⟨Z2187,Z6086,Z2187,Z2187⟩,⟨(R u63 Z3128 63),Z6859,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z562,Z4236,(R Z7532 u88 88),Z562⟩,⟨Z1412,Z5240,Z1412,Z1412⟩,⟨Z2393,(R Z6303 u92 92),Z2393,Z2393⟩,⟨(R u63 Z3271 63),(R Z6952 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4656,Z7741,(R u15 Z737 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5507,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2645 u116 116),Z6571,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3531,(R Z7070 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z158,Z3829,Z7248,Z158⟩,⟨Z988,(R Z4857 u72 72),Z988,Z988⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨Z2961,(R Z6765 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z4074,(R (R Z7408 u88 88) u116 116),(R u1 Z414 1)⟩,⟨(R u22 Z1198 22),(R Z5052 u112 112),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6139,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3198,Z6884,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z620 15),Z4364,(R Z7556 u88 88),(R u15 Z620 15)⟩,⟨Z1499,Z5266,Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R Z6370 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,(R (R Z6979 u92 92) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z760 15),Z4708,(R Z7766 u116 116),(R u15 Z760 15)⟩,⟨(R u36 Z1828 36),Z5636,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2733 113),Z6622,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3593,(R Z7112 u92 92),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z7128,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R Z4718 u112 112),Z7775,(R u15 Z765 15)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5654 u102 102),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2753,(R Z6643 u116 116),Z2753,Z2753⟩⟩,⟨⟨Z181,Z3847,Z7256,Z181⟩,⟨Z999,(R (R Z4873 u72 72) u102 102),Z999,Z999⟩,⟨Z2107,Z5963,Z2107,Z2107⟩,⟨Z2986,(R Z6776 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z424 1),Z4094,Z7414,(R u1 Z424 1)⟩,⟨Z1235,Z5062,Z1235,Z1235⟩,⟨Z2295,Z6155,Z2295,Z2295⟩,⟨(R Z3203 u30 30),Z6893,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z633 15),Z4428,(R (R Z7565 u88 88) u116 116),(R u15 Z633 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5282 u102 102),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2525 113),(R Z6386 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,Z6994,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z7155 u116 116),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4750 u72 72),Z7813,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,(R Z5747 u112 112),Z1929,Z1929⟩,⟨(R u63 Z2815 63),Z6710,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R Z7280 u116 116),(R u65 Z232 65)⟩,⟨Z1075,Z4910,Z1075,Z1075⟩,⟨Z2135,Z6022,Z2135,Z2135⟩,⟨Z3012,(R Z6799 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z486,Z4144,Z7473,Z486⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5129 u102 102),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2348,Z6202,Z2348,Z2348⟩,⟨(R u63 Z3232 63),Z6913,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,(R Z4498 u112 112),(R Z7650 u92 92),Z693⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R u49 Z2543 49),Z6442,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,Z7016,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R Z7188 u88 88),(R u65 Z64 65)⟩,⟨Z951,(R (R Z4780 u72 72) u112 112),Z7839,Z951⟩,⟨Z1950,(R (R Z5813 u102 102) u112 112),Z1950,Z1950⟩,⟨Z2882,Z6730,Z2882,Z2882⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z3990 u72 72),(R Z7307 u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨Z1148,Z4964,Z1148,Z1148⟩,⟨(R u108 Z2166 108),Z6062,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3071,Z6839,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z524 15),Z4202,(R (R (R Z7509 u88 88) u92 92) u116 116),(R u15 Z524 15)⟩,⟨(R Z1389 u92 92),Z5209,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2365,(R Z6238 u88 88),Z2365,Z2365⟩,⟨(R u127 Z3257 127),Z6936,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4593 u102 102),(R Z7677 u92 92),(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5477 u102 102) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6546,Z2594,Z2594⟩,⟨Z3488,Z7043,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R Z7211 u88 88),(R u65 Z118 65)⟩,⟨Z977,(R (R Z4834 u72 72) u112 112),Z977,Z977⟩,⟨(R u36 Z2042 36),(R Z5871 u112 112),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u49 Z2926 49),(R Z6752 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z369,(R Z4040 u72 72),Z7368,Z369⟩,⟨Z1187,(R Z5022 u102 102),Z1187,Z1187⟩,⟨(R u108 Z2218 108),Z6102,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3154 127),(R Z6866 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4248,(R Z7542 u88 88),(R Z590 u44 44)⟩,⟨Z1447,Z5247,Z1447,Z1447⟩,⟨(R Z2399 u102 102),Z6326,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3292 127),Z6961,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4672,Z7747,(R u79 Z744 79)⟩,⟨(R u36 Z1773 36),(R Z5599 u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2664 36),(R Z6590 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3560,(R Z7086 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7134 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),Z4732,Z7785,(R u79 Z785 79)⟩,⟨(R Z1893 u39 39),(R Z5719 u102 102),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u22 Z2769 22),(R Z6663 u116 116),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R Z191 u100 100),Z3858,Z7264,(R Z191 u100 100)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z4887 u72 72),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2112,(R Z5982 u92 92),Z2112,Z2112⟩,⟨(R Z2990 u26 26),Z6780,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4104,(R (R Z7431 u92 92) u116 116),(R u65 Z447 65)⟩,⟨(R Z1260 u26 26),Z5068,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2326,Z6166,Z2326,Z2326⟩,⟨(R u94 Z3212 94),(R Z6898 u116 116),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4456 u112 112),Z7595,(R u79 Z647 79)⟩,⟨(R u94 Z1542 94),Z5296,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2529 113),(R Z6394 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z7000,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z7162,(R u1 Z36 1)⟩,⟨(R u90 Z905 90),(R (R Z4759 u72 72) u102 102),Z7819,(R u90 Z905 90)⟩,⟨Z1933,Z5751,Z1933,Z1933⟩,⟨(R u127 (R u103 Z2840 103) 127),Z6715,(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,Z7288,(R u65 Z239 65)⟩,⟨(R u22 Z1082 22),Z4924,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2143,Z6030,Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R Z6804 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z496,(R Z4156 u102 102),(R Z7487 u116 116),Z496⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5160 u102 102),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2352,Z6210,Z2352,Z2352⟩,⟨(R u63 Z3238 63),Z6917,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4510,(R (R Z7657 u92 92) u116 116),(R Z697 u30 30)⟩,⟨(R Z1629 u30 30),Z5441,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2547 49),(R Z6458 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3439,Z7021,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,Z7195,(R u65 Z68 65)⟩,⟨Z964,(R Z4800 u72 72),(R Z7850 u116 116),Z964⟩,⟨(R u103 Z2010 103),Z5846,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2888,(R Z6734 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4002 u72 72),(R (R Z7317 u88 88) u116 116),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1167,Z4984,Z1167,Z1167⟩,⟨(R u108 Z2173 108),Z6070,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3094 u44 44),Z6844,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4209,(R Z7523 u88 88),(R u79 Z544 79)⟩,⟨Z1399,(R Z5218 u112 112),Z1399,Z1399⟩,⟨Z2369,(R Z6283 u116 116),Z2369,Z2369⟩,⟨Z3264,Z6944,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4606 u102 102) u112 112),(R Z7687 u92 92),(R u15 Z728 15)⟩,⟨(R u36 Z1724 36),Z5491,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u49 Z2598 49),(R Z6558 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,Z7047,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,Z7220,(R u65 Z129 65)⟩,⟨Z981,(R Z4838 u72 72),Z981,Z981⟩,⟨Z2046,Z5903,Z2046,Z2046⟩,⟨(R u113 Z2946 113),Z6757,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z376,(R Z4048 u72 72),Z7393,Z376⟩,⟨Z1191,(R Z5028 u102 102),Z1191,Z1191⟩,⟨Z2229,(R Z6115 u88 88),Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z6872,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z602,Z4324,(R Z7546 u88 88),Z602⟩,⟨(R Z1471 u30 30),Z5256,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6346,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),Z6970,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4688,Z7752,(R u79 Z749 79)⟩,⟨(R u103 Z1809 103),Z5605,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2701 49),Z6598,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3578,(R Z7091 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7139,(R u65 Z22 65)⟩,⟨Z811,(R Z4738 u72 72),(R Z7794 u116 116),Z811⟩,⟨(R u103 Z1911 103),(R Z5724 u102 102),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2790,(R Z6691 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z200 1),Z3864,Z7270,(R u1 Z200 1)⟩,⟨Z1037,(R (R Z4898 u72 72) u112 112),Z1037,Z1037⟩,⟨Z2119,Z5995,Z2119,Z2119⟩,⟨(R u90 Z3001 90),Z6789,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z455,Z4120,(R Z7450 u116 116),Z455⟩,⟨Z1280,Z5072,Z1280,Z1280⟩,⟨Z2330,(R Z6178 u88 88),Z2330,Z2330⟩,⟨Z3217,Z6902,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z658 79),Z4468,Z7629,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5306,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6402 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z7007,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R Z7170 u116 116),(R u1 Z40 1)⟩,⟨Z937,(R Z4766 u72 72),(R Z7827 u116 116),Z937⟩,⟨Z1937,(R Z5799 u102 102),Z1937,Z1937⟩,⟨(R u127 (R u103 Z2849 103) 127),(R Z6719 u92 92),(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩⟩,⟨⟨(R u22 Z259 22),Z3922,Z7292,(R u22 Z259 22)⟩,⟨(R u22 Z1089 22),(R Z4933 u112 112),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2153,Z6038,Z2153,Z2153⟩,⟨(R u127 Z3050 127),(R Z6819 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4174 u112 112),(R (R Z7498 u88 88) u116 116),(R u90 Z501 90)⟩,⟨Z1349,(R Z5164 u102 102),Z1349,Z1349⟩,⟨Z2357,(R Z6222 u116 116),Z2357,Z2357⟩,⟨(R u63 Z3247 63),Z6923,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4528,(R Z7665 u92 92),(R u94 Z707 94)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5455 u102 102),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2551 49),(R Z6479 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3455,Z7026,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7201,Z88⟩,⟨Z969,(R Z4806 u72 72),Z969,Z969⟩,⟨(R u103 Z2022 103),(R Z5853 u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6741,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4016 u72 72) u102 102),(R Z7333 u92 92),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),Z4990,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2177 108),Z6078,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6849,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z555 79),Z4228,(R (R Z7528 u88 88) u116 116),(R u79 Z555 79)⟩,⟨Z1403,Z5235,Z1403,Z1403⟩,⟨Z2380,Z6298,Z2380,Z2380⟩,⟨(R u63 Z3268 63),(R Z6949 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4616 u102 102),(R Z7738 u116 116),(R u15 Z734 15)⟩,⟨Z1737,(R Z5503 u112 112),Z1737,Z1737⟩,⟨(R u113 Z2634 113),Z6566,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3510,Z7052,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3823,(R Z7234 u92 92),(R u36 Z148 36)⟩,⟨Z985,(R Z4853 u72 72),Z985,Z985⟩,⟨Z2050,Z5939,Z2050,Z2050⟩,⟨(R u113 Z2955 113),Z6762,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4064,(R (R Z7399 u88 88) u92 92),Z406⟩,⟨(R u22 Z1195 22),Z5041,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u108 Z2278 108),Z6131,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3188,Z6880,Z3188,Z3188⟩⟩,⟨⟨(R Z612 u92 92),Z4352,(R Z7551 u88 88),(R Z612 u92 92)⟩,⟨(R u94 Z1481 94),Z5263,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2478,(R Z6362 u88 88),Z2478,Z2478⟩,⟨Z3319,(R Z6975 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4700,(R Z7763 u116 116),(R (R u79 Z757 79) u111 111)⟩,⟨(R u36 Z1822 36),(R (R Z5621 u102 102) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2727 113),Z6615,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3587,(R Z7108 u92 92),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7144,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4744 u72 72),Z7801,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1925,Z5737,Z1925,Z1925⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6702 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R Z7275 u116 116),(R u65 Z221 65)⟩,⟨(R Z1070 u86 86),(R Z4902 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2130,Z6007,Z2130,Z2130⟩,⟨(R u90 Z3006 90),(R Z6793 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z482 u26 26),Z4132,Z7459,(R Z482 u26 26)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5099,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R Z2343 u111 111),Z6194,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u94 Z3221 94),Z6908,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z671,(R Z4480 u102 102),(R Z7645 u92 92),Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5310,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),Z6423,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3413,Z7012,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R Z7176 u92 92),(R u1 Z44 1)⟩,⟨Z941,(R Z4773 u72 72),(R Z7831 u116 116),Z941⟩,⟨Z1941,(R (R Z5807 u102 102) u112 112),Z1941,Z1941⟩,⟨Z2871,Z6724,Z2871,Z2871⟩⟩,⟨⟨(R u22 Z264 22),(R Z3978 u72 72),Z7297,(R u22 Z264 22)⟩,⟨(R (R u22 Z1100 22) u30 30),Z4953,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R Z2157 u44 44),(R Z6046 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6823 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4186,(R (R Z7504 u88 88) u92 92),Z512⟩,⟨Z1381,(R Z5183 u112 112),Z1381,Z1381⟩,⟨Z2361,Z6230,Z2361,Z2361⟩,⟨(R u127 Z3252 127),Z6931,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z712,Z4544,(R Z7672 u92 92),Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5461,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6534,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,(R Z7034 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R Z7206 u88 88),(R u1 Z104 1)⟩,⟨Z973,(R Z4811 u72 72),Z973,Z973⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5863 u112 112),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2912,Z6747,Z2912,Z2912⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4030 u72 72),(R Z7341 u92 92),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u22 Z1183 22),(R Z5008 u112 112),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2189,Z6087,Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z6860 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z565,(R Z4238 u112 112),(R Z7535 u88 88),Z565⟩,⟨Z1413,Z5241,Z1413,Z1413⟩,⟨(R (R Z2395 u102 102) u112 112),Z6310,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3272 63),(R Z6955 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4658 u112 112),Z7742,(R u15 Z739 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5508,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u36 Z2655 36),Z6578,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3536,(R Z7079 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3830,Z7249,(R u36 Z159 36)⟩,⟨Z989,(R Z4858 u72 72),Z989,Z989⟩,⟨Z2084,Z5955,Z2084,Z2084⟩,⟨Z2965,Z6766,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z4076,(R Z7409 u88 88),(R u1 Z415 1)⟩,⟨Z1199,Z5054,Z1199,Z1199⟩,⟨(R (R u108 Z2291 108) u112 112),Z6143,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R Z3199 u30 30),(R Z6887 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),Z4368,(R (R Z7561 u88 88) u116 116),(R u15 Z621 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5267,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2514 49),(R Z6371 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R Z6980 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z761 15),(R Z4710 u112 112),(R Z7767 u116 116),(R u15 Z761 15)⟩,⟨(R u36 Z1830 36),(R Z5639 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2739 113),Z6623,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3595,(R Z7114 u92 92),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,Z7129,(R u1 Z6 1)⟩,⟨(R u15 Z766 15),(R Z4720 u112 112),(R Z7779 u116 116),(R u15 Z766 15)⟩,⟨(R (R u36 Z1844 36) u44 44),Z5657,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u22 Z2762 22),Z6647,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R Z188 u72 72),Z3848,Z7259,(R Z188 u72 72)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z4874 u72 72) u102 102),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2108,Z5970,Z2108,Z2108⟩,⟨(R Z2987 u26 26),Z6777,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4096,(R Z7420 u116 116),(R u1 Z426 1)⟩,⟨Z1247,(R Z5064 u102 102),Z1247,Z1247⟩,⟨Z2300,(R Z6159 u116 116),Z2300,Z2300⟩,⟨Z3208,Z6894,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z634 15),(R Z4436 u102 102),(R Z7566 u88 88),(R u15 Z634 15)⟩,⟨(R u94 Z1536 94),(R Z5283 u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2526 113),(R Z6387 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3335,Z6997,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z7156,(R u65 Z32 65)⟩,⟨Z864,(R Z4751 u72 72),Z7814,Z864⟩,⟨Z1930,(R Z5748 u112 112),Z1930,Z1930⟩,⟨(R u63 Z2821 63),Z6711,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,Z7281,(R u65 Z233 65)⟩,⟨(R u22 Z1077 22),(R Z4912 u102 102),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2136,Z6023,Z2136,Z2136⟩,⟨Z3018,(R Z6800 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z488 90),Z4146,Z7484,(R u90 Z488 90)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z5139 u102 102),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2349,Z6203,Z2349,Z2349⟩,⟨(R u63 Z3234 63),(R Z6914 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4500 u112 112),(R Z7651 u92 92),(R Z694 u30 30)⟩,⟨Z1623,Z5436,Z1623,Z1623⟩,⟨(R u49 Z2544 49),Z6446,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,Z7018,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R Z7190 u92 92),(R u65 Z65 65)⟩,⟨Z952,(R Z4781 u72 72),(R Z7840 u116 116),Z952⟩,⟨(R u103 Z2004 103),(R Z5816 u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2883,Z6731,Z2883,Z2883⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z3992 u72 72),(R (R Z7308 u88 88) u92 92),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1150,Z4979,Z1150,Z1150⟩,⟨Z2167,Z6063,Z2167,Z2167⟩,⟨Z3086,Z6840,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4204,(R (R Z7510 u88 88) u92 92),(R u15 Z531 15)⟩,⟨(R Z1390 u92 92),Z5211,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2366,(R Z6246 u92 92),Z2366,Z2366⟩,⟨(R u127 Z3259 127),Z6937,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4596 u102 102),(R (R Z7682 u92 92) u116 116),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5478 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),Z6547,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3489,Z7044,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R (R Z7212 u88 88) u116 116),(R u65 Z126 65)⟩,⟨Z978,(R Z4835 u72 72),Z978,Z978⟩,⟨(R u36 Z2043 36),Z5879,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u49 Z2932 49),Z6754,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z372,(R Z4042 u72 72),(R Z7380 u116 116),Z372⟩,⟨Z1188,(R Z5024 u102 102),Z1188,Z1188⟩,⟨(R u108 Z2219 108),Z6103,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3162 127),Z6868,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z593,Z4250,(R (R Z7543 u88 88) u116 116),Z593⟩,⟨(R Z1468 u30 30),(R Z5249 u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6334,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3294 127),Z6962,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4676,Z7748,(R u79 Z745 79)⟩,⟨(R u36 Z1774 36),Z5601,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u36 Z2667 36),(R Z6591 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3561,(R Z7087 u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7135,(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z4733 u72 72),(R Z7791 u116 116),(R u79 Z787 79)⟩,⟨(R Z1894 u39 39),(R (R Z5721 u102 102) u112 112),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u22 Z2773 22),Z6667,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3860,Z7266,(R (R Z192 u72 72) u100 100)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R Z4890 u72 72) u112 112),(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2113,Z5990,Z2113,Z2113⟩,⟨(R Z2991 u26 26),(R Z6781 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4108 u112 112),(R Z7432 u92 92),(R u65 Z449 65)⟩,⟨(R u90 Z1262 90),(R Z5069 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2327,Z6170,Z2327,Z2327⟩,⟨(R u94 Z3213 94),Z6899,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4460,Z7603,(R u79 Z648 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5297,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2530 113),(R Z6395 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,Z7002,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R Z7167 u116 116),(R u1 Z37 1)⟩,⟨(R Z913 u86 86),(R Z4761 u72 72),(R Z7820 u116 116),(R Z913 u86 86)⟩,⟨Z1934,Z5752,Z1934,Z1934⟩,⟨(R u127 Z2841 127),Z6716,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,(R Z3895 u72 72),Z7289,Z244⟩,⟨(R u22 Z1083 22),Z4926,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2144,Z6031,Z2144,Z2144⟩,⟨(R u63 Z3037 63),(R Z6805 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4164,(R (R Z7489 u88 88) u92 92),(R u90 Z497 90)⟩,⟨Z1341,(R (R Z5161 u102 102) u112 112),Z1341,Z1341⟩,⟨Z2353,Z6211,Z2353,Z2353⟩,⟨(R u63 Z3239 63),(R Z6918 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z702,Z4512,(R Z7660 u92 92),Z702⟩,⟨(R Z1630 u30 30),Z5442,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2548 49),(R Z6462 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,Z7023,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3747,Z7196,(R u65 Z69 65)⟩,⟨Z965,(R Z4801 u72 72),Z7851,Z965⟩,⟨(R u103 Z2015 103),(R Z5847 u112 112),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2899,Z6735,Z2899,Z2899⟩⟩,⟨⟨Z300,(R Z4004 u72 72),(R Z7318 u88 88),Z300⟩,⟨Z1168,(R Z4987 u112 112),Z1168,Z1168⟩,⟨(R u108 Z2174 108),Z6071,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3096 u44 44),(R Z6845 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),Z4210,(R Z7524 u88 88),(R u79 Z545 79)⟩,⟨Z1400,Z5219,Z1400,Z1400⟩,⟨Z2370,Z6286,Z2370,Z2370⟩,⟨(R u63 Z3265 63),Z6945,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4608 u102 102) u112 112),Z7734,(R u15 Z730 15)⟩,⟨(R u36 Z1725 36),Z5492,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u49 Z2610 49),(R Z6559 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7049,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R Z7229 u92 92),(R u65 Z130 65)⟩,⟨Z982,(R Z4846 u72 72),Z982,Z982⟩,⟨(R u36 Z2047 36),(R Z5907 u92 92),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2947 113),Z6758,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z377,Z4052,Z7394,Z377⟩,⟨Z1192,(R Z5038 u112 112),Z1192,Z1192⟩,⟨(R Z2241 u111 111),Z6118,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3175,Z6873,Z3175,Z3175⟩⟩,⟨⟨(R u108 Z604 108),Z4328,(R Z7548 u88 88),(R u108 Z604 108)⟩,⟨(R u94 Z1478 94),Z5257,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2475 u44 44),(R Z6350 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3316 u112 112),(R Z6972 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z751 79),Z4692,Z7755,(R u79 Z751 79)⟩,⟨(R Z1815 u100 100),Z5606,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z6603,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,(R (R Z7092 u88 88) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7141,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4739 u72 72),Z7796,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u103 Z1912 103),(R Z5734 u112 112),(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R Z2800 u102 102),Z6694,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3866,Z7271,(R u1 Z201 1)⟩,⟨Z1063,(R (R Z4899 u72 72) u112 112),Z1063,Z1063⟩,⟨Z2121,Z5999,Z2121,Z2121⟩,⟨Z3002,(R Z6790 u116 116),Z3002,Z3002⟩⟩,⟨⟨Z459,Z4122,Z7451,Z459⟩,⟨Z1287,Z5089,Z1287,Z1287⟩,⟨Z2338,(R Z6179 u88 88),Z2338,Z2338⟩,⟨(R u94 Z3218 94),(R Z6903 u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4470,(R Z7630 u116 116),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5307 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z6410,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,Z7008,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,Z7172,(R u1 Z41 1)⟩,⟨Z938,(R Z4769 u72 72),Z7828,Z938⟩,⟨Z1938,(R Z5800 u102 102),Z1938,Z1938⟩,⟨(R u127 Z2850 127),Z6721,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u22 Z261 22),Z3971,(R Z7293 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1092 22),Z4934,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2154,Z6039,Z2154,Z2154⟩,⟨(R u127 Z3051 127),(R Z6820 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z503,(R Z4176 u112 112),(R Z7499 u88 88),Z503⟩,⟨Z1355,(R Z5174 u112 112),Z1355,Z1355⟩,⟨Z2358,(R Z6223 u116 116),Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z6926,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,Z4536,(R Z7667 u92 92),Z708⟩,⟨Z1659,Z5457,Z1659,Z1659⟩,⟨(R u113 Z2572 113),(R (R Z6482 u92 92) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,(R Z7031 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R Z7202 u88 88),(R u1 Z89 1)⟩,⟨Z970,(R Z4808 u72 72),Z970,Z970⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z5857 u112 112),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2909 u88 88),Z6742,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4024 u72 72),(R Z7334 u92 92),(R u15 Z314 15)⟩,⟨(R Z1179 u88 88),(R Z4993 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2178 108),Z6079,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3124,(R Z6853 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4232,(R Z7529 u88 88),(R u79 Z556 79)⟩,⟨Z1404,Z5236,Z1404,Z1404⟩,⟨Z2381,Z6299,Z2381,Z2381⟩,⟨(R u63 Z3269 63),(R Z6950 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4618 u102 102),Z7739,(R u15 Z735 15)⟩,⟨Z1758,(R Z5504 u112 112),Z1758,Z1758⟩,⟨(R u113 Z2635 113),Z6567,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3527,(R Z7054 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3826,(R (R Z7235 u92 92) u116 116),(R u36 Z150 36)⟩,⟨Z986,(R (R Z4855 u72 72) u112 112),Z986,Z986⟩,⟨(R Z2054 u39 39),(R Z5943 u116 116),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u113 Z2956 113),Z6763,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4070,(R Z7401 u88 88),(R u1 Z408 1)⟩,⟨(R u22 Z1196 22),(R Z5043 u112 112),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u108 Z2284 108),Z6135,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3189,(R Z6881 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z618,(R Z4356 u112 112),(R Z7553 u88 88),Z618⟩,⟨(R u94 Z1482 94),(R Z5264 u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2479 u44 44),(R Z6363 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3320,(R Z6976 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z758,Z4704,Z7764,Z758⟩,⟨(R u36 Z1824 36),(R Z5623 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2731 113),(R Z6618 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3589,(R Z7109 u92 92),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,Z7150,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4747 u72 72) u112 112),Z7804,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1926,(R Z5739 u112 112),Z1926,Z1926⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6703 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,Z7276,(R u65 Z225 65)⟩,⟨(R Z1071 u86 86),(R Z4903 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2131,Z6015,Z2131,Z2131⟩,⟨(R u90 Z3007 90),(R (R Z6794 u88 88) u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4138,Z7460,(R Z483 u26 26)⟩,⟨(R u90 Z1322 90),Z5116,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2344 u111 111),Z6195,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u94 Z3222 94),Z6909,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z676,Z4488,(R Z7646 u92 92),Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5311,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z6426,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R Z7013 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7184,(R u1 Z45 1)⟩,⟨Z948,(R (R Z4775 u72 72) u102 102),Z7832,Z948⟩,⟨Z1942,(R Z5810 u102 102),Z1942,Z1942⟩,⟨Z2872,Z6727,Z2872,Z2872⟩⟩,⟨⟨(R u22 Z267 22),(R Z3980 u72 72),Z7298,(R u22 Z267 22)⟩,⟨(R (R u22 Z1101 22) u30 30),Z4955,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R u108 Z2163 108),(R Z6047 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3062 127),(R Z6825 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4188,(R (R Z7505 u88 88) u92 92),(R u15 Z513 15)⟩,⟨Z1382,Z5186,Z1382,Z1382⟩,⟨Z2362,Z6231,Z2362,Z2362⟩,⟨(R u127 Z3253 127),(R Z6932 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4548,(R Z7674 u92 92),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),Z6535,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3464,(R Z7035 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R Z7207 u88 88),(R u65 Z115 65)⟩,⟨Z974,(R Z4812 u72 72),Z974,Z974⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5864 u112 112),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u49 Z2917 49),Z6748,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4032 u72 72),Z7354,(R u79 Z343 79)⟩,⟨(R u22 Z1184 22),Z5009,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2212 u44 44),(R Z6091 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),Z6861,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z567,(R Z4239 u112 112),(R (R Z7536 u88 88) u116 116),Z567⟩,⟨Z1414,(R Z5243 u112 112),Z1414,Z1414⟩,⟨(R (R Z2396 u102 102) u112 112),Z6311,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3273 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4660 u112 112),Z7744,(R u15 Z741 15)⟩,⟨(R Z1762 u100 100),Z5587,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2656,Z6579,Z2656,Z2656⟩,⟨Z3542,Z7081,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3831,Z7250,(R u36 Z160 36)⟩,⟨Z990,(R (R Z4869 u72 72) u102 102),Z990,Z990⟩,⟨Z2086,Z5958,Z2086,Z2086⟩,⟨Z2966,(R Z6767 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z420 1),Z4080,(R Z7410 u88 88),(R u1 Z420 1)⟩,⟨Z1200,Z5058,Z1200,Z1200⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6146,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3200 u30 30),(R Z6889 u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),Z4422,(R Z7562 u88 88),(R u15 Z622 15)⟩,⟨(R u94 Z1529 94),(R Z5278 u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2515 49),(R Z6375 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R Z6981 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z762 15),(R Z4712 u112 112),Z7768,(R u15 Z762 15)⟩,⟨(R u36 Z1831 36),(R Z5643 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2744 113),Z6626,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,(R (R Z7115 u92 92) u116 116),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30829 ok30829)
